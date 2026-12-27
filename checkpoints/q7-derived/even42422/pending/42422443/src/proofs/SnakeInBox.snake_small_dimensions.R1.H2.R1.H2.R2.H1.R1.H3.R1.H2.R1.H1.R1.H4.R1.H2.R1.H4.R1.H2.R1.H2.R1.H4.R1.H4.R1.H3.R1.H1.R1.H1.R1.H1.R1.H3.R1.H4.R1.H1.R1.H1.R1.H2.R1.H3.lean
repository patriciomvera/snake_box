import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s35598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375401) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 131953878720570) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 1112510063635562508) (lf 1794243) (lf 1794243)) (node (lf 1639378441399517228) (lf 108861986488346) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7379454317793767399556) (lf 3342685) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1532083) (lf 1117019164512288870) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 1112496872717058108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 8781532972581023940640) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 95667176431662) (lf 50031738740763) (lf 50031738740763)) (node (lf 11658900736126696767532) (lf 123158725263456) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 9371950412022486253726) (lf 8707583853505326350344) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889492541) (lf 15838576720) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15100813465) (lf 1134993976845107230) (lf 15100813465) (lf 15100813465)) (node (lf 141300197630113) (lf 1135039059573309492) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798886) (lf 107761535320076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 14167680481138641207360) (lf 999906875724660804) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1138823) (lf 3473717) (lf 1138823) (lf 1138823)) (node (lf 909359) (lf 1116999922857476160) (lf 909359) (lf 909359)) (node (lf 7449747535) (lf 891811143248035872) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 8117450182627737239578) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88520417976457) (lf 3457383) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564839) (lf 774706006990356510) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 990900777659367494) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 8707854082677108604960) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684845197) (lf 123154966773827) (lf 12684845197) (lf 12684845197)) (node (lf 139100905971885) (lf 7822194189957278826520) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555735073) (lf 8707655911099364409352) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224719069) (lf 140753327095916) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6912598055) (lf 1144021519011135528) (lf 6912598055) (lf 6912598055)) (node (lf 55531042021381) (lf 1080990368768245846) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500754985) (lf 8781442889593360089100) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224555201) (lf 9445804930211334963268) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 1369121227842879528) (lf 963886881576763476) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 184724396580942) (lf 13288128563) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762097385646) (lf 8781641055673546145818) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253509) (lf 3473779) (lf 1253509) (lf 1253509)) (node (lf 8120639529) (lf 1008898685172187176) (lf 8120639529) (lf 8120639529)) (node (lf 1567305453124927572) (lf 1112518865097424988) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 2023639) (lf 122057602613296) (lf 2023639) (lf 2023639))) (node (node (lf 2214846487) (lf 878297595049787416) (lf 2214846487) (lf 2214846487)) (node (lf 12953575583) (lf 900818892795314216) (lf 12953575583) (lf 12953575583)) (node (lf 106993846205060452603936802) (lf 8560280116893024223240) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70927023726687) (lf 8781541988576371720240) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 128104984289447) (lf 1144021519279570988) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023060679) (lf 806229004821676040) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 8117459182130410602508) (lf 132506789388457) (lf 132506789388457)) (node (lf 3514795) (lf 1062970465587003472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 132503030833297) (lf 1035951072684589152) (lf 132503030833297) (lf 132503030833297)) (node (lf 134705007206597) (lf 16577790056) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153054011597586608) (lf 792721500716531744) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14429642887) (lf 3408255) (lf 14429642887) (lf 14429642887)) (node (lf 855787295844221082) (lf 1026916382216585262) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418591) (lf 8781280757807751200776) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833435) (lf 120959433146436) (lf 8523833435) (lf 8523833435))) (node (node (lf 53328528793625) (lf 878296495940796446) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862469153) (lf 1080989266438029356) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108474425541) (lf 8117261023746805940236) (lf 128108474425541) (lf 128108474425541)) (node (lf 9445881521099733975230) (lf 7305793462074738245692) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1342130966965370924) (lf 109964250480692) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 127556839309448) (lf 9396215820) (lf 127556839309448) (lf 127556839309448)) (node (lf 893035) (lf 8560289126291302236172) (lf 893035) (lf 893035)) (node (lf 3244303) (lf 8781695135152958406748) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155655) (lf 3522857) (lf 155655) (lf 155655)) (node (lf 129754184654988) (lf 1135014320964337722) (lf 129754184654988) (lf 129754184654988)) (node (lf 1925259) (lf 12013748250) (lf 1925259) (lf 1925259)) (node (lf 130307900350637) (lf 127553684439066) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 17985282052) (lf 3277151) (lf 17985282052) (lf 17985282052)) (node (lf 11363716799950966136882) (lf 136355549569144) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967255) (lf 107764152664132) (lf 8120967255) (lf 8120967255)) (node (lf 8389599349) (lf 8191246169420499304480) (lf 8389599349) (lf 8389599349))) (node (node (lf 1270064576834265106) (lf 102264246198330) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 139101174472891) (lf 131955757809750) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329693) (lf 103363220307976) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658419772) (lf 127558113624156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 106113677861009) (lf 878297596123529256) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933595480224) (lf 1080987068756918336) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777095) (lf 122055186694156) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002305) (lf 1153029265336959044) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 131404458762415) (lf 1144021520621748288) (lf 131404458762415) (lf 131404458762415)) (node (lf 647239) (lf 1153057305031344160) (lf 647239) (lf 647239)) (node (lf 13503516619794991923246) (lf 891797393983979546) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 792721505079361672) (lf 3195245) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 2023591) (lf 864777999537930270) (lf 2023591) (lf 2023591)) (node (lf 14832853203) (lf 120952453726259) (lf 14832853203) (lf 14832853203)) (node (lf 16980549813) (lf 8781650066171335786528) (lf 16980549813) (lf 16980549813))) (node (node (lf 1810593) (lf 16107307147) (lf 1810593) (lf 1810593)) (node (lf 1564735) (lf 9297933715856727310360) (lf 1564735) (lf 1564735)) (node (lf 8657838113) (lf 882780299124572168) (lf 8657838113) (lf 8657838113)) (node (lf 141304224522429) (lf 7305793455477668479024) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745419399) (lf 878304193461829676) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 1135039062526099552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404901) (lf 8117414146134136815628) (lf 132506789404901) (lf 132506789404901)) (node (lf 141303419248833) (lf 1071965570347958342) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 97318524526737) (lf 131955624009812) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107619411) (lf 974928) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107185) (lf 103364830920736) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295670937) (lf 3408249) (lf 14295670937) (lf 14295670937)) (node (lf 12416622745) (lf 810742500590780460) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 1153049059969204328) (lf 14832853205) (lf 14832853205)) (node (lf 8121032761) (lf 140749300564016) (lf 8121032761) (lf 8121032761))) (node (node (lf 6375596059) (lf 109964250251288) (lf 6375596059) (lf 6375596059)) (node (lf 17114325179) (lf 1117002670025932840) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 8781650052977196253192) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711701987074490430) (lf 1062946276331094064) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104984289417) (lf 963877534318641198) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486430125394151096454) (lf 16577003528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 9445624755439914237964) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211529) (lf 1062971565098647632) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188972293469052932) (lf 3178833) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 132504104607889) (lf 1117015862219309152) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098999269653364932) (lf 15972810803) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111830139851395718072385586) (lf 8781442900588476366880) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910025) (lf 3211649) (lf 1677910025) (lf 1677910025)) (node (lf 1126004372998078618) (lf 1135002773273673774) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862875) (lf 693629114774667272) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599003) (lf 130855037943876) (lf 16980599003) (lf 16980599003))) (node (node (lf 1297089471455674392) (lf 864777999202385950) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 96718788228421268019740704) (lf 900825490267832366) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134705812644037) (lf 9445426597056309575692) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023841377) (lf 9445615774628938547260) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 4094042157) (lf 1035935128759353396) (lf 4094042157) (lf 4094042157)) (node (lf 876611) (lf 846775145632071692) (lf 876611) (lf 876611)) (node (lf 16040960235) (lf 8781695091172493295628) (lf 16040960235) (lf 16040960235)) (node (lf 3490073) (lf 9445804943405474496604) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548883) (lf 3326251) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 963877535526600768) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 891811142845382682) (lf 13758931085) (lf 13758931085)) (node (lf 139104127590573) (lf 7231916395095520575514) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11611021453) (lf 3195235) (lf 11611021453) (lf 11611021453)) (node (lf 1515699) (lf 1135043454868357240) (lf 1515699) (lf 1515699)) (node (lf 6510256153) (lf 1044942877702815812) (lf 6510256153) (lf 6510256153)) (node (lf 8389566565) (lf 990879885126402080) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618172539877081226) (lf 107215269789760) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980091067) (lf 1135030261064368224) (lf 16980091067) (lf 16980091067)) (node (lf 6510338081) (lf 120955406614536) (lf 6510338081) (lf 6510338081)) (node (lf 114852675792886373586534460) (lf 127558247841886) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8265006124671624741008) (lf 954870334661230632) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 581699) (lf 131956429357152) (lf 581699) (lf 581699)) (node (lf 9076870068535266394310) (lf 140746884644876) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358904033) (lf 8781641078763290329156) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 130854635831471) (lf 123158725681248) (lf 130854635831471) (lf 130854635831471)) (node (lf 14966972615) (lf 16577331248) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735783) (lf 999883785980477466) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96767761850504) (lf 3342701) (lf 96767761850504) (lf 96767761850504)) (node (lf 4362543157) (lf 131951999713310) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 122052099571763) (lf 16846151899) (lf 16846151899)) (node (lf 9298276040562678857908) (lf 8781713116566119088160) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1548429) (lf 136352529252472) (lf 1548429) (lf 1548429)) (node (lf 8523358271) (lf 1080987066072563736) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490593) (lf 891787498379329544) (lf 141302345490593) (lf 141302345490593)) (node (lf 139104127525053) (lf 8560172052492199690288) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1384489) (lf 963877534184423468) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 1117024664419237990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 882782498147827724) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482770506746634698944) (lf 8781641079862801956934) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 319495) (lf 3162439) (lf 319495) (lf 319495)) (node (lf 132503030849705) (lf 1008923977362178134) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 14764925020) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 120957017227296) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 963864887921655852) (lf 16711688377) (lf 16711688377)) (node (lf 16980353237) (lf 76974940848136) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410315284712) (lf 120958896275516) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122608365592731) (lf 1008913529116033048) (lf 122608365592731) (lf 122608365592731)) (node (lf 1581121) (lf 1117024660258488360) (lf 1581121) (lf 1581121)) (node (lf 59930430971973) (lf 9445795890026731372552) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358887647) (lf 8560280138883256778800) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1044931881915957384) (lf 131953073414190) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 110514274869385) (lf 990890333439754248) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063144) (lf 1062926485121794060) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178765) (lf 1071984262045827152) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187435657) (lf 3293521) (lf 110511187435657) (lf 110511187435657)) (node (lf 8855301943827497320592) (lf 1144037459983581280) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 47834326425623) (lf 882803945067020336) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 8117414157129253093408) (lf 2007251) (lf 2007251))) (node (node (lf 10330428900450345598984) (lf 107212585435160) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 1008908580776837178) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 8781343808202534502408) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816699) (lf 122059079008326) (lf 17114816699) (lf 17114816699))) (node (node (lf 10805829785) (lf 963857191004717086) (lf 10805829785) (lf 10805829785)) (node (lf 141300197744801) (lf 131954818531374) (lf 141300197744801) (lf 141300197744801)) (node (lf 1062977070778040516) (lf 7231844329804901122060) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 70927023611969) (lf 891820483728162884) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 7315365933) (lf 1144021519816441908) (lf 7315365933) (lf 7315365933)) (node (lf 1679555) (lf 891789696731340812) (lf 1679555) (lf 1679555)) (node (lf 16846282987) (lf 9445804899425009385484) (lf 16846282987) (lf 16846282987)) (lf 3293467)))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 1138821) (lf 1138821)) (node (lf 4228259887) (lf 1035935129564659776) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097415308) (lf 10737836064) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368015970476) (lf 8707655920994969059354) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 148439304486918) (lf 3457381) (lf 148439304486918) (lf 148439304486918)) (node (lf 2023609) (lf 1144052856904466556) (lf 2023609) (lf 2023609)) (node (lf 1549304248956256280) (lf 108857020432435) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 7852564533) (lf 1071944679627030560) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832378011) (lf 116561319952468) (lf 14832378011) (lf 14832378011)) (node (lf 12953559213) (lf 136355549151352) (lf 12953559213) (lf 12953559213)) (node (lf 6510321745) (lf 130851011411976) (lf 6510321745) (lf 6510321745)) (node (lf 139105067180253) (lf 129757942218856) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 124256760676515) (lf 1035935127954047016) (lf 124256760676515) (lf 124256760676515)) (node (lf 1630403) (lf 1117019164847833190) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 8117360102938608271372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224751841) (lf 8781695121958818873412) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630585349) (lf 3309885) (lf 4630585349) (lf 4630585349)) (node (lf 26941189365801) (lf 136352865214584) (lf 26941189365801) (lf 26941189365801)) (node (lf 184724396580942) (lf 13153894451) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017742) (lf 1153006175592775706) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269907) (lf 3309935) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 774711504548495400) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 140754065293392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974935) (lf 107763951239216) (lf 974935) (lf 974935))) (node (node (lf 990895282853200012) (lf 139651064135806) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8523341871) (lf 8265006123018195828766) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564941984) (lf 1044909887320621064) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513899808129212) (lf 891809488611885104) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10920940892388331929608) (lf 131952939196460) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12027736550504854511682) (lf 630578718045208584) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835915945) (lf 8707745985290935238668) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227907) (lf 8781713137456840015942) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 97318390276241) (lf 1117010368419266646) (lf 97318390276241) (lf 97318390276241)) (node (lf 6241820741) (lf 14899142750) (lf 6241820741) (lf 6241820741)) (node (lf 9445818464107210014896) (lf 130852622024736) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 4228358203) (lf 810743600102408238) (lf 4228358203) (lf 4228358203)) (node (lf 53332690001951) (lf 8117197971152999383048) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315186360) (lf 130854501072956) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 999903581619609754) (lf 1116999920173121560) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 35738221944865) (lf 1080980470344876076) (lf 35738221944865) (lf 35738221944865)) (node (lf 13134568226422340206660) (lf 6936669403027247153164) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 140204578693311) (lf 8781650074967428808752) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 7181131821) (lf 1144021519413788718) (lf 7181131821) (lf 7181131821)) (node (lf 110514207752328) (lf 1153057303420731400) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 8560280119092047478796) (lf 1925227) (lf 1925227)) (node (lf 3293453) (lf 1153052355081388112) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7379382255801213173892) (lf 3195229) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 483379) (lf 1117018065000661092) (lf 483379) (lf 483379)) (node (lf 1108007568553951430) (lf 1153018270220443696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056419) (lf 8117450185926272122912) (lf 2056419) (lf 2056419))) (node (node (lf 12416393353) (lf 107213659177000) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977645) (lf 1008911879311720512) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 720650712538939400) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2072701) (lf 140750776959046) (lf 2072701) (lf 2072701))) (node (node (lf 106113677910161) (lf 1035935127282958366) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197728417) (lf 1135039059170656302) (lf 141300197728417) (lf 141300197728417)) (node (lf 1892455) (lf 8781370831999322030092) (lf 1892455) (lf 1892455)) (node (lf 70926620958785) (lf 8707755023276515573828) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 59926672416781) (lf 954865384912748602) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695939) (lf 135799081926668) (lf 1695939) (lf 1695939)) (node (lf 68726792478765) (lf 8707583863400931000346) (lf 68726792478765) (lf 68726792478765)) (lf 3211553))))) (node (node (node (node (node (lf 155653) (lf 3408169) (lf 155653) (lf 155653)) (node (lf 130304812884109) (lf 131954483085370) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 999897532962947084) (lf 1925315) (lf 1925315)) (node (lf 13429788191944845590572) (lf 10335420442) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1155211) (lf 3162463) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 1135033563021803622) (lf 1466531) (lf 1466531)) (node (lf 6510272597) (lf 891816085010481203) (lf 6510272597) (lf 6510272597)) (node (lf 1728691) (lf 9445615759235775758368) (lf 1728691) (lf 1728691))) (node (node (lf 1270046982769172498) (lf 107214061830190) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 11658900736126696718380) (lf 16107765904) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1843297) (lf 8781370829800298774536) (lf 1843297) (lf 1843297)) (node (lf 70926889361469) (lf 15972810832) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12953329809) (lf 1144001176099864606) (lf 12953329809) (lf 12953329809)) (node (lf 7121298999747529801888) (lf 1080969476167958586) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108203214755541699262988326) (lf 108861046964236) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304359002361) (lf 1044942872669454404) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 1135012668542779456) (lf 7449468967) (lf 7449468967)) (node (lf 663631) (lf 990879885126164512) (lf 663631) (lf 663631)) (node (lf 69826438324271) (lf 8191237158922709663770) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 97316510998665) (lf 3539303) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564823) (lf 783713206245113886) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 999907980940656710) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 8781641058972081029152) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832328845) (lf 123158389719136) (lf 14832328845) (lf 14832328845)) (node (lf 16980091061) (lf 8412490000317058220056) (lf 16980091061) (lf 16980091061)) (node (lf 70925010313249) (lf 8117414143935113560072) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224719037) (lf 140753461313646) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745435815) (lf 783720902490964012) (lf 11745435815) (lf 11745435815)) (node (lf 1459221260487139394) (lf 9150621006130030886998) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66527500738601) (lf 9445525676248111906828) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303956250849) (lf 990900775847329862) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1155205) (lf 3522881) (lf 1155205) (lf 1155205)) (node (lf 1369129474381430828) (lf 1008922877850550356) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 22549364817) (lf 13289021510) (lf 22549364817) (lf 22549364817)) (node (lf 9372022478413690945710) (lf 9445723842328297963546) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1482905) (lf 3539315) (lf 1482905) (lf 1482905)) (node (lf 8120639513) (lf 131952670801960) (lf 8120639513) (lf 8120639513)) (node (lf 1567320846489067610) (lf 1153042462899437660) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2039929) (lf 127555160834096) (lf 2039929) (lf 2039929))) (node (node (lf 6375612447) (lf 878300893584719896) (lf 6375612447) (lf 6375612447)) (node (lf 17114341567) (lf 1008916278968844328) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 8707854069482969071624) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634747998) (lf 990888681219424304) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 128104447402121) (lf 878304193596047406) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023044231) (lf 1112473779482869768) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899593) (lf 8191246158425383026700) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 1071977664975962192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188963496369373188) (lf 3260747) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 106114751733905) (lf 131956428857440) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804037) (lf 15838576691) (lf 14832804037) (lf 14832804037)) (node (lf 1007733) (lf 8117360113933724549152) (lf 1007733) (lf 1007733))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004373065261234) (lf 1035923581471342638) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424664186958) (lf 9445363544462503018504) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833403) (lf 122058944790596) (lf 8523833403) (lf 8523833403))) (node (node (lf 53330676293663) (lf 783713205909569566) (lf 53330676293663) (lf 53330676293663)) (node (lf 96716463925156082222497824) (lf 1117024660526923820) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307497681093) (lf 8191048000041778364428) (lf 130307497681093) (lf 130307497681093)) (node (lf 9445881518900173848766) (lf 8117450201319434911804) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1342130966965354530) (lf 1008905281906409524) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745551) (lf 792710503654096908) (lf 745551) (lf 745551)) (node (lf 7449960547) (lf 8707863078881247084556) (lf 7449960547) (lf 7449960547)) (node (lf 3260687) (lf 9445777921807710224476) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286727) (lf 3162411) (lf 286727) (lf 286727)) (node (lf 1062952877965025420) (lf 1144021520219095098) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8634058124478226382986) (lf 16577151002) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104396091621) (lf 129752707727386) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 147337511018500) (lf 3318163) (lf 147337511018500) (lf 147337511018500)) (node (lf 1387172460663054386) (lf 138554572365948) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 6510272537) (lf 990899682174271556) (lf 6510272537) (lf 6510272537)) (node (lf 8121131109) (lf 8707755003485306273824) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404369013426501148690) (lf 107214867136570) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12685107381) (lf 1026943870007279712) (lf 12685107381) (lf 12685107381)) (node (lf 53332690051105) (lf 107761266884616) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852675792889672658288700) (lf 129757136912476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123705863905425) (lf 878304193193394216) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933327044768) (lf 1117024661869101120) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608413863) (lf 127552744914956) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969585) (lf 8191345268403510935620) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1335435) (lf 3473719) (lf 1335435) (lf 1335435)) (node (lf 104465417232550) (lf 116561655914580) (lf 104465417232550) (lf 104465417232550)) (node (lf 7449862223) (lf 11811577904) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538449985582) (lf 8707755000186771390490) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 87970662154376) (lf 3244397) (lf 87970662154376) (lf 87970662154376)) (node (lf 2023575) (lf 109961767157790) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 120958292295760) (lf 16846135515) (lf 16846135515)) (node (lf 16443547861) (lf 9445732852826087604256) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684894349) (lf 16107307075) (lf 12684894349) (lf 12684894349)) (node (lf 4362592315) (lf 9150395792063801491480) (lf 4362592315) (lf 4362592315)) (node (lf 70925010214945) (lf 8560172030501967134728) (lf 70925010214945) (lf 70925010214945)) (node (lf 139104664527069) (lf 882802289357127728) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503581351) (lf 878307491996762156) (lf 15503581351) (lf 15503581351)) (node (lf 125908377215173) (lf 1144046261780856928) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835916005) (lf 8707709956493916209164) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482770506747171700960) (lf 1153030364848586822) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 73735) (lf 3227973) (lf 73735) (lf 73735)) (node (lf 132503030849709) (lf 1117009268907638868) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 2023504) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 107762877497376) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1745077) (lf 3424633) (lf 1745077) (lf 1745077)) (node (lf 16711622837) (lf 837764098355052588) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 1153057309863182440) (lf 139103322218709) (lf 139103322218709)) (node (lf 113643749955258445950943288) (lf 107764756545596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614550798358) (lf 954870333587488792) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 1080987067146305576) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 9445732839631948070920) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457101795695841518534718) (lf 1071953475720052784) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128105521160329) (lf 1008913530592428078) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466154191170060422) (lf 846775145363636232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803241) (lf 990868890010124300) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227913) (lf 1071978764487606352) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110510650499207) (lf 3211601) (lf 110510650499207) (lf 110510650499207)) (node (lf 7084346957107568115856) (lf 1117015865977405536) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1761367) (lf 15973376110) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 9445525687243228184608) (lf 2023669) (lf 2023669))) (node (node (lf 2214797321) (lf 3277185) (lf 2214797321) (lf 2214797321)) (node (lf 1548349) (lf 109963243552820) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 8117261021547782684680) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980598971) (lf 140750642741316) (lf 16980598971) (lf 16980598971))) (node (node (lf 1297089473536073758) (lf 109961767116830) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 106115691421857) (lf 1080969475362652206) (lf 106115691421857) (lf 106115691421857)) (node (lf 134706081079493) (lf 87970325725196) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023841345) (lf 8117459208518689669180) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 3288702989) (lf 131954483036212) (lf 3288702989) (lf 3288702989)) (node (lf 876635) (lf 882782497342382092) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 9445777877827245113356) (lf 15906726115) (lf 15906726115)) (node (lf 3162395) (lf 8781713150650979549278) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 401455) (lf 1008911878976176192) (lf 401455) (lf 401455)) (node (lf 15906611405) (lf 135800021450778) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 7305703371390492999706) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7527046280383705464964) (lf 3375461) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564857) (lf 1135043458626453624) (lf 1564857) (lf 1564857)) (node (lf 8120868889) (lf 1112516664463523908) (lf 8120868889) (lf 8120868889)) (node (lf 8389566549) (lf 999887084515360800) (lf 8389566549) (lf 8389566549))) (node (node (lf 1319067) (lf 13422952587) (lf 1319067) (lf 1319067)) (node (lf 106115557138605) (lf 1144037460319125600) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329681) (lf 122054918258696) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768237) (lf 129757271130206) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 319523) (lf 963877533915988008) (lf 319523) (lf 319523)) (node (lf 680003) (lf 1135030264822464608) (lf 680003) (lf 680003)) (node (lf 9076870068535266394278) (lf 7231916387398939181068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358904001) (lf 9445723865418042146884) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176731410598) (lf 125357748936804) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714439) (lf 12616958003) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 1044919782925271066) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 792721505079361672) (lf 3162479) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3825639465) (lf 1116979578671136798) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 122053777408080) (lf 14967070875) (lf 14967070875)) (node (lf 991351) (lf 9445795903220870905888) (lf 991351) (lf 991351))) (node (node (lf 1810573) (lf 138548129915004) (lf 1810573) (lf 1810573)) (node (lf 4228341791) (lf 900814494077648926) (lf 4228341791) (lf 4228341791)) (node (lf 141302345474209) (lf 9445624753240890982408) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513900345131228) (lf 8707746005082144538672) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57728186064937) (lf 1008913530458210348) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 1135043461646352504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 8117450174931155845132) (lf 132506789404873) (lf 132506789404873)) (node (lf 9482770504547611443392) (lf 9445723866517553774662) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 581639) (lf 3211591) (lf 581639) (lf 581639)) (node (lf 106114751783057) (lf 1026938375871692886) (lf 106114751783057) (lf 106114751783057)) (node (lf 8043744303020015894674) (lf 16577691740) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856689) (lf 122056528871456) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 1008900884195442732) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 6936606350433440595976) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445854497302812360888) (lf 122058407919676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 855771900802187414) (lf 1026927927625547800) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738356162593) (lf 1080959579623637036) (lf 35738356162593) (lf 35738356162593)) (node (lf 64328745918533) (lf 9445804897225986129928) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358887615) (lf 8707854091473201627184) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1044936280432255112) (lf 131954482987054) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 128106595147913) (lf 990866692798906376) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 1071933684510752780) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195149) (lf 1153049056546455632) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110512261177481) (lf 3342673) (lf 110512261177481) (lf 110512261177481)) (node (lf 8855301943827497287824) (lf 1144037463741677664) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 52232641372183) (lf 1112496871911751728) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 8707709967489032486944) (lf 2007219) (lf 2007219))) (node (node (lf 10268893321) (lf 86871083409438) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504365) (lf 131953878761530) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612375) (lf 9445426594857286320136) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846250171) (lf 127556637229126) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805829777) (lf 963877533244899358) (lf 10805829777) (lf 10805829777)) (node (lf 106115557171377) (lf 1080981569990737966) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099005867797004484) (lf 8117288045344570212364) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 70926889590881) (lf 8117459212916736180292) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 7315234829) (lf 864793392365174842) (lf 7315234829) (lf 7315234829)) (node (lf 1794253) (lf 891811141905858572) (lf 1794253) (lf 1794253)) (node (lf 1941613) (lf 87971265249306) (lf 1941613) (lf 1941613)) (lf 3326235)))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 131954281373760) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 12013797408) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 8781442897289941483546) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 148439304617990) (lf 3539301) (lf 148439304617990) (lf 148439304617990)) (node (lf 1564851) (lf 963853892805378072) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 108859637760070) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 1153009474127659040) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269901) (lf 117657408987222) (lf 1269901) (lf 1269901)) (node (lf 139101174472877) (lf 138554572406908) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838173) (lf 140746616209416) (lf 8657838173) (lf 8657838173)) (node (lf 139105067180221) (lf 130857453863016) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368103) (lf 131954482937896) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 136355549610104) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 8191147079233580695564) (lf 1908841) (lf 1908841)) (node (lf 141304224751809) (lf 9445777908613570691140) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 138551888011388) (lf 35737416622125) (lf 35737416622125)) (node (lf 184724396580942) (lf 13154803780) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017710) (lf 8191345245313766752282) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1728659) (lf 3482023) (lf 1728659) (lf 1728659)) (node (lf 4362543129) (lf 783718703803252776) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 999920075568562268) (lf 1810525) (lf 1810525)) (node (lf 2040055) (lf 108863462883376) (lf 2040055) (lf 2040055))) (node (node (lf 1302559) (lf 711652313336627224) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 1080987066475216926) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668512) (lf 1062924286098538504) (lf 140752589668512) (lf 140752589668512)) (node (lf 9335178535360133824700) (lf 8117459201921619902512) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10920940896786378440712) (lf 131954482970668) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12027664488512300269574) (lf 806221308240166920) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608430249) (lf 8781532961585907662860) (lf 128108608430249) (lf 128108608430249)) (node (lf 3252619) (lf 9445795924111591833670) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 132503030833321) (lf 1135024766928781398) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510330785989) (lf 15570108467) (lf 121510330785989) (lf 121510330785989)) (node (lf 1085498367919587504) (lf 140748226822176) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429659287) (lf 3539325) (lf 14429659287) (lf 14429659287)) (node (lf 4094124059) (lf 864786795630952494) (lf 4094124059) (lf 4094124059)) (node (lf 69825498701855) (lf 8190984947447971807240) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056315) (lf 140750105870396) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552459926) (lf 1134990678310223896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 70922862567473) (lf 9150539918246993887276) (lf 70922862567473) (lf 70922862567473)) (node (lf 13134604255219359170628) (lf 7231817308207136849932) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 140203773386943) (lf 9445732861622180626480) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7181131823) (lf 837768496066019380) (lf 7181131823) (lf 7181131823)) (node (lf 1044945627757707400) (lf 806229005090111500) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 8707854071681992327180) (lf 7449976939) (lf 7449976939)) (node (lf 3326221) (lf 8560289170271767347292) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7379454313395251101828) (lf 3244381) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 417827) (lf 1135032463510175844) (lf 417827) (lf 417827)) (node (lf 1108007568553951382) (lf 1153018270221000752) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056403) (lf 8191237162221244547104) (lf 2056403) (lf 2056403))) (node (node (lf 101715631349897) (lf 94567664803884) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311925) (lf 131954281414720) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 8117288043145546956808) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889607277) (lf 14764703824) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454623) (lf 131954482855966) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 1144046258425413678) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 9445453618654073847820) (lf 61029942616135) (lf 61029942616135)) (node (lf 14167680482238421467232) (lf 8781541999571487998020) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 59927477723149) (lf 1008908580441292858) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794255) (lf 990868890009886732) (lf 1794255) (lf 1794255)) (node (lf 68726792429613) (lf 96767358402586) (lf 68726792429613) (lf 68726792429613)) (lf 3277089))))) (node (node (node (node (node (lf 286725) (lf 3424553) (lf 286725) (lf 286725)) (node (lf 103365905588364) (lf 1116999922454822970) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925339) (lf 1062947927746248716) (lf 1925339) (lf 1925339)) (node (lf 1639378441399468076) (lf 120956614574106) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1269899) (lf 3211615) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 1144040762276560998) (lf 1466515) (lf 1466515)) (node (lf 8120885333) (lf 990895284127760444) (lf 8120885333) (lf 8120885333)) (node (lf 9224480056518695862450) (lf 891800692518862880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1270064574955216914) (lf 98965711314996) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 106115557187765) (lf 131955623592020) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338141) (lf 9445453616455050592264) (lf 6510338141) (lf 6510338141)) (node (lf 68726792364093) (lf 17180917840) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15100813457) (lf 1144021518340046878) (lf 15100813457) (lf 15100813457)) (node (lf 9445602264933595545776) (lf 1135039059975962682) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407277777123) (lf 9395896332) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002353) (lf 1062957271447371844) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 1135014321366990912) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 990879886938439712) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 8781532969282489057306) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 97317584773261) (lf 3309929) (lf 97317584773261) (lf 97317584773261)) (node (lf 2023615) (lf 810734804009386014) (lf 2023615) (lf 2023615)) (node (lf 8255135771) (lf 1153030368271532102) (lf 8255135771) (lf 8255135771)) (node (lf 16980549861) (lf 9445723845626832846880) (lf 16980549861) (lf 16980549861))) (node (node (lf 1319053) (lf 125357412974692) (lf 1319053) (lf 1319053)) (node (lf 16980091053) (lf 1080958478769815576) (lf 16980091053) (lf 16980091053)) (node (lf 8657838161) (lf 8707709954294892953608) (lf 8657838161) (lf 8657838161)) (node (lf 141304224653533) (lf 7231970450385677025328) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503532199) (lf 878297596391964716) (lf 15503532199) (lf 15503532199)) (node (lf 1459212463387459588) (lf 1080989269927690336) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1621361843598311524) (lf 7231970430594467725324) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 141303956250817) (lf 999907975236288582) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381414440) (lf 1026937276360065108) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839167571) (lf 655411) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 8707863086577828479002) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1745049) (lf 3252619) (lf 1745049) (lf 1745049)) (node (lf 12953526453) (lf 1116985076229275688) (lf 12953526453) (lf 12953526453)) (node (lf 1567320846287716436) (lf 1062971565098647603) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8121131113) (lf 129754184122416) (lf 8121131113) (lf 8121131113))) (node (node (lf 2080595991) (lf 864774700667502616) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 1026930677478359080) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 8781641045777941495816) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634747966) (lf 999895880608383024) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 101716705222793) (lf 878307492130979886) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466157489772093634) (lf 1112477078017802248) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899561) (lf 8707754992490189996044) (lf 136904835899561) (lf 136904835899561)) (node (lf 3383707) (lf 1153042459476590672) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188972292462395396) (lf 3293515) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132504104607913) (lf 131956428505155) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443482325) (lf 15839158380) (lf 16443482325) (lf 16443482325)) (node (lf 958563) (lf 8191147090228696973344) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 131953073455150) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 84671522357256) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114833147) (lf 127556503011396) (lf 17114833147) (lf 17114833147))) (node (node (lf 53330676293657) (lf 837756401438113822) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268288241712) (lf 1135039059036438572) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134706081112293) (lf 8707556834106585333772) (lf 134706081112293) (lf 134706081112293)) (node (lf 2105473) (lf 8560172059089269456956) (lf 2105473) (lf 2105473))) (node (node (lf 1342130966965370914) (lf 1008913530995081268) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876623) (lf 792710508217499660) (lf 876623) (lf 876623)) (node (lf 8255299691) (lf 8781650055176219508748) (lf 8255299691) (lf 8255299691)) (node (lf 3293455) (lf 8781713149551467921500) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548871) (lf 3195179) (lf 548871) (lf 548871)) (node (lf 129754989961356) (lf 109964250579008) (lf 129754989961356) (lf 129754989961356)) (node (lf 14832738501) (lf 846775146571595802) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823917) (lf 130852219371546) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17985536013) (lf 3342687) (lf 17985536013) (lf 17985536013)) (node (lf 1098981675520925874) (lf 138554572824700) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120885273) (lf 999906881429028932) (lf 8120885273) (lf 8120885273)) (node (lf 8121131093) (lf 8781541979780278698016) (lf 8121131093) (lf 8121131093))) (node (node (lf 12550660251) (lf 105562781081664) (lf 12550660251) (lf 12550660251)) (node (lf 12685107373) (lf 131956428898400) (lf 12685107373) (lf 12685107373)) (node (lf 6510338129) (lf 108860778528776) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672121417788) (lf 130856648556636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 123708011454617) (lf 878307491728326696) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602263833815416992) (lf 1135039060378615872) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143526599) (lf 129751768203276) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358969569) (lf 8560280149878373056580) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1597579) (lf 3506487) (lf 1597579) (lf 1597579)) (node (lf 1071961176731410598) (lf 117661167542358) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 778319) (lf 12013928496) (lf 778319) (lf 778319)) (node (lf 13503584176538181550126) (lf 8781541976481743814682) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 96766755176584) (lf 3260781) (lf 96766755176584) (lf 96766755176584)) (node (lf 9076653869361316282518) (lf 1008893187614048286) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 120954265763920) (lf 14832853147) (lf 14832853147)) (node (lf 16443547829) (lf 8707908125872637149216) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832377997) (lf 16107724944) (lf 14832377997) (lf 14832377997)) (node (lf 4362592303) (lf 1135017067461705752) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490653) (lf 8781532959386884407304) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664527037) (lf 8117450194722365145136) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15503515783) (lf 109964250415148) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172896167502018) (lf 1080990369707769956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608659657) (lf 8781496932788888633356) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482770506747171700928) (lf 8560280150977884684358) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 4764803079) (lf 4764803079)) (node (lf 106114751783081) (lf 1135023667417153620) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698586323) (lf 14764703795) (lf 14698586323) (lf 14698586323)) (node (lf 132507192074417) (lf 108862389141536) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954862087250788484) (lf 3449251) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526441) (lf 864785696119324716) (lf 12953526441) (lf 12953526441)) (node (lf 15101305045) (lf 5682227753418909384712) (lf 15101305045) (lf 15101305045)) (node (lf 141303956283625) (lf 108864268189756) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606352326811) (lf 963877532842246168) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325167) (lf 1080989266169593896) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 9445777875628221857800) (lf 1876069) (lf 1876069)) (node (lf 141304358985967) (lf 1153018270220681264) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 828759099802173576) (lf 1026927929101942830) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466157489704943750) (lf 882803942382665736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789159081) (lf 999876089399083020) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260681) (lf 1153043558988234832) (lf 3260681) (lf 3260681)))) (node (node (node (lf 110512261111943) (lf 3244369) (lf 110512261111943) (lf 110512261111943)) (node (lf 8855301943827497320616) (lf 1135030260728823904) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376054855) (lf 17181335680) (lf 6376054855) (lf 6376054855)) (node (lf 2056437) (lf 7231970441589584003104) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 3309953) (lf 3825475609) (lf 3825475609)) (node (lf 35738222026805) (lf 864793392700719162) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025162911) (lf 8191047997842755108872) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816747) (lf 13288210502) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625756967207516225560) (lf 109964250300446) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691323553) (lf 9298023799943902789678) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041039229124) (lf 6493974566855176880140) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023808609) (lf 8781541995173441486908) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 7315267629) (lf 1116999922052169780) (lf 7315267629) (lf 7315267629)) (node (lf 1486246157188972610) (lf 882803942651101196) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846266603) (lf 8781713105571002810380) (lf 16846266603) (lf 16846266603)) (node (lf 3195163) (lf 9445795942803289505896) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 9518817198302440767492) (lf 3211569) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449485359) (lf 1008913531800387648) (lf 7449485359) (lf 7449485359)) (node (lf 14832738445) (lf 990890334647713818) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368016167084) (lf 792718202181648410) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154370567) (lf 3391845) (lf 3154370567) (lf 3154370567)) (node (lf 1515687) (lf 1144050654123114616) (lf 1515687) (lf 1515687)) (node (lf 8120967193) (lf 1071964475467087940) (lf 8120967193) (lf 8120967193)) (node (lf 8389566517) (lf 1044923081460154400) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805797005) (lf 13423370384) (lf 10805797005) (lf 10805797005)) (node (lf 12953559221) (lf 131956697333860) (lf 12953559221) (lf 12953559221)) (node (lf 53332689952801) (lf 127552476479496) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768221) (lf 130856782774366) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 811043) (lf 1008913530189774888) (lf 811043) (lf 811043)) (node (lf 811075) (lf 1035953272043389028) (lf 811075) (lf 811075)) (node (lf 9076843046387410583718) (lf 7305703363693911605260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358772929) (lf 8707863109667572662340) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1089541) (lf 3506491) (lf 1089541) (lf 1089541)) (node (lf 130854635823270) (lf 126457260564582) (lf 130854635823270) (lf 130854635823270)) (node (lf 16040845519) (lf 12617932860) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 1062934181703188506) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 3211631) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 1134993977180651550) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 129754385449040) (lf 14698569883) (lf 14698569883)) (node (lf 1040503) (lf 9445804910420125663264) (lf 1040503) (lf 1040503))) (node (node (lf 1810621) (lf 138551552508028) (lf 1810621) (lf 1810621)) (node (lf 8523341883) (lf 1080958479172468766) (lf 8523341883) (lf 8523341883)) (node (lf 140752589668572) (lf 990866690986868744) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345131196) (lf 8781532981377116962864) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727649128457) (lf 1026927928967725100) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 1144050660901109880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404841) (lf 8191237151226128269324) (lf 132506789404841) (lf 132506789404841)) (node (lf 9482761497348356702400) (lf 8707863110767084290118) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 4764917767) (lf 4764917767)) (node (lf 132504104607919) (lf 1035945575126450262) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 14898937907) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 127554087092256) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 131952939237420) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 7231754255613330292744) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284664) (lf 127555966140476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999887088878043286) (lf 1035935126880305176) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 70922862583857) (lf 1080966176693501996) (lf 70922862583857) (lf 70922862583857)) (node (lf 107598678076773038304280644) (lf 84671790792716) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358756543) (lf 8781641067768174051376) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3959808045) (lf 1116999921649516590) (lf 3959808045) (lf 3959808045)) (node (lf 128106595131529) (lf 999897532694511624) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 1152998479011381260) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244301) (lf 1071986461069115472) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261243017) (lf 3227993) (lf 110512261243017) (lf 110512261243017)) (node (lf 8855301943827363070096) (lf 1035953271707844708) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122609976631495) (lf 135801497845808) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 7305793446681575456800) (lf 2023651) (lf 2023651))) (node (node (lf 88520954929289) (lf 107212988088350) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860085) (lf 1116994971833925690) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 87970057289736) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846119099) (lf 129755660517446) (lf 16846119099) (lf 16846119099))) (node (node (lf 15100813471) (lf 1008893187278503966) (lf 15100813471) (lf 15100813471)) (node (lf 106115557105825) (lf 1080987067548958766) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099008066820260036) (lf 8191075021639542636556) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70926889590849) (lf 8191246189211708604484) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 33538393350157) (lf 878307492936286266) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925325) (lf 1112497969007476748) (lf 1925325) (lf 1925325)) (node (lf 68726792478821) (lf 7305631313796454940698) (lf 68726792478821) (lf 68726792478821)) (lf 3490079)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 385063) (lf 131954483134528) (lf 385063) (lf 385063)) (node (lf 5436465223) (lf 10738393120) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007367613317292) (lf 9445525683944693301274) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 148439304618014) (lf 3359079) (lf 148439304618014) (lf 148439304618014)) (node (lf 1466535) (lf 131951597060120) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 990900775847247923) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 8191345248612301635616) (lf 16980582645) (lf 16980582645))) (node (node (lf 1548443) (lf 117660831580246) (lf 1548443) (lf 1548443)) (node (lf 16980123837) (lf 139654084034686) (lf 16980123837) (lf 16980123837)) (node (lf 6510321697) (lf 792708306576998408) (lf 6510321697) (lf 6510321697)) (node (lf 139105067049149) (lf 140753058660456) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3154452519) (lf 1116999921246863400) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 138554572865660) (lf 1859779) (lf 1859779)) (node (lf 66527500755045) (lf 8560081960708442816524) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224686305) (lf 8781713136357328388164) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622121) (lf 138551888470140) (lf 35737416622121) (lf 35737416622121)) (node (lf 22549241934) (lf 13154312260) (lf 22549241934) (lf 22549241934)) (node (lf 8855513644349823500462) (lf 8560280126788628873242) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253523) (lf 3359091) (lf 1253523) (lf 1253523)) (node (lf 8120705081) (lf 837761899331797032) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 1112516666074136668) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089207) (lf 11811815472) (lf 2089207) (lf 2089207))) (node (node (lf 2214846491) (lf 878294296514854936) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 6862963506918730334248) (lf 12953575611) (lf 12953575611)) (node (lf 140752589652128) (lf 1152996279988125704) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445872510601273245884) (lf 8191246178216592326704) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 89464347826477860678582280) (lf 1116999921515298860) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12027736546106338197510) (lf 630578722608611336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 9445615748240659480588) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 999920069864292432) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 13355901063) (lf 13355901063)) (node (lf 106114751766673) (lf 1144031966183538774) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804051) (lf 15570722920) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731837104) (lf 7231916398394055458848) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14429642899) (lf 3359103) (lf 14429642899) (lf 14429642899)) (node (lf 8254873627) (lf 109962840899630) (lf 8254873627) (lf 8254873627)) (node (lf 52232909938719) (lf 8559919828922833928200) (lf 52232909938719) (lf 52232909938719)) (node (lf 8523849851) (lf 108864805060676) (lf 8523849851) (lf 8523849851))) (node (node (lf 1318945) (lf 1135014318682636312) (lf 1318945) (lf 1318945)) (node (lf 70922862567457) (lf 1080981569856520236) (lf 70922862567457) (lf 70922862567457)) (node (lf 13134604257418583777348) (lf 7305604284502109274124) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 9445881521099734106334) (lf 8781713125362212110384) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1342104577880981538) (lf 878304193998700596) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1044945627757707400) (lf 9395658764) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742819) (lf 8781641047976964751372) (lf 7315742819) (lf 7315742819)) (node (lf 3162383) (lf 8781650099156684619868) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7379454317793297612932) (lf 3277149) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 417811) (lf 1144039662764933220) (lf 417811) (lf 417811)) (node (lf 1108003719927611542) (lf 1153057306105086000) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056371) (lf 8560172043696106668064) (lf 2056371) (lf 2056371))) (node (node (lf 828750302635278472) (lf 94567664214060) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311917) (lf 1135012668878323776) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 8191075019440519381000) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 68727732019261) (lf 14898937936) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10805780625) (lf 1116979578335592478) (lf 10805780625) (lf 10805780625)) (node (lf 141300197695665) (lf 1080966177230372916) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365639) (lf 96766418878476) (lf 61029808365639) (lf 61029808365639)) (node (lf 14167680482238421270592) (lf 9445624786226239815748) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 103915728511117) (lf 1008913531397734458) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925327) (lf 990890333708189708) (lf 1925327) (lf 1925327)) (node (lf 1639378441399517284) (lf 103364428267546) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293473))))) (node (node (node (node (node (lf 548869) (lf 3457321) (lf 548869) (lf 548869)) (node (lf 129754989985965) (lf 1135009370007896122) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794187) (lf 10335182874) (lf 1794187) (lf 1794187)) (node (lf 139104396091627) (lf 122056126218266) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3244383) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 136355549110392) (lf 1482805) (lf 1482805)) (node (lf 5839167513) (lf 1112497972765573188) (lf 5839167513) (lf 5839167513)) (node (lf 2007157) (lf 8117459193125526880288) (lf 2007157) (lf 2007157))) (node (node (lf 1270064576834289691) (lf 107214464483380) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12953559227) (lf 1008923973939626070) (lf 12953559227) (lf 12953559227)) (node (lf 53332690051153) (lf 96766150443016) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672658419804) (lf 122060555403356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15101075617) (lf 878296496611885096) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595545760) (lf 8265105220901695832128) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608643271) (lf 120955675049996) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002337) (lf 1071964470836330564) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 131403519221927) (lf 1144019867797536832) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731143) (lf 1112519960582537248) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538450182222) (lf 9445615755937240875034) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 97317584773257) (lf 3178861) (lf 97317584773257) (lf 97317584773257)) (node (lf 1368215) (lf 837756401773658142) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 1153057307581481030) (lf 14967087323) (lf 14967087323)) (node (lf 16980549845) (lf 8707863089876363362336) (lf 16980549845) (lf 16980549845))) (node (node (lf 1548449) (lf 126456924602470) (lf 1548449) (lf 1548449)) (node (lf 9298023808194401697964) (lf 9150359763266782461976) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510223393) (lf 8781496930589865377800) (lf 6510223393) (lf 6510223393)) (node (lf 141304224653501) (lf 9445579739234849751088) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503515811) (lf 878300894926897196) (lf 15503515811) (lf 15503515811)) (node (lf 1459221259480481796) (lf 1117024664016584800) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361843598295080) (lf 7305757406889440149516) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 141303956119745) (lf 1062958370958999622) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1613957) (lf 3178821) (lf 1613957) (lf 1613957)) (node (lf 97318524526761) (lf 1035944475614822484) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 1466448) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363565) (lf 96767761055776) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295441541) (lf 3375481) (lf 14295441541) (lf 14295441541)) (node (lf 12416622761) (lf 783720902826508332) (lf 12416622761) (lf 12416622761)) (node (lf 1567320846489067604) (lf 1062971569863491678) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 8658034793) (lf 130853695766576) (lf 8658034793) (lf 8658034793))) (node (node (lf 4228112411) (lf 878307490654584856) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 1035937876733116456) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 9445723832432693313544) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634616894) (lf 1044931877553176624) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128105521225897) (lf 109964250431534) (lf 128105521225897) (lf 128105521225897)) (node (lf 7896134315035445444742) (lf 12013600776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474212521) (lf 8781541968785162420236) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178761) (lf 1044957166320730192) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188972293469052934) (lf 3342667) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 132503030800529) (lf 131956429316192) (lf 132503030800529) (lf 132503030800529)) (node (lf 16443416773) (lf 15838666860) (lf 16443416773) (lf 16443416773)) (node (lf 1007715) (lf 8707655924293503942688) (lf 1007715) (lf 1007715))) (node (node (lf 2214797335) (lf 3539327) (lf 2214797335) (lf 2214797335)) (node (lf 1126003273486450842) (lf 1116988374764159022) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105785658228184424664121374) (lf 6936669400828223897608) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599019) (lf 129755526299716) (lf 16980599019) (lf 16980599019))) (node (node (lf 1297071879269629976) (lf 878304192522305566) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 96718788228421268288241696) (lf 9150422825756193669166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 130307766132933) (lf 8781343810401557757964) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023841401) (lf 8707746011679214305340) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1417261) (lf 1026927929504596020) (lf 1417261) (lf 1417261)) (node (lf 745539) (lf 1112485874379390988) (lf 745539) (lf 745539)) (node (lf 909419) (lf 9445732841830971326476) (lf 909419) (lf 909419)) (node (lf 3326223) (lf 9445795936206219739228) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 1062952877965025420) (lf 954870336271843392) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480325) (lf 882803943590625306) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091565) (lf 140747824168986) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 147337511018500) (lf 3514795) (lf 147337511018500) (lf 147337511018500)) (node (lf 93696104730989123072213014) (lf 139654084452478) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967253) (lf 1112511166905303108) (lf 8120967253) (lf 8120967253)) (node (lf 8121131061) (lf 9445624766435030515744) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698143899) (lf 105562780491840) (lf 14698143899) (lf 14698143899)) (node (lf 139100906021037) (lf 1117015862554853472) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838175) (lf 9127460872) (lf 8657838175) (lf 8657838175)) (node (lf 114852565098911132447113276) (lf 140752253354076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123708011454609) (lf 109964250382376) (lf 123708011454609) (lf 123708011454609)) (node (lf 565315) (lf 1144046259633373248) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 130851279847436) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358969537) (lf 8707854102468317904964) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 130853696299174) (lf 123158725222496) (lf 130853696299174) (lf 130853696299174)) (node (lf 909391) (lf 11812134960) (lf 909391) (lf 909391)) (node (lf 132507192090799) (lf 990876586591518746) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96767761850508) (lf 3309933) (lf 96767761850508) (lf 96767761850508)) (node (lf 1515577) (lf 1026907586123563038) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 135804450734160) (lf 14967070931) (lf 14967070931)) (node (lf 16443416757) (lf 9445777888822361391136) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832607393) (lf 136349106659448) (lf 14832607393) (lf 14832607393)) (node (lf 4362592287) (lf 8265105198911463276568) (lf 4362592287) (lf 4362592287)) (node (lf 123710025212065) (lf 9445615746041636225032) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104664395965) (lf 8191237171017337569328) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8486285992611741450374) (lf 954870334929666092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 1117024664285020260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608659625) (lf 7305793435686459179020) (lf 128108608659625) (lf 128108608659625)) (node (lf 9482770506747171569856) (lf 8707854103567829532742) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 188423) (lf 3342661) (lf 188423) (lf 188423)) (node (lf 97318524493969) (lf 1144030866671910996) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698602707) (lf 14765416540) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363505) (lf 10738073632) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 109962706681900) (lf 12953526425) (lf 12953526425)) (node (lf 16980386013) (lf 5903588682303826657288) (lf 16980386013) (lf 16980386013)) (node (lf 141303956185273) (lf 12617121852) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122608365609119) (lf 1008889888743620632) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 1080990365681238056) (lf 17114325151) (lf 17114325151)) (node (lf 59930162520133) (lf 8781713103371979554824) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358985951) (lf 8191345257408394657840) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1044936280432255142) (lf 1035935128356700206) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128106595147973) (lf 990866690986631176) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835670185) (lf 1044912086343876620) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326217) (lf 1062977062656868432) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110510650499205) (lf 3260753) (lf 110510650499205) (lf 110510650499205)) (node (lf 8855234388183685070992) (lf 1135030264486920288) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6376054807) (lf 17181892736) (lf 6376054807) (lf 6376054807)) (node (lf 2007267) (lf 7305757417884556427296) (lf 2007267) (lf 2007267))) (node (node (lf 3825410057) (lf 83572548526104) (lf 3825410057) (lf 3825410057)) (node (lf 35738222026797) (lf 109963646206010) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862863) (lf 8707556831907562078216) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114816731) (lf 120959567364166) (lf 17114816731) (lf 17114816731))) (node (node (lf 1297089473536073752) (lf 954849991749959710) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 141300197744817) (lf 9371810776238875213870) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008067021611234) (lf 6936696424625011425292) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023808577) (lf 8707854098070271393852) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 4094009357) (lf 1135014320561684532) (lf 4094009357) (lf 4094009357)) (node (lf 1695949) (lf 882782500765073420) (lf 1695949) (lf 1695949)) (node (lf 16040943843) (lf 9445795892225754628108) (lf 16040943843) (lf 16040943843)) (lf 3277083)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 3288719399) (lf 1026927930309902400) (lf 3288719399) (lf 3288719399)) (node (lf 15906480269) (lf 1062947928685772826) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 8191147086930162090010) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 148437157003270) (lf 3424613) (lf 148437157003270) (lf 148437157003270)) (node (lf 1515671) (lf 1144050657881211000) (lf 1515671) (lf 1515671)) (node (lf 1549304248956272664) (lf 1112519962998456388) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 7852564565) (lf 1062937480238071840) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684894363) (lf 116557897359444) (lf 12684894363) (lf 12684894363)) (node (lf 139101174472885) (lf 1135032460087623780) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329633) (lf 129751499767816) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768189) (lf 140752387571806) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15235080355) (lf 1026927928699289640) (lf 15235080355) (lf 15235080355)) (node (lf 1614019) (lf 1117018065336205412) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 792710505600253964) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751857) (lf 8781650085962545086532) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 872488965) (lf 3178813) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 16107765955) (lf 1450033) (lf 1450033)) (node (lf 130856783569094) (lf 12617441340) (lf 130856783569094) (lf 130856783569094)) (node (lf 140203773452463) (lf 1071941381092147226) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237139) (lf 3285391) (lf 1237139) (lf 1237139)) (node (lf 8120639541) (lf 1144001176435408926) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 130853897093200) (lf 16846119067) (lf 16846119067)) (node (lf 974951) (lf 103365904662576) (lf 974951) (lf 974951))) (node (node (lf 14832607373) (lf 139647641542782) (lf 14832607373) (lf 14832607373)) (node (lf 4228243487) (lf 900822190659158046) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095008) (lf 999873890375827464) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445872513900345000124) (lf 9445615768031868780592) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10920940896786848227366) (lf 1035935128222482476) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1630279) (lf 1144052859924365436) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 8560172032700990390284) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162371) (lf 8781650087062056714310) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849681) (lf 131955758227542) (lf 132503030849681) (lf 132503030849681)) (node (lf 51132995625029) (lf 14899634270) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419314353) (lf 129753110380576) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 1135001673762045996) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 630578719991365640) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933496) (lf 129754989428796) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140627843104918) (lf 131954482806808) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222010401) (lf 131954818514988) (lf 35738222010401) (lf 35738222010401)) (node (lf 13134604257418583777378) (lf 6493947545257412608012) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 140204578824415) (lf 9445723854422925869104) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7181033517) (lf 1135014320159031342) (lf 7181033517) (lf 7181033517)) (node (lf 127556839325892) (lf 1153019920025387016) (lf 127556839325892) (lf 127556839325892)) (node (lf 9150666052578913616040) (lf 8191345237617185357836) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260685) (lf 1153051255569743952) (lf 3260685) (lf 3260685)))) (node (node (node (lf 6198790635083801870468) (lf 3178845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 434227) (lf 131956697751652) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 1112518862144634928) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 882793493264105504) (lf 2023603) (lf 2023603))) (node (node (lf 10805780617) (lf 92368641548328) (lf 10805780617) (lf 10805780617)) (node (lf 68723570860077) (lf 109964048859200) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194702) (lf 6936696422425988169736) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9372081034554964132026) (lf 130855172161606) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677910169) (lf 1008913529518686238) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197728433) (lf 9150593962542034059310) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099008067021611204) (lf 8707583855704349605900) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 70926889394241) (lf 8560181070686570725444) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 59927477755949) (lf 109964250529850) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679499) (lf 98415686582284) (lf 1679499) (lf 1679499)) (node (lf 59930565189677) (lf 720660608143589402) (lf 59930565189677) (lf 59930565189677)) (lf 3178785)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 516143) (lf 1116998270033264704) (lf 516143) (lf 516143)) (node (lf 6376005711) (lf 16577200160) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 882790194729222170) (lf 1957999) (lf 1957999))) (node (node (lf 1216014783430770694) (lf 3408231) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1466519) (lf 756691608480841758) (lf 1466519) (lf 1466519)) (node (lf 8255152219) (lf 990900781685899334) (lf 8255152219) (lf 8255152219)) (node (lf 16712114405) (lf 8560280130087163756576) (lf 16712114405) (lf 16712114405))) (node (node (lf 1810587) (lf 123154967126112) (lf 1810587) (lf 1810587)) (node (lf 12685058221) (lf 6862900447727854010392) (lf 12685058221) (lf 12685058221)) (node (lf 70925010313297) (lf 8117360100739585015816) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719085) (lf 130857722298476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6912548903) (lf 1135014319756378152) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 1080987070233313366) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 8707655913298387664908) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224686273) (lf 9445795923012080205892) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1122437) (lf 3408193) (lf 1122437) (lf 1122437)) (node (lf 35737416605737) (lf 139651400097918) (lf 35737416605737) (lf 35737416605737)) (node (lf 184724396580942) (lf 16577495108) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762365821102) (lf 8707854079378573721626) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295441555) (lf 3391859) (lf 14295441555) (lf 14295441555)) (node (lf 3825541145) (lf 109962438246440) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861204) (lf 1062970470351863900) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023655) (lf 120958090969136) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165851) (lf 878296495538143256) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 1080958479843557416) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 8191345235418162102280) (lf 6913040483) (lf 6913040483)) (node (lf 2089087) (lf 8707755012281399296048) (lf 2089087) (lf 2089087))) (node (node (lf 97318121824393) (lf 1135014320024813612) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217821735768159698950) (lf 1112466082901360648) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789388489) (lf 891789697402585100) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326211) (lf 1044956066809086032) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607917) (lf 1026943873429831776) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916741) (lf 15570231400) (lf 14295916741) (lf 14295916741)) (node (lf 1153054011731804336) (lf 7305703374689027883040) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14429708439) (lf 3383707) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550665754) (lf 1008901983707070510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451359) (lf 8707493781512778776584) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615675) (lf 13153992772) (lf 8389615675) (lf 8389615675))) (node (node (lf 35736342749209) (lf 774706006654812190) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862534705) (lf 1080987067414741036) (lf 70922862534705) (lf 70922862534705)) (node (lf 130307766132963) (lf 693631313797922828) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881521099734106302) (lf 9445804919216218685488) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1342130966160048162) (lf 878307492533633076) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 127556839325832) (lf 12013633548) (lf 127556839325832) (lf 127556839325832)) (node (lf 8255283307) (lf 9445723834631716569100) (lf 8255283307) (lf 8255283307)) (node (lf 3211535) (lf 9445732885811436437596) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7379454317793767399558) (lf 3293533) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1482931) (lf 131956831969382) (lf 1482931) (lf 1482931)) (node (lf 1108007568553853078) (lf 882808893070671932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859795) (lf 8707745996286051516448) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 107213927612460) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 1144019868133081152) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918370892693662) (lf 8560009900915381501960) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889492573) (lf 15570108496) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12953329817) (lf 1116999920575774750) (lf 12953329817) (lf 12953329817)) (node (lf 141300197695649) (lf 1080969475765305396) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808136231) (lf 103363488743436) (lf 61029808136231) (lf 61029808136231)) (node (lf 14167680482238152835136) (lf 990899676335702084) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 130304812916909) (lf 1035935129162006586) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695883) (lf 990868891822161932) (lf 1695883) (lf 1695883)) (node (lf 1639370194860933164) (lf 107762474844186) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3326241))))))
set_option maxRecDepth 524288 in
private def p35598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2441f836493f325bc0ae853c92df0574041896f13f214b40578171213e1dac3ba8929126e24bc35e903d0b92244a4fcc96f13e7276c16ec15d01060b724edc085028604f470b496f82ba0214041907d02aa14b405781710ed624da49dc159143d208e35d82d50da51d26251814902091d0e151838a8587061c1c4417d83060e220b8c7490e8604a47ab874902e20ffc20380851c3a24ec0a48f5b09fa208c161874302fa060c0938f2720f60b6c50389fb13e612f417d89f90196276a49dc74912760b0a4b5d0b101151d261618185010602bc161cc7b18f2102404283ff12d623cc0b8896f1202087c10e82211ebe05d483e8155126e18fc26a84ed0e92246c46e88e311be233441e882918fa23bc069828f05860afc15a892f11ee41bc4824c7d810a03640618153120a0d1c1a089091fe224324b8c7df1093234c424496f92d623cc0b88085069608ac153817502a525ae0428e1d029204f47358145028e31ec63c896b0302061c477890d05760da4420883d119a237c41488dd051e066c10e8901045e08ac30f834d0e9224da4b5c0851c3a05247ad813d1cd604ec20383ff09fa208c48482db024e3c9a49dc17112ea25ac04180ad18fa01c47a6893b0a32125424584911eae25f44b8896f0d421b5422e86d1052e0f4c23e496b82e225aa3a1c171010a38740418e6b027a0b7605788f282e30214854817105ba24341a0838b052e054a16ed0a902e239ac042815509aa31ec70e840707fe035c49b84f70662037c0a983470696242448082dd05b608840ea87431e4e23ec46e831f11be241441e8ff082e305c485480831b4631f448f88ef092a122c248892f1236245c06f844b0d4242e423e86d11e6e0f3c48950b9871e42ce01d90b3011141062e79040a16f112c23e50b5871e022c859c3a521631f6c41d884ea15f020c05750ad869608ac1538152a157215446287e0a153020c0b980aea14f220c4688868a14b10a4029808d2147403404c48439086211446d40d782ba0214016802b003200841ff90a102aa13d41a7815301ae247c0b288eea14323cc0b1891ea13f23cc0af88ee903f233440f483191be20c284ec1631275426e0af816512e9256e536816512b542660d1822b0526073a84bc34b0455425613380aea12716d484650918a7e1552847c90d125e1dbc49b508d834a1652844c33f2111422e2af8684a0bb1aec16a905ca113068c126822aa10f1aec2e286d2a10b1aec82e50758d760b5434e85cb0da541be2e588bc94c70d3431e4a1b94c62a1c3bc8a1aa02b1a948374a95859a0d0c1328384944f289c54a4a71836e0a3c80a8800944f41d45134823869229c23e1c7c310450a2613b8288a1071af4372875ca0b7133c0c380850106416a840c261041141fe46f88c695172a2c3ba8a1a900f22ec403507d810a13c40aa4a71810a0a0437882e8944f289c3bc8a7091972334465507b8052006437287370d4e1aa406650798d4a1cda83bc16112d141d63b6876f142541ce31a822ea0e31b9439a506f8c161cd2836c81d119105660ac8a6d0eea284a0acc7730ef2288a0aac15505460562835c7d311a61fe2834c6790e65056e1a7815aa0cf1f0c421415b810a037c0ad48a191762282832c6bb0d3e418c14a86d2917b1aec35182cb0da51f163e288bd0cd1418e2a18594907f20fc40ec8d7103941863788760904b1f14412828ea0bf2104402c8cd1009227646f889ca0bb1a74369505b863a04e282cc3150199415e41e83628fd31b9439981ff0e6d1f063e087e882b713d40ad505585021af43788684851b09fc14650539d8a07cc6be4a918eee2a42593c1f31643178430042318dca1d7a117c22f054208c239ecb27091e2c8239cc73d0cda1ce2828c2810dd60b9a827c6c101b6112c23d504d8d761a7c81f503b85020b825d9c6bb17650cb61968bb586d20a3c80a883c8aef1aec81d45718d7e069c2a48592871b15c4337857687130e34149838897670b5435086d697172e2c5d9876b1769412e355856c914b1e541a1876086fb0df41b782ac8f7b1ef445248ab9156212e462884aa0930a841c2504785a21b627fcc0451ff10f261cc83c8a08b1aec8205043810601142088092a0830b5436c4a95952a29a43b88a1e83a719b433d846883a3074414a81d2a07f0b5436b40d781b2035c27c8407006540f616b86d8a0770b5c36b50398356150c2c950378d3e1b4281ac2410fa6234c40a480b91a2202a3ddc08b0faa1eec42583a6a06715442ff50318fae40be45b887c901f1ef4407502d895e1a12406c8d3101940ae02990298436026a801d0031019409e259840aa04b013403250238bce08540ef50218d3a1b5280fc1c900f50b4e16981cea03b0b3c1c5501b91ae22fa428c8d110a140662f085fea02f0a3c40d901591be2092809c80b11a21f42808c053013503061a786e50181403e1f281dea01b1f44805c8d10fb9402607a82aca00f23443f550058fda400e46987dea00322bc44587d89fff12f4349870a81831af427887870ec102f605e80c100653ff621a86409ff70d2437882e49ff310441d84ff7859e062407e46378d7a18dc5d8c1ab0b312d465d8859f16a13fd60d285929fe7024410741c781b611ea0e0c1c703820ab25d1c6b70d722e8a5b3c32b065a2d9a7f8c2b105da0d927f7c53f0b012cae15882bb1655) (ReplayFast.packedGroup 6 0xa047fd487d942a28a43b68a20909b21f445b884ca253124426251278dde1d82892c7050c01448e01f8076a1c70d6487142e585020d1c17251218fa6234c3e4911f81d6018a88ec987135608f44d250bd87ca0f8c38290bca237024448851198a46130a5aac2db16a9445e34290e9073a102a88ac00503bd444e1ac8242a19310a48645111840e2b2a40cc83b1031443e22586848b4f15342d350bda17a1802886c1b5204922fe45f8668911f443408447f5911e1fd2886c00f03c5442e1cb83d5144d1f3645b87cca21300ec2a887baa20f14742605105827e14440758168a2070f8c22c9101888643fe26090fd90f221aa454c8a911a621aa876c03b2137426c0454069881a43b2033c0690002019a87dc459098143e622c90b89fef3fdc16790f785460e0a876c39721da134a87ac46108b643a2878c39721e143ce3eb90c102dd43c602383b4a1db118422d90eca1df068c11642e385020b8a3f5c7eb11a21fda3ffc83b0ffd408646987ed204143b6874840aa16f1b0485b50eba0761bda874c5f10bde1a12873c35902d543961628382902f222c40b90d2a1c7082c56650e1a1be3ea42158fa4a1bf108420f8fb6a1bb07b43004f5f8a623d7a86dc213158d43663a8863ea1af1bac17150d5873a1a12869c213048543461678382a19f142426150bb87ca42ea866c0f700f1432e1058ad4a193108c77650c783ee07d46e250c585b60c023edc83b0fb5430e20f8ef0a18322dc3fd487991a621e223ec6c108f942fe2938442a17b22b481784c2a1770b6c0f050ad894e1d4485650af894e42b629684fca153147c22150a18a56110a84fc52b20f942762928442a1371f6c41d88730885423e01b808aa0ff29a4438507d90d6110a83dc3e518f941de36086bd0a0141be36086bd09ed418614e86810b25416e01b80648fdf22dc3f750418c9e18fa810c2db020d3fc62938e789ebf1d4427e4f5b808201f238bc7170e461a127abc05b07a20f227a6c22b0c8531f663e808a9e6f1c140fd86012002023243fc4ff10fd3c9e1b8837f055938761428283006531f6800860098f714642938e9c98f314646eb4a918b120f3c1e44a8b85b62b2a534c88b102d143e2878a690a1a14647ef4a698a1e3f142828fcc8a1f143c292851b1f7928ee0e580f900f9289e023840d08c60eba511c19f1fdd22be290844289ff222c45744fb89fe0fec27d49f387fa101427c49db81ba11ea4c1c6bd069241823b0c6bd0ec10b8614082e092772a2c54347dd80c61f1e3ee88d10f8d056649d8159152229a24c0c04b12fb022c3e988d30f92018a4bac42312d3022c4b1c7db107621cc21e495f8fb6178441d886790ce0fb24adc38f007610ec1d2894f909221aa49bc03b1267022c486c43b120b1f6c41d887285c30d1c17048df86860e1236ac6bb0da9237635d90408f9723143e546d98d760b442e486d8897b1aec36c40d7840a23ea054c4bd11ba24cc054815d063a0e2446f80a902ba1e2406b89f291bf237405484bd20b624ca46ec15d215d05c64b1895f03aa259206bc40707fe13f44a784f6815312f40ae817101ae02a44ad483da0fe2372346c7df05bb234c45440d781ae057416e8c7902e21a3404180af02ba0214203815507fe13dc06f8153068e0ca426a891f121a24dc48481650d6a1b8c41e88ee8d1b1d9441f8a2682e3057404180af097a24cc34682dd010a05740aa84ed18f2035c46f81710f3224bc70e88ee91bf1d94847883f8d764082346c0d7126e0b740ae808501b2054c1a389090dc61ad425e893306520a940aa84d50d1a20f63a388dd11be20f463e468d8eca385c8474311810a42b216ec0d7097a0b74188868d1e4e288a346c171097a057420383ff0d1a276c280883f215e24da41fc15d0ede42bc360909f125e385c499468d82ba260c4c0876f12fa1aec70b8a3a86230b740b880d7080e0ffc27e89db12ea25a43b8898285bb035c20383ff05ba13f44f942dd82ba020c63d8f370eca12f40ae8085010602bc4f982dd126614b4197813906221e6406280c305d624244978917120a0af43468ff1107e0a2279bc15d1477020c057909e92b7256c51140d7897a057404180d7015e24cc3c38f26815324cc0548a3a81af057404180af01ad3c9e0ae8e6b899e14f270bc2d7204102a604180710151253e042834101be054a4a2c9451426426c4a749459c2e42744a24e1782ca41da50fc5cb1045035e06b890c92df0d0c3c9838a897b25bc0ae8083015e247c50f84bd1c2e23ba25ec0c5097927ce0ae808502aa27ca70bc08302ba02bc042816105ba0d040a980df0916246a25ec96f01060574057891f0df2101c1fb84d3122e12f42938f42943f25bc041815d015e247c486877701ae42840b28a1f11dd25be0ae808312de31ec70b815d071204d429e4e1d891a246a70bc96f02ba020c63d87a902ba020c057892885bf09e416f4c7b815e243263cc08513f30a5c149815292df0574041896f02e21dac4fc907d015e24da4fcc9f905b925be3b289f912de05740428083015e0b7483e815509aa24dc35a86dd18f20cc43a388ef11ba0aec46f883d02720bac1b24c7982ba287e04280d902a60ca40aa84d5126e31f435a86dd0e8e281e41e89fb91be23724fcc96f02ba0214041813b065e27e43b280af213e04e417580c3018a241448b82b10d36)) (q (ReplayFast.packedGroup 6 0x2172895d217225548b60d88064a2ef17a4219864522ed48562169214a4570b2c36a52298176114a913c3bd21564042912c7df244744bc910c1eb0115487e25a8684a42f1f248979216a43b227c4488556a437104c309912d8e561c6489b912d0d0948661a288bea387011c8e1521783d6423a90ac1490131484e3e89211a01645b28eac04123a9483e0e28076a41b1c7c342520b88264826392861294771f643e8880f201628ea903c0a7240b010407b91d4a40723b4900c7df23ff44bc04651fd814a080482151fb8fa2023a845c565211547e62a1859290c3155c44c8860a3ef403c8a9516d885e45b28fac3ef07fa185a8f9c8a1105147c6225847aa3df17a43248616a3db028404951b1885e46c28f5c7ef07d947a62f486450c2d479e8c48876a013127426040fb81f640228e4c49d239147963ed8088a3c703dc03b51e189ca222442b51df881e15ac30d86a7076947768978088a3b71a9c39b51d9881e194c2b38616a3af002c04b51d587a2016c03c51af8c96230c3a891aea3a71d4427b51d1a01602628e7c7ef0fc602628e6c6ff0c09472e2c483c4a39314142605027886a409a8e3c3af238b1aac2b751c388aa0ed28e0c05b006546fe20288c2a37b1bfc30051bba09e0f1a8bac21322ea46e63ef809aa2eb20342f0821322ea21728dbc82b114d46d60ef91b39022219a8d8c04b205146be202863883230e040538190a35b22cc44f51ab912e0f3c00b83b2a35300ec22c83a8a34f029c0e48272a34b1f4404643bf8c8613ec2bc846b077d468e01d91a188b20e928cfc4a1020d467622f8684a3370e043278272a33318048cbc3eb0985465625988c2a3271a7c2d585430add46463a887b0a31f088445c8628a31b010402d83d100f5462680384a1231204128c5d007094204248c4c0111055461e2bd83bca30b22e442c437b8096018a1b6c36d06f5460e01b8088a24703dc8915181881a011c23183b4a2ff11b47af517d8bc220aa8bdc3cf144d45e621991778b1218f28bac01303bd45ce0258098a2e307e4847516f88660f1a8b6c04b0442026a8a9c04b0135450e045800101354426109809ca207084c0f050e189fa437e378834905c5435e10d9010a15b05243a4909380120262846c5db043618aa7f7c589079107160df81c505593d7e02983ba9523012c3e8900b013528ee04d800b03bd288e80588ed84264042475c2130135235e01b915291ab146488148d3883a450a468c41d087923361c79108918b00fc51d48c3886a3d7a460c6b714451b2e35b8fee8b071adc2c145818d6e16021d2c38f07490ea61c783a887470e3c1d143a7871e0e9a359c6b30d951d1e35a87468e971ad43a547458d6a1d121dfc391077d0ee61c883b8877b0e441de428b84ee0a2a1ddc391077522fe14090d69177438445bc41d21bd225e2198a90908b10d48564809908a2022413c8cd104d20ee4668896802b20ec00a4811907620423f9c83b0fe51f9e41d87e68a83234c2a0485d91a6217244cc8bb113122ce46b88be912b235c46a489191ae2252445c88b11d920e64458838910722dc47547b9918a1ee243ac8c510e9215646288549057234441547b791a21eda432c8d11165218e46888828cd3230c3344861918219a22a0c8910a810fb643183ec90bf21841f6485d90be0fb2416c86507d920ae42e83ec851f20b4147482990560a3a413c829051d1efe413828e802b1efc00a47b98f7200523dbc7b7002940462149010a10f01041d84e178d76385a36cc7a50db1419635f908c93b71afc849445188a2276a118c6bd04610b5616a9086a0c716ac83250618d7e418a54ac7931529229635e88a4a07b1aec81e50378d7640da823c6bb208d40fe35d903ea0731afc81c4111810a04421e6c39907990f161cc83c48ebb1af43ae4b2b857a2caa174c28105d10b9e14082e68ebf1af43af44538736114a36bc6bb0dad1b4e35d86d28da31aec36843af872e0eba3b1c6bd0ec5165635f859497631afc5d845998d7e16622c8c6bf0b213fd635f8ff48b271afc2c945978d7e165a1e5c39907950f1e1cc83c68a970e742a543ad872e0eb21dac39707690ece1cb83b287630e5c1d8419985060662049c0830125071e36081c688f31b0423c44818d82120223dc6c108f511fe360847e8cef19dc83050758f2e41d2826c5c520992e8e3598ba29ff30e5c7fc4889916e22228b5c433081544de2559136a2d31b1c58c516788da0fb41dd885f11a6214a45cc88b117145962b085690d09458e1cb83df076145863a0862a8fa7234c3e9437b86f6455a8afc05307221f243ef885300c6019404c809b0776034c19b819d22a51f4e3e9915ca2af015c8ab515d83e6022a8adc36d045209ca8acc5790ba5455e02c82aca2ab176c3155153a0b6018c8a8c2bf14e1453e21a84a70a5e13e28a6c86b2297234c3e9914983e602328a3c48700c5451601d9140a28700dc8a04a27872e289a3e7c83b0f9d45064b180888103072403fc07f002e020289fc705098544f6026905aa27703ac28e816ea273013488f501b851e19a480d8826a26f12a43425135801e04223ddc03b0f7543868708425084e3f2a43fc87f0c0544ce0e582ac905f203c3f847fb851e211441747ed91a61fb23e6c7cd0ff544c63e4912f91a61f4a896c39b081544ae01b910c9ed33d8c37f8f689ff7) (q (ReplayFast.packedGroup 6 0x4de49ab8ee5081a3c240898e09094210446c5840f1e323bfc1f981fb0e0a02343eb902f0986147c2838f1d1e22230c78d937b8bb63cda9bcd3571dca103478481131c1212842088d8b081e3c6477f813b0846049c76a81fb011a1f44805900726d9428e02590a2a0831d448205377881e3c64208914b1b154dd643592eca6af4d5c77f537383f218029b8c13b09f14dbe3e8915ca6db424c082536ba06213029b4c86b08794d5e211935710d644bc43c93391b16105c20a813102363c647848ed51c124d9e28c93658e0a4d8e25084c2a6af475c21d8f0902524d5a87dd1d70a32127487d886aa6c3116425f50fb90f243ea9afc41f26b64d7643591d6a6b7127420f885ca6b3014c1de53578a4e39528ebc519087520560f6821304862054409880d2016475c950535584862054409912f2016022c0008096a6a707e40465351a25e402c9a18088a0bf00f482f534f8e82139a907c0fb241d213642684c4a69b046c704534b874a21342605349806e012c8a9809920b6018c19b80d10472067446b53478076149c0f9909aa68b108c21d520f814e483a9a1c00101314d062f081e2a67f01341dd533d8a32116421d933b929e0e9299cc03b01114a4687e843ea0bf105c948503f833e167c0dd461d8ec61d74149866d0da9173e2e7903e8c2b18541fa861c914b1b9427588a48dd313ac452867b038d0da682f83688dcf1b9c374840a86730ce43a25337842a078299ac3d300b63fba5d9d04d17660eca999c7b30f621a7481f47bb871e1eea3c3c6e50f0e1cca998c6e305bd4cbe0c38315070d2e6636e8744972f0bec1444b958f0a0d3431a823086cf1dac1988366969318c43b14b47821a0b925a2cb9516922d1c2ce8b44972b2e5c2d185a117292e5e5cc859f172d4cb6211843d25e6026a995c5e90c314ca63728760a19f127486753278292128c9608098a64b129c21a840aa64700040445321884210f298fd2f320213ff63a88ffca63b461c98dd2e511a135666ac839f07b14c6697192eca62f147c21c41958bb21be430c4193832a064c98952618bd249842055315900e2082989c1b70aae22444014d599ab23422988c52d1add4c3e22f923aa61b4bcc21d52fd8bda17ac8cec4672339356697e8d591d9a3b3c20e81331da24bb4434900b22e604f4985c11b1bf94c268c19307920a4bb297ececf1d9a107497e8d7ea3a7107489cc527227236b6974843a9ab335640928e489b5718f44f9c7510a7a27ca6b7c43523a535666848ecd1d9e108c1ef93071b4a35bc985843b008e0e444348d59105636b42f084551b56159c1da4d59a612044c6ac4dad90d621e443483911056485c2ec85e11b5a36ac32285670c26460437c84bf1b514c262509308a6171464984c1291b514c1e4698ecea5fb00dc97e8088a60b1aec2e847b98f721f52981c56723d14bf689792fd260321ac21d52ff8bda17ac230845b0d094bf602687d10faa21443e5806309160eea97dc38104e94be6976813d23a3474443452f78a4204f497ac42325e210ea979c7e710e54bc6434900b22e54bbe09e8098a5db148421d52eb90d210e2974c7cf10e5409681283bca5cf1c9426952e590aa21b2971c90501114b8687e84c6a5bf13fc438843ca5bb00dc2ff92dba002022a96cc03725af2344482808aa5ab128442e50258b3e4092969c241013a4b4680588128a8f0e642a3854300660f2c1e4843108a14b3e5348244a59b002c95052cb8b160ab2964c43107914b1e80592b4a58b008c03e51a180724682961c5e90c7d4b063f3886692e300e4214917312e20e9a95fc6ad051947ae8f58108a57b0f7c7fc527b83da49ea95dc1b104dd485e2139216a573150c34252b7896212bc94552a98bc207b495452b580a610a404c52b390aa217a958c511028610b4029846d09ca2234957c7e724c54ab62f0885ca557150c0d38198a4930f5492452a99056229c2ff52a789ca11ac1e352a584360272951c21303b94a862f081ed03bd4a7e2f081dea05310bc814529d856e1aca94dc22120214a6609d8104a52f1bc41a4875ea52b0d441395293912a1c22948c0a3251f0804049528d896e12d4945c5630ad61a12944d00924c61f9c440528789060eea942c13d22e5441e22c9106a507069c2a48198a5030f44513527f81be11fa899c1c3226549f6352856ea4f717848194887885620aa442c4a3027e139444288870fda21540828009077549e60059022a4ef121c0b450098a16402293ac7c924e744bc8c15271817611d42295187884e461a937d23b081549b686f8110a4d7044486f85008fd7128409e81050fd605a2890c04b224149a6250813d239e0412922c391248944c68989138a49b0e64926526782d2499686087e2a4c710b40a18098a4c30e7490d525f80a610a409e925d813240368068088a4b7176c2ff52598442027292bc5e9204f0214813525581d60dea929d0b1011149460f988cc9fdf10cc7f7524f8a1212fa926c5e922d5492e392883ea4571a8c9155249881e159c8434081814e0202920c46d2481491e01f8078a48b11648595243885a052404e5241884e15ec1dc523f811642c685883a6a47b1f7c897808aa47717b42f58684a44b084c9129010a4730ef410885790c7948de37c84bea46b11b41dd5233a26e1a142f6840aa463159c8c0522f872e103c20552178bce) (ReplayFast.packedGroup 6 0x1041ea901ea99b014c94354cb90d65312a64c86b2711531e01d9220a98b108c8eb54c380764cf2a5bc03b271221ac89782dd1092022ca5b83a6a4f349e481454c18862102a966c869201621ac4068213259a23aa9bac42326e9451e8a383baa97f10eca5ed2ad10d552ee22c91c8a9730cdc0ce80d111ad52de2fd8b26a78f107c9e354b58096498aa59c49d098552c60fc88cca95f102c86ac39b21a952b635086d0a957108421e87d310d54aee10892baa95307cc96c54a78c7a0ff41a785f1294b13c43b05163808e458aa51c40f21e1528680588eaa93f013491a549d8982107c948535d8846460c897935ca93701041e883aea5e3108c97892eca933084c211843d265a21ac005880d254122360a1842d0a161274446548d81720442807c213201e23aa320c44b08f118ee24e888682ef05dc9ed430f861e48621fec64107fa18ea836d48d20da4a728f5c2db0bce47aa91ac4252469525e2b9840f0add525617e85fb0e11524e34585a305821acaa42c085010652122e7c6a10b9d524634a82889087210c384548f8b964112a46c68f0511522e16294898d520a32a43c79b05a220faa42c13d1aa9520e0f98e56a9031a743685463810a518aa3fc34d0ec551f63b5947b8dba1d1a93ac3450c7d428e21190a3230544d6042830f20a10786405900703c207741f5913480cb00dc025927500c9286e3b2922b143551e62a6925285971a8c1655469a8d20412a3bc04f00a2209aa3ac341070d51ce2509411001223aa8fbc7d120161f6440791f686d30ae41b481b6a8e305cc0c284fc85970b2c36b546f85961a8c146546d88521fbaa35c7610c7151a61f18098a8cf0c4448054658caa1c9c30c5463868a40eaa30c7310c31517e006809aa40707ac901545d87320e6c9ec545b9246247c01954598f0620fa46fc2d10f1e237a587c6c7161d515e3508576829f1d540a784fca30f42ac8c3488d911a1392a2ac4a105b650444179336a8a70c641c4545190f2130aa27c43d10d621a4897900b0426450a968c09d25a2090a9f5d3eb0119513643588d0a8970d6c381877ca893090415c8242a88f07d40465445a016510e43488d0a88301e42e68076a4472344911886aa0b7108c02581b520b550fe045912f10d64c82397c72f0d0950f6475943ba0164e829dfc42d277d50e60f39437842650d647592d1048150ce34290e9073a4c92a18c213048150be2018642a85b0d6489d43e986b60fa299bc5e7266d505e026941711a150ae0f5808ca853016c03d542790d2402c94d542580a6461a8c5c2db0bce462aa11c4210a3e5086381931721fb43f4261541f8b7e0e320a0c04f028202627b3cdb903de3d9aa0ec85b0fce4a6a012c0250ae20f22a0dc05b0791223644687e701315066211804b087a505e9748064a0b710f4974905aa27b2344974913ca82b128409e81068fe3086c81a808c87d31c0c18043e787ce00441f4941105b61fc4a09c80f03c5504616d8108812f04f40b587f90fee1fb4805809d012e0f8c0048104a81f02dc07980cca81b40c4046538b8a0e4e2aa05c421083e3e5aa04c0410765501e0cf94058a7e160a812c03910d621a4436884910a21f2c81283a6a807108421f4f5f88523d7a430c52701d636b22f2c5db0bca21829cfc5e908264c94893840aa70f238c3a35239a70e4e7a3f7c0532016214491c809a87db17840f882db07da20b43f7880f0212003c9a0540186b20912957d17f00a64abc42d53ff894204129fec50b093a44fa9fdc1ed0bc210fc45485fea7f300e41d2537187aa421a953c49d10c6402c2859263028601249534f5f90a2402c0298f5f013211ac9b853f7809a0ef29fac1f9011541ee0fc907aa7e7130c8f28880a7ab149c07593d490f721ec9f8c84b07454fbe3938614a5cf129c29692e6a6d74dac04653ed88220eba9f5c90511a14fa685687d08883149422053e781460f629f2c1eb21d94f8e02283b4a7c34c5414553df921a02228b5c39922d51f1e025842322e61f1c9d653dd8a7e406a8e5c43323954f6e1678386a7b3036c23e53d785460a4c07e53d580ce1f2c43684429b5b012c2118dad00c525f6025803712f94f4e94e906d05154f4620683b4a79f4b9421e53cd84ba0e229e5c41d2793149c21d53c78a2a10ea9e2c04107694f0e2148f5ea783108c8a253bf829245ca9dec40d07594eee26586a70e654ee627893b7869e1d8a964c269015e0e2409b853c818f11f4964847a817f031c05f8032a76b01d42e683dea767052416d8b36a7471624115863c97334e8c5cc53b19ff618fa9d7c94f08754eb601c8062a75700ec04553a98846026a9d3c4230fbb012c3ee809aa74b012c5e353a383f24e529d0c869087942b6803900b085a42b29cfc551074d4e76323932aa737157c89b52538076494a9ccc0532659037606e8032a72f07ec75b53959d8a07d476b4b99a7023632385c6dd17321c2c44a88e0865b08f40ce832ca727402c9c8c42301394e3e0298429013d4e36286938b883e11029c4c42308794e1e4a7843ca70b253c1d15383836a345a9c0c1f903ee35fa94ec68f2539236e3e188daa6ff00ec85a53798d7e1af431c53778096019202ec05d07914016025932c8e9340143a45357a6ae3b942068eff1e124de472a852120fa4d5c9bb8ee4a6f34de40938ed4a6fb176c210882aa6f3)))) (q (q (ReplayFast.packedGroup 6 0x423a46bc42f00961f443ea900b0f96026404d88d700c54b6e01d92daabbf0f8458155dd82523beaaedc3d3219957661e9805b2199572639f87b09fdf195c21985891fde0174ae481c0abaf10bcaeac221147728ec0454fef8cae3fbaad2c08b0fb21f44407900b2b4946b637091aca6774cec21e55d38fc221548bf55a5ab4a026aae8c5d30af24d62ae7c13b271d50a61e99428ab9b00ec4ba48ab8bc222aaae5c4591f853fbe21985891fde175402e805f0d9e0ab4ae4c2290ea60ff246bc0d1066e088c46b41e185b607848fd55c7a25e4ce288cc6ff2231571601d84d308aa42d2ae1c6b50d6e189a8a3c04d228d570699a8ec6ab7f00ec96b55bd88f219c4225940f024e0a32addceff266a3bb293bc48324ed52ce28594b2ab730b6c0f05383a7063c62adbc41f0a1a07ac49b48bf883e143449b4309867a0c2445f527bab6e1eea800d221200249eaadbc5511dfd165e0d58596ab6b1a942ba5035a06a4fd2ad0c4212b4156ce01d9238ab630bc412145e59d0e14ac7d945e38bc61792ad7c2c5055956b62da865aab57107c7f555a788b2569aad4d1a11a1d569e42691a0ab4b002c94f55a384162d5a99bc2db266d46d600791b4ab43176c314559f88aa4fe2acec8692715566e23e8500ab3311ac28052eb88424baaa5fc38f297d52f6a5e938aab2f22a421c559589421464a5f5593871a2c52ac1c1f72b05564689980fb00fd563eaba843caacb116428c838f271a21acab2935aab1b1e24118558b90da4e32ac4c1a3039d561e4548604ab0b0cfc1c255838e0a178430148ab874e22ac30155818bb6109c415557f8f520e2290eca69243955f61a18762aaf700e491c557984220ff2a19c7150e4250ca379c6f305cd04fe16d813eaaef2344abac86b10924fe443687cb10d2214420e933f090e4eb2ab9d4c510d621248d05571883a4cf286ec5e121b955be0f49022889311248d6556d8a0e33f2ab5c1f70e0a55a62ed8600aacf192c7fe556587d6212443c85f5874617d425f55638eae1bdaab0c359243b08540f48242916714fc90e8580913f22cc44f88c0a3a700e48e9555f90924fe2aaec003200e4ffaaadc48d14ad5566434938caaaf11a40665555914e0014aa9c80b254155462a88e54aa9f1d4429687b2aa9b0bec836554b88d22922aa4c28504fe0332aa3c5211e9d551600193feaa8700041dd55318af654c2889c11f1aad038e0fb9112816f03cc05b80e2aa8321c445c953087db12841f64e9f88b23a7a965c3d3118a4b2c1e44345868a08b2a99c1e92a6554fe29b8b90aa63179ca98501983da4062a9ec4a1098154ee43b93fcaa7312849769537a6fa21a2a9ad18910d154ce1ac82db04860784409548d89665232a98c2150c5154be1a08382980f1054603552d90ca204aa95c865114d54a6a468138a06340c4047552787320f6c48a552587e6101430c552388421102a90c1ef1db1547e250849d19d954760ff951b8e621852a8cc421083a3a32a8bc5070a3e3aaaa8ac6bf0799544e1eb807aaa2307fc6205233882648caa87c4130c261014269550d883a40960269024aa17107c251882a910f12742f38886aa13128424e8e30827f128c09f81069fbf14542958fdeaa0f00ec4b4550588b24dfa90fc4b7243d531e85894c6aa0344bca80550388424bb246ad339225e21ac46a92ecaa0321ac9c554ff8a2a107c48654fd88b2131aa7dc4212985045e193811705d153e633686790ae553de36080df05594c1635f9304a9eb0b14a3a54f383de3b6aa78c4212289538e4328868a2c310ac8b054e18d4a15caa69c741163919d61f294e2865b0ae419645478cea151a993c42d264d22162128884a92b1a44a4a51438846450aa2ac1e928a94abe21492aea9171074976547d88424c5a8d7c435235d41b615b906ca8231284a08414f8a62053a1f3c01307cd45fe214917ea72f07ec046532f83f24e5a2a0c2c5265d0e561ca8540a8c3105ca694177868205daa07c03f281d501e198947ca6b310a49ac53318b3e501a8cac335266105360a691949183167c4604317862e522a9f6c7991c2d4f8e02293eca02710449f14c6981b642da228c6c108a10b5634f82d4812b404ca7080950bd231a42ec827904f60884a304095812a1cc420981ff04f209ec30c864918d208842f3946183ca203c3ec9338a027404c6155413918a1b524a7c94f0879310620994609867029c1ba8274980f12b48b5494f929e0e9a04ad4e129e2104c6198095007609e413d8c41180e021425681ef249a022c63487d90bce504aa78cc3300760e3c13e827b00a653c2a70d4e1189953c63db87d103de022aa77c513087d1ee61e985992456174204ac38f04fa09e413d87b926721f643e8880f200e040c084809507d60792951c1e70a9a186a809c03b2546404c91054ed86c2090aa75c1eb26fd53a619f8232a9cf21ac85f54e5893a1392a71c49d0a0e188c9c590a7a14e139aa70c03b29b631123dcc27d04f600ec3dc933894c7298c31c5157a2ae01e2a6fc5430b5e3fd28a0c4232281537601d94db88464cf2951c1eb25450056211838f04fa09ec0258039087a005443954d990d24bb2a6bc3d1210d4a8e13c827b25454eb602693aca9ab10749fb54d38406024a8c3c1432211433601f90cca057014c21491872055534616b86d4a99f4bb4482808ca03f) (ReplayFast.packedGroup 6 0x38da05dc0232242064c05e81290ca6047ca8e8413039200fc0a0803b01164dfc3e8845510a202ec12e8249027e03e403885d30bae15e492593590c2617a43dc413fa6fe00ec04587d510960e9c34b87d110a2402c22a9305118a187c0ad813f20224d640d088b2827f00ec04587d1200e1614b0e8ecf1c5204fc7d245859d0a22fc744415b882617a430987190e4a1cacaa484a7086a18f4930863f0af2161401493590d0a033426784531436056c4a28e8e918b00ec04587d120161ee4adf929b1e051ee69a78fa92c3a3a3205dc6532a3a104c0e4861523ea185c8f78409080617ac05d85d30bae2ec4a43826c81771c943959305007e01c4aa4923301760334a4482950f7102f62098653039200fc1cc83d300b6174c2eb807d118a161c2c581992496184c20480bca3ef0a4c11a4193aa364484011957926fe57b401d898126fe423c3e887d50f96212c1d3854d26ee0afc0d888510ca605040c9839f07b257445a041938d2e423c3e8900b0ca608dc8b695cb0bd245e4108819323ed55e601195ccaa374484011803b010e04a4055923f026a047ca8d8ecf27561f643e887d5101e402c80387cb2af233a467c95d785b604f4a5b9093020555e62098653007626049bb95790c2617a4075916d1d3155e60d8803b13023b3c32986f901d61efe01d87beaa37194c211893726fe140c22a950f0e4a108c49b92c70a4e149468254b787c60f944474c338392194c0ff8c32a7df1084b015031807640c4867c703219d4f260ff93eea2b315348ac534f8bce575a963d37f007626042119604a243008c88fc03b028225d4780500d90d64f22739d121011130de38184c6804707bc01140958b321742011c095186e008c7394f6f88b23efa739cdf71dfd390e09e93fe8047008c7678df7807639ca011c1c9007e079c01d838f1bee194c08e81352166494c04484550a9a1f448978615201621444358727063a0c8c13682112022390c7b780cd004601f41e98b409c87108c4579345013a14ac09e8e429edf385c2eb85d107a615e49ac8b409ce7539c0444df78282349601d838f026a42cc044912f10d642fc22c8fc098cf0f4c1e34c37812a30dc76a81271ca930de0f381c9186e3b3c2118c670ca6392401f803b014e03dc137807704220124806809a98cf3b3c0a0803b1ce64cf40948f6e986f07240f38141278230dc3298c331c9d30de0938e96812b4d3c61b80951d9e021c0ae80ab03ce00ec2118d250ca6494c044854d0fa21f54897861520161f2c4358c67115e4d14691852b0e4a3b6a692cecf0282584c6924095810e05740558141012a3c04687865303ce494c032854d0362185418e827498c7213c3e7911e812b079c01d94b70ca6025492980890a9a44bc6fb861510d61c9c45793450a56351a04ac1e7012a194c211803b2612318c1d3854d011237dc89792c6a96f0504b098d16a87f1c4c3424c63908e213c80587cf18cd30de6318ecf287e342404a8423007602248978c372bdd50fe0a08ed698c7318c9a7540f909621b49c4534fa7823bfa95dc7310826186a631cc6324a5319e9bb92bb22a5318e0f3854d18c6194c30a8df70e4e00ec044912f10d6049c7278e5b21523942631c14100763c042118089225e319c63195ef1a2d4d1e4348440a58f344462895eea4f704ec9635245885e128c0a4934e9bef194ca8d4c4982864ad20a0c1f3028249ea622c5792af12d0622c8fa28f7f0c046fb41b989064f0a0a0d4b703e650fc0a0960f0b3600ec04787d1201656ec95a92452c3e3bea0a0d4b7268e07cca1f960f2c36072401d808b0f761f643e8854d09fe2144afe85d50ba6175c2bc946f0372050478141b9a6b23bb20a0d4b703e64dfc22a940f0076022c3eb90c10fa2402c3dd8553007e50fc0e4859b268e018411b805b0b1601f44628ecf188e312462280e5085e0ab422c814106523becb0f8167013a0d5c11188290f7e201c40e81b905162d02b0fc13d2c2d57f632b8f031d9e57f4782561b80760f4c776950524be3becb0bc11f1c05583ea1f960ea99b10a421a87eea87f07ccb0e943e844f089cb0b543f83e652dcaee803b0116108c9bf943f0fa224dc72c8851266a533472645d58d7e1aec2ea534783e649ecb0d859b03e652dc01d93470bc2575c78195bb24be047470155d78076575ab0ec03b0116539e89794e6ac3707ccaee803b12ea393a1bbc37704e9586609d92b4ac2f08a4156559982765662ad7c27f2b5d58560b09344ac2749cc9c456118cae57fa835d06b0111583eaee8e4eac1b0b6c9a0800f0205582e3cc922aabff0ddc13654b7a96e343ca5b95feac1303ac4c05607a6fe58162488936a4e749cc435427186ee09c2181c70106ba0c0ab01c527126d58062938d02abff57740f9803b130203ac727550daa1a2342afec7012ad157eead088b910e24c8296dd2db0c0957e62c491cb00ba18e4531847b0cf61d82afbc6ff2ad157d602d83ca95fb2c440c38afcabe7176c2fe55f18d7a0ff225fc49d097d54dea9b9320abdf1f243ef9348abdb116469a55eb88464e24979809cabd30fac25f5295aa0a3f0a040c0f701010c0604787d91072078416d8211252a0c02af3c41d087157760f995cd26fe1164aee426b842209aaaf2c86b05ba55a2876c52521d948fe2a6923eabc71aec35e87b2a4f7573493d55e183e6)) (q (ReplayFast.packedGroup 6 0x2ff4211809922e601240008bbb201a536c5f64965884625944b38bfd154f327c43488ae92cf0a6c14f80ff02a6259a552c03d2381259e041813d084619f43398283050209fc1428b37014600f447a8aa7154a00cc0248099201621a445781310e76259c6424b37827a108c0218b3717a214842508c9f0fee21dc0b484c101ca57ba59bc13d084645cc599d00b10d242fa58fd00b29b1259e17a8ab492cb04cc14d829f01fe054c09e8281026a2fa44b282db01562a9a0b8cc1b163e2f540b88bde92cb2fa416d828112ca2a9c59b896700d505c662b829b053e03fc0a98bcb02e2079c4b0d4e7011905c609e8423050232ec3e8900b200e027404c8211001205c408181d512c22a840358b32997702340f7813518692f2e09e90a318ae0a6c14f80ff02a60a040558aa705b604d45e54c578846315c8a04c9fa016401c3dc4c578002000c9348c4e97ab2c7c5ea8c1a980704ec140828517b6050c08884b318052fce0f7934e97ab2f5408f8c0897ab2f545f98e1d18ae2f4460a80852a3a327c85f92af10d249ec65d4c57884622bc4358869225e402c044800124c6026409d82811812523462b4e1d88460a045dd8bdb17fa2fb404288af201a21a4024900b28292fce14084231c3a2eec5ed8bfd010a22bca8e886917e6402c0299415a4c60264601813b2919387646a8c4e97ab2f545fe8c8d806e21825eac42305024bc49848bdb0276050ca468c02963f306c616905f163e32345ea4dada4c604ec65d4c8d991604cc6274c8b8a4200e44578dad008621ac07288492b3e55225eac42302662f44457886b10d21fb480587b902362f025e6c2db28292c7e82f8b1f179a2f54978813319152f561408285027604f40a18c0f00de323258fc423008a020c1cb8e1d0092417c1408285163e57f45e0812317a222bc434900b24c60264abc8bd4abfb011404183971c3a012409e8099201621a4457813317a12c7e82f8b1f250a57f265dc281050a30540378cbaabfb046c6044b1f853e0a6c1488281201621a44578133023604c40a98c15190a03f409e82db01d62c7aafbc13d02d101fe05183d503924f8c062807eabdf1154aa455ed808e00ca1d6c40f079e0eb289cc41d22715796209924cabaf07bc61a5535883a54d4a4555d1a55a214a8e0c283050a0e648e055cba016562e4349344aa3b0e6402d951caaf304ec037c4b3022101ae035806f1c39547601f8e1caa37401ca08550f8aca48ca9e4c421279153de2ce85fca9c300349be54798fa24ce23aac54d08aa0eca367c7b50f621b3c3aa82aca7371ab434245e39f8a142c7e644578fa21a5c22b85e310553a5674a808ca26315949cd4883806e44c48ae47818f02220c43753c983e24f229ffc1fd20854f2629087052bca10e2963c6f9098d44e601b9138a56751f445495f6a51f44dc206852d09a61ec422d874f0d09492e32a853c875b159c1d651f7882e4a3a8c5c391093a4acca4f51218dfe57ca88fc00f03c942d638284c6a1270fbc1d7500d872e010470e4fe3a31621a254dd4f715353f7e7ef92409fc315349e24fdf90aa562a7d6c1f31b013dbe2368b9e9d3f036c23f4e9983de3b2a74ad12f20193a26454925a9beb55947694d4183e25832417c82f020509be0fe826e9a4b0e741f884030c32538430b4cff8a42141c6ba4b418842107c6f24a1b83de3b52397d523110e21a21bbc1ff06ed09c60ff865504e10dde32a83768e3b1c74397494583e63bd2462c5211fbd22ce2918fbc860307cc18041078206041c00783eb03c51fbe1ae852902d51efe18f80cc8b0b161488f47b9827a424c9ff45858b0a05043dc8d251cad1ee6093858582820c060f78ed6832707bc684415b84da0a548fb413fa8f2185205ec69708ae178a05dc1ef1d9d008e01d8023224202ec05e923f02b64dfc09f8f6f26fe587474f413f82b604fca8e811f0076022c3ec87d1101e402c80381931d2a3b3caeb8e3283274dfc22a8423126e140ca878725084600ec045912f10d658742208eae82b704a409f937f1ede00ec07b803f084656fc49b94db0a06029c7d685250a1a4d3c02d8fe31fb63f8403b83810ea24cca09fc03b0c9225d49a78fd0817b02ec01180bd0076022c3ea884b027e108c96389370a32350209fcd3923423efa05ec0bb004600ec09480bd1a72582474a40bda58e587467f40bb83264484011803b017648fc01d80bd02b60c042c2808f0fa2194c0e4813f10a24d642bc85d1201610a4808821104e6521c94d92950bd21fbc1f7861286030c040ad80bd039200fc329803b010e022c9bf87d108aa21442c28b4126b215e42e985d100e204e405c85e5a8de03322c2c03b2b7e536cb0e8e868603056c05e81c90ca607fc9e486150076022c9bf87d1201621441808b4120224d64108857904da521c2e843018076022c897886b2b7e4d14a6d85e482b74cd49bf95cd269e572a05ec1c90ca64c1405e413f80762d0485a40bd814e072401f80f700ee0124a14803b01164dfc3e88455201655241b691a70422404404d8423168102ee011803b247e44840c981c90826008c05e80bb0252194c08f951d0076022c3e8900b027e17a430986f902b610a402995bf0fde3b3c21a87bf0602498c718415b8076056cb0e8ecf060238a20adc03b1cde0c046fa413f8076022c3e8900b0f7256fc94d8e9924be) (q (ReplayFast.packedGroup 6 0x3c6410485e111fa20aa48fc4350622395480a90db2212362c48f8efea2134d5c11b8083022a04ac2058e091daa17a437982db03d2444248fc2e51e1210d41888e55202a4d5c11b90a3010e07ac04687d12016247c28f8f1d118604ec884491f923e2b4c20585e90411436e21a83111caa0b947849015046e428c2818eff087e21ac89790db2856362a86dd357010604ac8a0840b0bd2081a80ac399072e2a2e1eb891491f704946c542e58622395409683111caa23ec2538237086a4d5c6c581eb21b63b5410288ff08162bbc2ec85f11e32405478e88c3029a0b945458e08a02b3b543b2870115ae31f456a803b202a460477250db862204bc72a48fb846e020c6c581eb11f604bc1024311a1463bfc1888f1912034b3421e4311a2863c2448090db086a17a4188839907ad0c4625393570622102a8cbc1331b15450e4808ee521463bfc97688d510d621a46c587ed20161ee49a64c63a34200e40258c629203240478490db21463bfc97688692016450c1e888ed1de5450e8518eff25da21cc3ff886d0f9621a480585211a2a03ac033816f047a454a480d357072e0c4499285ef15de3c64851890111d623b40258ef3213e3452480c2130fbe2034950800b265a3bfa188c15d046e02147048213027a240418888f2a1b7436c784914326ae244c48a8aeea287428c78c92cd228543d687a8c42a28742fc77f50dba1b6362c77f90a325da21ac897942aa283428c9ab904301263b9401a933ca1b73bfc29084bb02ba08dc8a190db1daa0d648a08af70ea217a421a86470c7218fc0d5833f0455450629e838915f1436e9ab90db22823c728a1ceff21463c6496692eca283080c393939ca1b71d94859c53d1601428e2118efea13f535c8e2949aa0ff00e41d350238842475a70ec4a126c621dc44090070fb6022404680010006042470e8efe9fc307ac7614e1da016108c0ea809a9b5b104c9734549834e15242ca4cc7827a4ad2661c08d0fb21f5c27f902f0c07465c3014cbb8e0a07ec04687d90fae13fc81784c3216a0fac22a8fe10c05115e1c793392166115c9294ca3885a11b48f093c2993f56f423f4c8b8f4a16f43694c8585a21a7c3d386d498d71dd4aa64c6585124c540dd42b5856a0a2a44fc6b70a7e227a62bceb903ea3b2a339c6830ce611a2627c5eb0a95310e1cb840d264930d6ae5902889df08fc1b244e989de13a42054c2188261c949ce4c1b824a02c2447c1f5011d204635086d48fe71fcc408888e982f4c6ca6a4b27964e31f4453800510164d02604d38910d6452c036cc0900da30ea60ad32110d625a44068c0f800a408a606c42322a530265758c0d1812575ca824c09981a30d457581ef189e2bac01d808b00d604643e890070fb2203c60482db296e541a606c12700d52f2e21a90d895d72bac0354bc780761534a634aef8bd24c92575c12517bd2b8e0da941893a3509c99049a3a6424bcc8d8468183d64d3a33ec423009650f2142c5e908264c92141c491087501b6632806d178e012c211806b05060a14a1e8c2c850b47f45ef4283978e01ac13881ef024e30d2138c03712e901b60238c0d081e01ac14e829b00da029c0508c2d04562f7c1098bcb2732310ca6b91c1134618344e8406da4920e5c14e829b15c601b410882350c9224a4607406d982a08846358649125219242f4806b0d0219f414e829b05060a0413f8285006647042ca863d07fa10d43b0838104e2466c61a806d15de2bac1768af6982b2404607d1c12732310a571c6810ce60a7414d8291039e30b4115821312022aec57291c10b2a310c571902b0b4231ac57386470da530369248c5c980b103c2b383cf07612f2e0f58c2c80df2284410406b80de084c035467790d621a4897900b228501ae33b806b00de2f2c0f681eb1809300e21192cd087d2f2e03782370cee01ac057829d053608ac5e0c209158d19de035806f046e2f046068bcb181e1f6453480af042609046018ae5158e1944306867715c22b8c2cf8c5c980701bc60787d914d22f046018c1a979701bc0358c0d1796191c11b80af1823084c5724bcb9796306c607912f10d630444578cc2982344bc84f4c0f981e2f040464bcb826a2f2a607c06b17bd303614e806f046e0a6c1154c03a9da31b25f6d07f08852fa620e930097b7103c2b38612979701ac0378237040a01bc0358bc1046e0a7414d80af0456436a5e0c06b17822f7a1f1c3e326952f060f5806e96d327ac1768a0280d72f2c552806f178204c40378237053a0a6c5e5822b05220e0c1098083186a0d644e28b6900d62b6a5e5c06f274a2f2a5eac35913552f460da94169797084c9964b7d85f60bc45be4bc198422eee109939882e30fac262406f985a306c0b8806e954b020c5524b3783e6259e01b896892cb04f485f80fd90d64d44434406f81fa258403740fd80de07cc632406f92ca259c0418bbb01fa00f48e0806f00a6310a037c083007a4704805842305020a1404c926302762cdc608806f19452cde211900b013204ec931839118120a041428111093612cc41585e1198d03f65dd900b166e259421180fd17a2012c6d6917281fb259c08d896512ce305c5e08c8b181e01142908291053e22bc43588790262303407e95ef21692eee4348b3712ce259408d88af18292cde099896792ca2f6c601811f010a108c5fe8521261a) (ReplayFast.packedGroup 6 0x41028f2c08d23c344bca6551c9a522130287fc43f08aa43fa8ddc2210ced46a6a6b940907de46ea188c86b062221a2511ca2310d146862af950ea337011460251978b1a313a8c8c21b2659461621e92e906f5454e1e78feea2874c848a0d21110d144d602580992c2a0dea893c897002e30122b7c67f0add444634690d6a213298c11551058c72298c89350fb808e3012877c3611db542ae2ed9372a14740dca5690f0a0d310bc9524981806e07cc4c04fe183e6575278ed41d28493c6e305927c80bb01748f84f19884648e4000932c9e2307e477a4f099022033277fc6c717353bce85593c29dcb1164a754ed5a84a46142bd85db084e18a2761c4a10a0a05246514e55824e083a70ece1102923cba704c635069a1d7a6c5c2b318c9345635290690ae932ee997939484a309448774c6197162edc6304233869608ca5dbc76f176d31863b38b8c976f1dd45db4683853e1a0c23d424d849a0b34ac24c5f9b1615446c64c5d84a25622621c7d51096468a0edc1db1dfd0b968049289110200048f241db85ca3c440ed8f092716310c6c58c5f18ba3bca62fc2e51e22428c5994c4383b63c2462182e51e224b8c9c54c4385ca3c440ed8f09271621a4428886b10f2310c7729357000248d47798c5d1b1600dc68a949b08aa472262ec8730ffe21ac43c8c431dca076c78482e51e224d5c8e484552936046c0928d151c12441472a4c5ba9ae0f4402d8547213d310e0ed8f0905ca3c4485190fa83b7310c772838f05ca3c4408f8e090946428c286843b10d62174434900b0fda052492180990012076c0854c439886316c0298ef298b7310c940804b1a29310e1728f11023e382428690a30292572c04c4b338a1a10ec972917e9203141c24e949c91fb15348094377a026184c22a923685cb2ccc1bb89011d860b946218d150146362c3e888fc96670b944808ec3188634540538e550146362c1bb8f1916663c2477f851926ae16147728cbb1daa428c80590070f7204747044c439dfe2ccc78489011d860b94851806123ae316c43480a52016310c72a4c5b9a2a012c48090a318b6317c6c58037011201943e887d520161f2c8a9809929720dea599ceff18ba362c4808ec300463b9462e82e50252395405592811de6047c5998cc71c1131764808ec305ca428c05180a51dfe345472a90bf10d2402c621d285269915160209087075e1aac2a2856e92030ddc78c90a312023bfa50dc4350c8618f43a8866091f707e410995a486ef3bfc1bb912f10d623ea22bc4b3010a0e64a60437788ae362c04683771c12047450d437798863c241bb8c5d1caa000c00090a324d131761bb84571b1600dc68a808d05ca029c7f0445788ae0ddc6218f0900060004851811b24d23822621c37718863b9401d919698870ddc85181291caa04cc6c580371a2a118c9408dad1de63c7477f811f0a56382421d886911af402c663437786ee3c24044919686ef0ddc0448d8a86ef0ddc22bc1251ca90dde0988ed51dfe046c70483771d86417c4308d1486ef3bfc29090a3027a439c3fc87f706231fb480587b885cb3bfc1888d8b08ae34541728f1b006e52ac78c85e72146316c62f822122da235c51d87e12016488450d87cb10d23b0c9bb952303620ddc78e445788ae3b941728f1b18860f4477f8ef32536402c43488fa9887115c7728c43144e3c22621c2e508ae3b940209357210e2f347798eff1e36428c28c942708752f362188af380b60f24a6f807a88af3bfc1888d8b00760b9478d90a318b6317c5e68f0908ae2bca5e6c3111b162f3409a8a1a979b0c446c5803b214625a2579ce0902264c6472a44578942115a46bc7d1201646c446b431182620b9478d8ed50266049408d8f091caa382409e83110fbe1fb45e64aef8fe6219a188d0a324b10b9677f83111b16020c1728ec3086a4d5c6308c5d15e63c642f491f70402192400f91ef26562bbc373840b0d4a436c098873695e70c446c5808305ca3b0c9ab8af31e3a193c4968c431e1204dc99281231daa382437991109887178485181311daa1c140f892df0c012bce1888d8b18862bcc7844c438622465a579d0a30dfe147c21f886b10f20b7426183eb0942180470481f102423b5247ed1491e310c461888f1903e60234897886b1dfe23ee851843c86230b94761843526ae17a432488fb0c2615341888e09010a12cc91792531dc90c461728ec30bd24d5c32488fb0c3207fc76a843501fe0b6c188890928c64ec2188c2e51d8617a49ab864911f6184c188843518c2317457988fd1e122bbc62194f921a923f69ab808d0faa212c80a88fd08152bce1728ec30bd24d5c324861903fe3b5416d80ff0cda0b9c57948fb86220b94761864911f607fc76a8e1d011a1f448848e0920a2444616d8af2a2130b9476186490bd210d49ab84b322d651b47794e1d810a44d448482db1c1123ee18882e51d86192456a431185ca3b0c32485e926ae318462e81e723de4cac37c86a506223c7450d87310e363c2486a90271c3a3822188c72714350b961888e5505ca23ea70ec51b1c39247e298919091fb318462e854d256e46a477242e5810e247c24d83111caa08dc0f5808d0fa244bc43588fd05ca049c10242e5923e0b9478490a326ae318462e90db1e3a4c5c77f50db895e12c420284350ea2191c9ce86170c721c7c95c48fda146))))) (q (q (q (ReplayFast.packedGroup 6 0x13bab23c78f0ebd5916a418d6a8b1f211c4258f5f10da140caf3405f80be163c1e451c98a3247222d3d163091a169ab21c54d2415590628c8932ac7f07bc4b451258bc207c4892563d809621a4264d00b254101a626684c909a201a2b1dc5e90c925442987c6a7261d303e0f58c0f244117e62508519072210ec435912f10f2217404685f926c558e620780472af249c45f4563783d624cab1ac1f31ccd56462f485370a7a436621a864721b153d613b832f202e0b829f0c2d10da52e5e16887a710210b8634a8b96821b0c54a7a40e1821a0b8206ec0e101b906ee34c93e1037550a622580c6a6c31bb4841861891fb00f40e1c1c9285101e622a88fc80b30fac282936080af01e402c80572b2101e603c807b038603eab19c381123d32260368c88ac6304ec3f7562f899a11a2623c4cb08d12bae575962090cf176c217886695d7311c03595dd15d558b62cd8022ac571c142635217a42e214a040c3d5010158a60568928a37321748dc5627814a410aa1ac03922da1f7c3f088490f9650d41d356258b3e076a548ca91211d539628594e4a86b167c9bb4b77843610bca1a48658ece1da45bb46e1809650d226fc4210bb6229c43295c311622064805821b211a40a404e824328920cc4a7084df28ee1b849c356238842176cae1900b04364234814809d0486512436e833129c2137ca3b93868d1b406434688ea97bf2f7c623812500d54da68a593689813400c9d44bdf97be3024623562180da311ab0fd00b275158760958206ac371494764476189ea0d3c06f87610cf61202b0ac897002e0f3c8e583f50be20ebc1d8844b22c9505e9969185282e21a40ce82bf201606dc04c88012c1f0cdc068882497d315ac5f4560d8a3e148c73b553b9cca54ec731560983da07cc6c9496b872e0e7420185730aea1944afe43a9807625ac1d456058dee4352afec39707e218642ba4af583aa2bd2af7c33f04a60e2aaebc33f04aa0e2aa4bc573292e0ebaadec1eb1d7d56be1a1878f0715368e6d186ff1b3d414e0f69052ab4b1ea4330559f807246162119184ab1304f407e4b4d839e2d340ed558183d6414aabfc3f10806186aabcc40f076955762478930a8f7136c19d947aaaa301c4aa8542f87f250baaa8c189016555363d08388aa930b04386553b8a16141c7304b458b3616545a25533831a55faa91c4170c2531ee2868c7aaa3b141c6015517842654caa87c3ef07e613f20f0c1ef03c13e6e7cd80231bd553ae1cb83d89fc310bc2ed8fe0a9cf0fbc1e44571abea0f1c21985709f1f179c8c44f699f1e3da476b4f8f8e061c047c754d98d7a0d0cad74b5196a22a22a65c1f11b492ebe17b930096a3168c4cd4b4d969a2d445d754c7890a2472661c1fb0e0a330a171c33d05c508ce241891c8347068c11954c182924bd2a5cd43b277d52de46894afa5ca4f0a974c48b27852f365e692e89ce700dc73954ab8c6a08b21f1c03b07c55276a6d800125cd220644087ff02d144a6250912926c551e628d86ff26c5510e1108628911b10b4446543f80a64c7291ec03b247a498aa15c429278649ec23584051add507601c90b1211d489e0298429244d505636890370d3a184a879d0f323054be621192f8a763050c83453a58846211c425900b10a221b495a93c309b210ea9d1c43528da510a376c6ed0eb90f8e22c83e326794e766d6845521714e561c78886a6a319449a852e18a424b84976537d88464dce09e843d25e64ad29abc68f253a4a4e94988c8a6a34d4491d871f0aca18529a8c6170c3215942af943ea69f3afc96f8d10a4ff088476a43dd872e0f72756cecb05b637fa73ed34f1cf913b6276927e8cff19fc33c84b88c0721e416e86029bf33b5c16d8df890f70e7caa8934f1d59131e22c887b098d462e2f0842523152eb633686790ae919be33f866f08d12d3e9998272969b2eb45a6859d169d2eb62d185a117594d3e72b85511c950f0e22880330786038423f526f893a10b4025917497d30e5c95b926e8fe708845ba47eb8fe622023e6c7eb027a000c0b487cd24a92a9e2118aa6837300ec04490b9225e06e45f4534da56a4bccaf346078e32181c39594aea65f17a421a922ea64b103ca4d531b808e4a2c1d852eb800248e28f8d37d25d53a26856947898d712748f8953a98c33a24a014c4fa5fe404a5dbc587189d06e60dc87d08e23168c635470d833a08e40db42c7858e5222331c70d0cc61c425dac6b70572067c5da4b8b98c22e2c5db8b8ea6030c046bf52e980b60f4402091d500f6413ca6f95f498b7010462d52e7a4c64bcc9e352e380820f4402d807ca5bf06d40ed4c618e7e3182692c3971a49301e0428c06a5971484a8b52178722485a846c42f2119322e1688c8a856b1a6c15a5271895e49c205bc057016d32d60368cb4a2bf10a48af52c988664e8a1dfc435077d49862099260a573063c964517583da45d2953c51d26d5407e09e851d08b21284883934b2aba21da58fc4110106016c02080a3203e316a446d2a7111a1f4499141d9883a2c7c86b410981120234250800310ba076408452a580964a8611093a8837321440dc52898076497a93ec4d91da549ee0298751086a489e31f8639042215e49134b3388462cca91bc42d201620ac0069262a423016c96551f1872256028c4c42f027a46243e880890002000c9345041886a) (ReplayFast.packedGroup 6 0x402c3e7886d1a964ad4af3816127590d5ea898ec901c2417c100801f23ee3aac1cc85f308060fc41ce8397074e0e942a6869723de185c329826704d204c42c883db1db628344c78a3506ae067c29f859f26253aae1cc824708060fc47478d050072012c71383a70a9a47bc30b8eb50ca64c747574e27848e0e64747840107f24e942c78eaa81c304c4070490b9f264bdc71340e19db603840f88f2081c30e64a898ec901c2028c485839707b226b2485c09101c123d647a89ab05e6277a47ac2ef05da269a17bc10d134e27bc17b89dc821b04344d482ff1411043617982f5137d0386a898ec9048e0fc400f809303fa3b6c47a80e12aee242c488810d28ea241c09182f50e7224d247ac8f5048e544c764940f07e2007c04981fd1db65aa4488815f2d465a9c47856a987e2007c049825f12595a8e47a8031003e009c017816305f6516c7358934aaef038448582f105da24d448387392912048c4fc5513848e544c72d4f4d8d7e0a9415486bd1e99549e1f8801f0632024aa89c247046e04c41c48edb06b2244404881e91355503e1238e5aa44751b44344247ad42091c1cc940f244602847828ef92a1a346a911d5131d92488c1cc8dd517763722a07d2231b225a847829527048e0fc405095771a3600e4a0783a70a9a3c8c0ed809123d155de12380a11e0a544c764957729323542abbd1e32d4255dc7825527aa263b24a9391b1201621a49908f04aa4f10bca898ec92446091cb5490d7201621a421e8d3d01423752a89d223048e02946c85223ad42478c0dc8f04a3c70e6477c4f9b83d656fa545c0372445091e1cb8eeb024a36448f18a8b2d463b241cb8399048e3e6c9c4886910a23be4a128f22848f478cb518ec90b0a549c1fc84030c920e741cb801f004e0e64a899065048d5abe20183f103fe594a8f1d6a31d92007c01396a50392478ab56c5bf1229091e31e82471a492a2e1cc83972d5a166c54556ad824a3754b5180231d915a8e09296a2ad5711b452b56a3ad463642b54c399024a3722b51d6a32d4b0e5c1cc83d912295a8e80a89152d4624c42e4892cad474054b5096a307360e649ec891d0b365a940fa906d2d4f030c48356a5890a4dfab51c01f004e510449656a1872e3baab4fc399072e0f5aa93c3972a4d5a7651289ef05da2822b4dca2d28ba2522b4cc48b09122562b4bca4314965a561cd8399092a12244a593d914815576aae945aad27121c4ac5691890a124c4a65681801e002c803900b2d012fa62078be88e870a5c3a14c6780b6319ab47c5152d1b500c434968ba016579611093908a8b0fd42a244ad810a12b4af2430d805e0c340884c378a3e30dab44c42500a6050c04c9265a4ca439ab43c0cb09a55a1686b92f326415a0e0ca886aad0304f4a34567b893a59eab3fc4a127e559f60d590610c7159ee28493f2acf31e6c9f0567784263cd27becdbd1a5e234c7be56759db607d4764541d83d65072849d655081e0ec206dc05b2bea506c02080db2852424ab39c0cd0f7e51bab38c229208140d6216849d22e92dde0fc8b770436000481a51cb879e472aaf4c2dd10f2147c37f91bdabd246f2b37ccd10282345aa3ac9f928e95526372869d0f061cd2a4ac2cd04ca25ba9f8c5a32a91199e2fd86910b46524c46788c9113222542ab8667292943460c490d089bf137cab44b5b8dd61cea39ec73d092212545ad520f9cc61464730485f85260a541488299052e483a3c2c9d70eea2752118c7850461055e9f8885e81b303641a784f102ae047c29c531581a20cbc412470d8d2a0a2498a870c85c30ac4170566d82ea02bab35c321058d54ae0bf90d099171a7c6454583857214fc0cf86990512206c410889d1132201c46085830aae06dcb2785db084e08fc8aa952b0c01258e4b1808ca6370c6498d56698096108ca1b5491a02e5242632c69918c9599e16886d4aa5f062480e531b84d21e4c0be5117858a0c4c1c250038b7e0f5a47dc9f92a5d06ae31c81ab0c7d1996207931a8abb103c1d745498a9216541ce80328a4717a4322863888cb148c61b445d88ba119488b41df83f2084c47d85e1000a00040ef900311d515662ac86650ab959962a881daab03414cac08d8cacc7147cacb91cca9df178463e4c438076310c9fa48ab8aa222aa97ec03b27e9470697e94a2921b107ca7745478a1a2432203c40d2936116c23094d700b60f4402083fb080e12ac1e291c10a8e1a12b30c1f912d1597e81b94ad27a1243648693f4acbb1914995565ba016176c415800d20510f1636086bf07895966aee8ed6acaf19249955655a56e4cbaa0fc397283d594e3968618aca30f6c51b53bd8d4e11a2927c7130e3e4352396c71b0e5a435291fc3eb0bf9310624e86ff249d20d601d87311882184c0f3923e8feb0f3c22d93bc8667068431286ca82970ccc16f814b0fea20d2b27c19d047a06da316c74122c218b41f5857909c611acafa419590f221740ca84c2a3a3108ca6d91d700024742985cecf02663b440928e49154e4c2a94fc0830822316a8adc64d0392029c8ad80569813176c21181f3044228ec002800118124a7ab26c1f924b6229c458900b0fb640a400093f4a86b45b43f288b90bce088421794350c51592e27382110e7e18fab24c05b07a601f25e6c041179945e6b0a917889e7113c27984b8a88b511495a44ef8572)) (q (ReplayFast.packedGroup 6 0x2864645861b2636249a713c0e107360e643bb8a61207a52b44aa8a47090e29546f5c4eb08f12f662cd82d5073a0e6453f8595052a2f646f54c6f98de2a2216ac2d50b36100c1f894151c4d3a0e2cf899a9c4f0b546f5ca890d8e03826bdc6bd0dca4352126c24d152a50ba6acc9bd0b3a26d216ac1770b3635640e882d51af6332c03989250b3a24c26f3c40307f2525416695d70c8535eea478d5985aa166c1cb83991ab2167c1eb8a329ab3166c1cb839907ae263a6a6c2f91d950b562cd82d517a21a5c16a859b17a20e741cb801f005e0e642b986ad0d5635346a583db1aa301c40664d4d81c21b1c4ce4d4b8b4228e26a3c1d51409321e1cb839900e60f6a62bcc571b010b562cd817703a2321c16a860b0af203846a3901500e628e451e87750ee62834518818f2929351e2cd840307f242643214d2f947228f43b38a3e990f166c0bb865e97af0e5c1cc8c870af6325a3c2c7851389256e4ad899e8d2f1a5c47c4bd1873a0e5c34f857282ef0e640bb839d17ae16440ed8bd1072e0e641eb8a3497a32f5c5e84ccb9466167451c4cc983aa275265cca8914fe31be2d0899a98db08847cc4bd988060fc484286d30d3e184a5ebc1770c920e5c1cc83d7146d2f461cb839917a215ec76e4bd1872e3ba23edc7db15052f1e4de89b70b42261a4adc98d0eea26723edca810eea28620bdca0d14721dd451e41778ca605dc0bd8bdf2d5d05ee1cb8c3e82ef194c070840308020e5c1fc817705320a9435d86bd26f2325c5478a890e821db43b78c8f14ce287483b817b070d0bce12e892c82ef0e5c0bb82f304023602179cbdf0ca6100c1f8839b0c2e186484586eb0fb626ec50182ef05e6287418b89ea8fb70fc41cb83991b4a417c3ed417782ee242e1cb8eca8fb7356451b4177872e08dc5ef865308060fc42cd80e107360e6476f8c3d18723b743ed86190c26079c2b2908b109e342c0bb8935014e0974725835d144905de1cb80e1010e1c0c770812902ed213e01b908f225e457a3edc40307e20e5c1ce802d07f21be48968ee10fb6147c201839707323b74329840107f200bc04687d10fae44bc805902f10d6404495a936328fa084409d8dff1dd249b431f47db872e3a623acd60d1efe14ac73c417781c2100400f839b004e0fe41cc884f03921f6c3e7853b1106097403b93d927b605dc3ac850091072a3454487751439213e055892c8fb7170ca0947cf94ce2a343b98a8887bb2a3c3b78a8886af27943b889f0861b2a3c3b58a8c848f170c51b40e1872e091c48580e107323df47c442479216220c18691e3048e34ba186c35707ba242c18680e1048e1f3c3298ec9016607ac47f47cf86ae00ec186840307e2185c2a690b106ae1f3c201830d07e2186401d808b18da31bc39696748f9f0d5cb1683dd921603841ee8ce31bd6478ca868dd487bb00ec1ee8ec90f9e1f6c4ad884f0cc1256e12391e32cea256c96b8e9a909f242c5ef803b23c60c345e3957f1a361cb45e88cb88fb72f7c123890b07ba3b24441830d08060fc47578d4d1996352c7f647cf87ba220c186824708060fc43e78eaf1992332c7f6965312b51f3e48583dd1d9200ec8f1830d08060fc46a386170c3215341d3884f0fb61f3c9d5910d2cea2f645eb872c9a8f242c1ee8ec91106478c8958d509a5f3f5c6a891d31d650f7669783dd146d34be1ee80230732242c44191e3073a34bc3248591146a15ec7ec950d1aa534be7eb950d1aa10f761cc890b07b9220e1ab91e31216091c1cb8d471d06220c6974d4786ae05046a34d69828649726a3c0e11b223b240fc830d121603841238d469a97256c396861b0a9a50726a3c0b311fd242e1cc890b1df134ce21481de98531fb44068d4097ab0b6c083495bacea3b24186824717aa3b6a485c30d048e0e5c1cc83572d4200ec4858e9b12b63b24011859b24be0f5c71c89ad023a53ca4add6a106ae0c3400f802f03d626b447f937f00e2115449f80cd092648ac4de490b86ae5a84186841d12163b240f589ad11fe581c038893e92171074b50824706ae00ec99e806b072e100401683f90732008c2c2859b07ae242c51c895b18523a940298e27263a0e9c75a854d0c9249824adc41d00764f2c293886b10d2256c4248851090a0e9c2ce83b897ab0e245ea4ca7947232962448a2c926f252424a8a389217007c013903d208a01f23eec39b073224c424a848911e24f6448e435781c23642186c0e11b225a841ab81e708020fc41ce839b07320c346528ca71f56108c3ee8fb30e3a24dc28195c48fbb0e641868fab281e079cb5093ab225e4dd2186d40f03ce5a849d587d1201600ec1ab925f256a04ec18692d71c710c36200830c8d2f1684498458f806e1f721abc1e71e0a03841ab83990b1e108c74a8dc88b1f038478281e706ae10041fc802f083a163cadf843d10d2014c973900b10a2379c66392b5278635a409d846b24d5163e782841d01c2079c1ab83971d2a36f21abc0e1048e0e5c1cc8d7b1d1e56fc74140e181c23c120b0c9df05ea27d2070c247072e544c76480e120be05847418d2f0266046c4854161aa263b24070905f04023aac1cc842302c234cc01c8357108e213c425900b0f9e21b489a41618846544c76480e120be0804755816106ae00e4099811b1a8e33cc188948a82c3014c973840107f2211c427884b0b1e) (q (ReplayFast.packedGroup 6 0xb544d085b10b7a0d543bb8a8314f6160c91589ee86ab073415480c10c8a08f40bb835517b229ba1aac2a9018207344d085bd0b6203841aa823d05720b542f9839b0732311c4e58a6114be382435b819f0d2214fc36d86f10aaa27f44498279113a20943e29331019e11c423e8a50988f0aa40608645047a05dc5ecc185045e240a4d0c0e10b8a26847478775030a24c24d0c935030a29ba2e2c7770ef22a4a154c0e1018208f40e6835102ee0aa42e287851a9a220a4c9ce8f15261de453745c5a07a22f4a56830f803e00bc06642a981c2030411f81cd003e00bc2d78989117a52b481e80cc839b0b540bb80e1072e07346498c911e621cb41ad8f64839b03040bb80e1072e0734187827f0d520aa42e290d50dca1bac4c9823f1e4a0bbc502876f1415264e2d789bd0c1e2a222d7c76f0b5e27022e2cc7306b63202154c27f06a206c41cb83f906421cb435f82a505521af46398523047e08b488e430f861e0e5c61d8992861f05dc0708397061e1714765498d8cee110a2e2c1cd02ee038420183f1073a0e5c01683f904620d6c639912d072e3cb41cd851b277a007c1cd802f073203349ec818114d65a5c1eec48514a10c3e638835b18fd03062e280c1039b1a7435d840307e20e741cb801f073600b41fc802f107e48ac70b8291225a555a060c1cd0b8a03045ec82d50be6038420183f1073a0e5c1cd839907ba26345ca8637069a185c2e89329061e59ac4d0877914ce13ac52b8485142e29224d0ca79150228144f6853f05620bb434c8c5c931b03845ec81cd07ba26344d0899d0b9a28e24d0c76f1342173451f498d88060fc430b85af15110f760e685c501c2182c1ee85c517b217cc1cb839b0d7a1b94644908a839b07345ec898d143a17345064a178d4e311a2e2c1cd17b2038450b85c493132a5c3b58a928b8b07345ec80e112b6266c2e4898e818305dc5ec80c113120e5c4cd8645058d16be3ba876f1532183c54740c1839a2f6407080c10b5e271464a85c50f0932560708c9513b21af45ef872c992b1dbc4e985cb13a916be06081cd17b205dc0708403072e0fe42d78ef91d6a1aec2e5872d0c7e31c410a8c949d6b0e741cb83991d6a28745148bdf0c8a276c3968a190c4a325a77cc5f3072e1af4644872c9d6b0e5c77c876f15122f7c307872d1d6a26f277cc397151e2f7c307872d13823ad611d8c728b5f2f640bb83970b5e0b1a5b4c0e11d1e1dd43b593b9152d03060e68bd901c2030450bc5c5110617340bd45c588060fc42e585c50c2524f61cb89c5058f0884b3b40c181c205dc5ec81cd01820e741cb8399058e437c8288115121608c450e89c5145219144ed96770c4a2862163c2c701c205dc5ec81cd01820fc41cb801f127a285c04981731d960e5c47a823113e9285e16381770c1e285c5b4911a942f0e5c792821313a524f61638397127a183c50b8f25042602444814a17805e1004088911b072e0d6c70882db140524f61cb893d1d9623d44fa82f913b924f61cb89a5135223d41098f24818310041cb802f040a315c49e8a17135626f43bc876f1366270486f80c113520444756423186b60d7472e41cd97b205dc070840308020fc41cd8231059a073475a8385054a0a6c1a1833d0dee422c30985cd0b9634ba75acbd90462073418c8a168b5f100c1f883f90c8a18f42d78612942f100c1f886190b8255fa0e6c231059a2f640bb81cd063a0e124c9cc3f0e5924f620183f10b96171430b41cd85360a943968177059a0a841a18389067e24f40e68125040907360e689ba927b0e741cb83990c8a183c4ed893d136e27044d286252ced24f616681cd87e20e5c00f81cd23da315a118c177072e24f41188bdf1d7230fc3968a17070908c649e8bd902ee038414c829105260b44396899d0712266c1f88397003e19143078231130e268462b876d0126063c4ca493d97b205dc070899f1336191475a899d0ece1dcc4d0899506861d8c27589931df20b3c246893c9df3061c4b74eb597b205dc4cd864508060fc41cb85b10b7a0b444cc861b06320e14ac288df142e26244d086251e693ace2428a0e9d1f1dd43bb8a6a9c4f25643ba89469a9b18d432f4c5d8aaa226c3e1828897b30b540ed4a17867e084c4c442d582ee0e741cc859b05aa2f646a68e270c1e3a3c50b8c5d0b4628d4832898e9d1f0e741cb8399150226f42c890650c6626744ea82391d7131765ec8e270c1e2f7c16a859b02ee0e741cc8a170b46317435e872d1d1e3aae31885909d1f0fc41cb801f133226dc0e88c5700e6024a62ecbdf01c23aac3b78e8f1d66266462e942f0cbd31761668c5c9d670e741cc86bf0b2a1cb4757c29520913aae1ce8399150a41944d04e8f873a0e6450c90651319285e3058bdf01c20e741cc8a750d7e16442ca86310e5a0a541508a7d070a1dbc50b4e278732166c1ce82d517b235347138e8f0b2218c4070839707ae34ba747c39707322a042d18a75200628d2713cd4d17b20b542cd817701c2389c54087db150626643b38773059a2a14530896f031e249a713c39d073216441ce839920ca18c44ce899f0ece26826a6c59b073a0e646a68595052a12f26a6c59b117a1aec5ec8bdf05aa0e5c4f48e270c1e1a7439689b72cf2353450c4e278b360b540708a831c4e2a143b590471431389e16a8a8317b2166c20183f11c4e) (ReplayFast.packedGroup 6 0x3b9a456c0a31a164bdc76f4807937a269c4c389b5057a1dbc34785a3138226ec1448b9510422694403964e8b8b17dc07080c1072e171453783f1003e1d644df82a90126061429e45758d5a15d23acc0e102ee220c06089350d33024484042318b8a29bc441831f0d3208c40c289348d330d841ae86991d6d08c61cb8e6d04621a6613089348bef17dc34c875905ae12f451e85c915191d661cb839b0eb220c635084688eb3007c01796728e670e741cb87588d3317dc4df80c10e661a623acc69f0ae91cce1cb89a128dd1a662fb89bf018203841cb89ef05f23b9c4ec8eca8bef030407083970e721a7439986eb064a1d644e588e90bee26844da45f786460c941cb83990d3227944d393ed1dce0aa42fb8943024204ac6ff8e4b1dba3b8476f815f2a691a6619282eb072e0ac434c894113b226a477082890bc2206c3008831115a4654817936293b30e5c1cc82a9024204ac76e8dff1dc2392c250911911ae21da4e5c39d072e15d2474c69d01821ccc3728739064a270436180e1072e1dec4748ee710f23eb40908dff26c63b823acc69d01821ccc39c83250dca03841cb877113823b9c7d6812b0eb1237e77386ff1dc116be5ef871d2a91081e2438a5683132a245478767151905de10381770312030407083970e723da454642078252081a179c76d151105de18c82070b5e0dd40c480c1072e05dc4dd42078312030410388df05e626ec4e4c397134304c415448df8312030446f89bb072e3b9c0f88eca91bf081c0c482f285533eb4773424d803e00bc7844207a8a60e240c480c1026256044dd4189849a03840c482a911be18cc134838905d6081c09b831d062a268414a8293055e0b344e4822d0c6a14f449e49c98a7a166c07083970eb2270e4d98995139627943868a6e934309a43a180e108020e6c1fc839912de0e2c49e83412b3614e246fc1890182237ca2989c9015e23fa46fc3971dce097c13489a08553062406083971dce0aa431988df04be268246fc189055218cc16895d7049a16c406083971dce56bca179609058e08244d242a983120b44aeb824d0b6217241cb82692b5e50bc154463387e2007ca93809304be0e220c4c24d0182062416885b10c66097c4e181832a4e237cac2942f0cb9270e31980c104be0822319c24d0312172406083970b5e18cc4e189ac8c6716bc1ba89c91359062606083971dce038410385af0c6606224e4c39702ed062610385af01820e5c4e189bd11fe06240c7893f092a26ca2d7c3f1003e16ba103c25f01820c64103463386ea0e5c18c831d030e58244de89bf0ee626ca126c0c10c66093418c83971dce549c4d0cfad11fd1a5e2788982849b0e5c4d0824d07e218cc00f825f012603044e188fe8cb30e741cc8eaa849b03044d083971dce18cc32c86970c6a561416889c9049a3d9479881f7041623fa126c0c11342196434b86352b0a0b444e4824d073a0e647578595072e082c4e18bc693930e24070812d05861ce449e4697873a0e6475785951342030432c824d0c66100c1fc864311be272434b8926939303044d0824d003e18cc013840307f219641ce83991d5e16543218343070a0b3c03b83971e6234ac96f88f8849b0e741cc9065049a099432c49a1925a18ce0608397073218cc4d093cd13922764050965093b318cc4d0825d0182082a4e4c25d0cc1268606089a104d219824d0c633018226841cb83991376270c051965093873d9c0f994ca934305f4319c0c106320c7431980c1039a2504330835492830e5c7734633872e09a40e686079dce0d564dd8a770bf62a3216acb5114ed07361cb838c82ef582477340c185aa076c0bb80c10c8a08bc0e68633018219141aa817701c20e5c16389d713aa1d9c3b989d913960d0cabe84eb13922504303838a92830b3c2468940927b24f44d08a730ece29ba4d0c76d0ee62a6249eca93152e1da45354607872e08bc16389d713aa240c3b9818f13950aa616389c6839b03043228bdf05520734070840107e20e5c01683f9187e3b7c774872d0c0e3b2c770947d113748744384633818219145ef8355055205dc1cb86bb05a218cc307872d2b0a3b2c16381e9134918ce1aa82d1018219140bb8401072e00bc31983852b0a0d0419e8111058e3ab44e1463381820d54645840307e20c6430d428b8b922452060c35508060fc406086130aca599c060828a8c23255c2498a488517100c1f8861906aa05dc18c80e105861f3a060c35502ee0fc41cb801f0516030414c82910e5a26ec1c48c570b5f060c04940c186aa0aa40608177072e26ec11c89d3187630fc396958485170d54a43817706aa0c6c75780c10362184416a85f3073a0fe41cc85d10b5e1664961833f2b0a445c15789eb14ee1a642ac889b0f860a2a2d7c0c1036218449828355063605dc20183f1073a007c01683f9005e0d0c3729117070a0a44167912d23b603322c1c39d073218cc5d84355839a28740e682d502ee0d52238cecf05b6387a1aac1db0c8a08bc49e42a9872e05dc75c42478552091a0e6c39702ee073475c42a98b7e16f40bd41cd81c207341b083971c95073615480c1047e07340708355061a16bc4c485c908e115562aa8a990ee229ba2aac7770ed629ca238ca3d0ed628fa1aac2a9039a0d44070840307e20d543098247848e220a1aac73f05520304070835b039a)))) (q (q (ReplayFast.packedGroup 6 0xc14ac2417b81b2287439a8a0c81b3038406c873f0ed60c9c1868735147903661a880e101b22a6411d888315260c2c53d817b0b36167432c87da82f7036454c80e104760d4454982bd061629ec0bd8883072e0e640c0863506c61e14451880907ae1734b27895a8303036454c80e10476264c1a88a93057a0c2c53d817b0f0e296c441839707324a5c504848d090a0f641eb895d149a01842d985cd01921f6c4ad818113dd0d8e441861f0c6a18c43c287db03421b2a185c0e106a208ec185817a869f16a432c430b847603841a88883072e0e64801423b81b208ec51e85c32d3d08ee06c8a8d01b208ec2e48a3c8477036454c823b150628f446e8a7b2c4a267a11dc5b10cb1081e2e494ac8303167c0cf82ed18c90366070877701b2060410385550b8a38243368a1f0475081e0c080d90562081c18587350b0628fc3c38e090cda1b6c37894d1143e263c5158a33129228b44fb8a350572067c34980d30d72111413c832b27b90c2e10380e1073a0e641868a4914ee1e1c31b8693146e295c53f88dd0d721114741853f245627ac13b82e1103620843e288990df6155a103c0e10d3e53441a6830d1492255c3c3820683030364070818106160ac41a78363061a1cd451f436388060fe41cc87870d2e4ee434c86db099a0d8c831834d0c7913361fc969f0e6a16dca5343638c3e28dc4c78a2b146628b44fb86310d26111413c889f14690d3e46e8a3f0d3219b450f8a36861703843bb834e84770c2c11d418181b203843bb8181069f15542e2948f069e08ee11d834d14bd0d3e07085c506171724518423b932a1964b128a6083030364185948f01b20c2c0c0834d05fa1cd41a7859b0b6208ec4e6899705721c3491589e684771a442fd898f138e28d411d82b9033a14fc989434f8616060406c834d0e6a22f451982fd147e263c4e389e10cb20ae4386859f14690d362de8bd086170364070830d13a625ec3c38a570d7203541854349a62a415a185ca3711ba266c91582b9033a53d44f5418181b21cd40c089ad069a2452158c39707361334418418181b21cd40c2891482eb0e741cc8a3513b6263a06cc0e10eea0d444418993064e03644bf834f02ea2814378898306923824275875f0f0a296431880d50fb60684193877521be0c2c4f682b129e905d607083510eea05d471380e10d6206040708351110624c412b822e8303264c0c0835106c6220a358c99303020c9c1a888830c6a0d8e3c28931069a07544de434d84c2094604880ae82eb09e41a880e10eea264c193834f01b225fc1978883057603440ba882704a218c431a87db03421e12128c19b01c2220c1ce83990b321f6c0d0819f0f0a256c1a68250869f0384441839d07321adc35c87db14b218c42cc84eb05421d8a0bac0e10eea03644bf815f05760bc4197832706a2220c4208363046e41cc1a882130f090366070832713260d44441834f16d213c45a486350fb61e140d0834f09e203843ba8697140a0bc413c8b690c6a2d9c1cc876116922e8c52c81750d62036407087752d26292a358c0c50196256459589ed01a6524234cc34f294917de2438a2c8b5f16bc50e45c5951a1ddc53343578d3221f2193c9890eea1dbc54c431f8bc246dc86e424783162442118c6bd0dca2f7c86a41778d4e0e5c1cd84688183171412380c1026a51ba060c2470bee17140bb80c101c20e5c18f87750ede0c9c1188a99137e0aa409b812321be3ab4504432781c2133c1918356863f091c2fb85c50182038418f8327099e0d5e35490710d310c7e1cb8137063e0aa44de432781c203041cb8ee715261c0476542478b8a0304070839706ae1ccc773824711d22a4a123c357048e153439985c501c217dc4c984cd0d6205dc1ce839b0eea1dbc4f78a9920aa2824176890b0eb20c9a46fca670ef22a22399c0e10bee0d5c2e284cf0d321af4268839d07362f7c38e87330ef227b434c83971d960d741768e4b140a04647fd4733948629ac249848512a2517452846998d3229cc3b78a6a8d331de43b88a968b5f2a3c3b88a6686af16bc2e284cf0bee0304070839718761a7435d839d072e0e6c38e90d52a921bac1ab8ecb05da27f43b88a0a8b5f16bc51e8735151916be2fb85c50b5e03041cb8ee7048e17ec39a89ad0d3224522d7c39713d60bec46f42478bee171406080e1048e0e741cb84cf0b5e56d452f877914f116be1ce839b0d761ccc52f87710b5e29f2123c5f701c2091c53d877514ee29e4403ca330e6b0e5c1cc85c907ad091e070839701820e340bb82468bef05dc4038a25072e2f7c2e2839d073617dc61f871c8bef05dc2e28807144a134450784cf142a17dc1cb8177100e28942e284cf142a250c76580c10d3a1cd437589f511ea0e5c10681231d59250e0bb80c101c21aa4a37873514421b943b68a2891d31c0446fc1351d9522b62498946900f03041cb8ee701c21c042e28135121517de2478a208b8b17140bb85f7144a030439c832513560fc41cb801f0552024c0958121115917162fb85c48f0f0e6c1cc8dea8bef0384060839711bd17162fb85c5100e030439c832501c20e5c47482a9137a1de43b789b3138226ec3c386a7135e124c49f8181212a23fa474c0c102621ce2456c3971dce3b847258dff03da22b475c48078b8a030439c832506460bac2fb80e1072e3454403839713b2) (ReplayFast.packedGroup 6 0x28720b0c1612d3916c634f801f004e01ec03b85c30aed16664dd82ff13d515d61ce83970ae916561ce839b04fe4e6a1b5c9ab05f6269a0b0c36b02c1160e65d8d8c8ae31aec35e87ac8aaf093452b45418a822a222aaca7912a61234529454194fe167453b437786ee24b20d2c1a50b7616521b1d69706c6124c2488a6a86c725441b18958870b15044a68385129515062a083850916290a2a0ca510922290229fc7a50f2613c6266838b89e20e2c528849514b113c64a8895909122532266c40107360fe41cc847908fa037c27e410d821a269a25ec39b0732037c24044458d2a1a244f6438b891a122c5354385890e120c4a8437786ee405219cc62506710dce018801f004e00bc1b943778b9a24521b9c7dd28b5036606c80b71449033e05b80cf153106ee15981ba86d70bec17889dc86cb0cac1788364864f0d0c1934363891e5a521a7c1e9266d0cd634d8288862b193cb19430d83fe519212bc25720e50c2e134955085af016c2b842b58f520ad2167c03b074d093e3b4947a8347093c0d142cd881e4c0a161c69d2cf1017e219805e85830d0cac640b78df202da157c0832b010ab601b915e84ef105c1bb4247abc61b3a116c42924f506be21995f8830f0fcc86d417b84022c7a069c935016f05ec0708187016e1f3c06982690459034e0d7817b01a603840c380b70f9e24f4a4a896f058a0e2417582af052a0d0ca5582770c62091c4ce89bd13aa29ac11c8ebd0a56391a13bc0e1030e02dc49e87cf02f60d0c069896f052a52ac1c482eb058a0abc0d79495073a0e6494b85990582091e3b9899513861684530422d8062007c013802f12621dcca2d41af82f603840c380b70f9e034c12f9452816f091c0bd80d304ee0b3caeb822d07324ed40138031072e0f5c2d981af07b201c429d839b27b22f7c06789390d7a0d0c27880b7055909de0bd824704ee08b2160ca05199226f213bc397003e009c1cc83d907ae4ae4a204247845a0e5c1cc83d9048e255c11680711259091e12380cf151e1e1caad424d891a255a123c187151108b651b818702f6034c070822d292a34ba116c18702f6034c1168247131e0d3c51c8a350582352c48a8269263625bc1c4824d135a0b1417589c70e1a2782126c96f052a0d0ca554247830e34bc070422d819e28fc0c3817b01a60e741cc822d052a2d14123801f004e05ec069822d059e01f40588914848f05ec16282af04be09a412a837321be23e447f8903120e0434386418782f6034c06782d1030e1cd451f822d92de09a448a418782f60b4406980cf030e0e1c1a18a8e830f05ec16880d3019e0304070840307e20fe451b969f0b6e170c36a86130cda2a3c1a195af2c8e18f4af785852a4e363437f81351b0d05ee0bd80e101b2034c5108773142a061c29d4189829237ca0c3c0d901c228843b98a15019e28a42758a11030e12344a3418781b2033c51480e114421dcc50a84eb1422031475940d381b2034c0c38189142a287411682d7141a172425e422d943a251c1168491141d08b61038a0c8313061c06c80d30562033c51487871422091c5078487128d061e0c380d3019e10041cd83f907320624151829b06860d0419e832706d629cc505898509fa1a8c24089f114ba0bd493e41898312034c1688127070906261ba80d305a251bc0bf824c81a703640c480e101a61dcc50a81851221062607080d30ee6061c018801f004e00bc0c1945a81e31f0407840d381b228840c18930819f0364070873f019e24f40c4830b0ece288416180d3031e24c2069c0e10ece0d8c06983070711034e070876706c60e2418c80e10ece28141b1874313da0bd419a869504ee1b7435a839b07320c544ea833f0b06575c5408295055e0b34167830d045a26744ac881b0c3e067c4fd874b104a1354069848114b10c5607087671a8e26f2186c2af05110b0e06780d901c20c2c3b38a210e7e06245ef893d030e0c3450283150a820b0c193825f04d21ab44de86332afe2eba1b1c26912610c36162833d060a0e1a185c0cf15260c2c1868a4d01860d36249895c861b033c06c8a2501c21cfc0c4830d04d224d2186c73f01c2033c5ef80d9144a0c2c3578327127a0b14186838a864f100c20082a5067a5812186c18f12690c2e06780e10e7e0624185830d0b9a34ba186c0e1019e1cfc186430b819e038439f830b061b5a7c697430b933e033c54989ef0d1e0adc06c8a2501c21cfc0c483970732166c1858a7b1a5e16cc54183d90a7e018481f88011006227444883331182155c4eb861f0be6095432e430b819e038439f81890b7e34ba15ac2a1052a09a411dc18f0715033e070817b019e08ec1588a4924560c2c4f7869b208e32142cd82b514790c2e07080cf04760ac4524869302f6411c642859b146e0ad646e85b701c22a3435a86dd13d629dc4cd8a7f04ee0acc29f82b528ba295c22287c51036224c14487010aad0ad622a830e84772a343b48a66819f05ec36c8a3d069a201c0bd86d901c21da4067818194620ac451540cf81c21da40bd82d10d6a0e6c1cc8a31208e166c2d885cb146a263c0cf922b13c209dc1598181145a11f4a2e84ed019e25244b682b50676405a0c0c2b3033e03843b48a310d221b7422281810f8620242438289036e252417582372a65060629f86b5114619a4199827704f2271c4f089f704aa)) (q (ReplayFast.packedGroup 6 0x53f412a419b806217346434151873a0e5c2b640ff82ee030c19c80cb03021e843cc84f703021e643d0879d0eca05dc35480cb099e00c40c2832301860ce4037839707360e642e58b5b0e761b6c1eb83d90a6e166c03980ff015e054423e82970519054620083f90a020c8ca44811b13f103fe26a8061046200c40c28401073208dc051826d027254a407f815109da066c47188330e8e282c16182de8337232c40285f7057206f40cd8575046a187c15d94930c6917de4ce96911321172e13f840307e2493c30b8299257d16ee11f823913891686136921906e505de26780c30672007c0178177019913de50788ad144113be018839707320f5c1ec80730ba1136e35d869d21a906060c0803086e723d44fa837313b913461ce83972b6905f6134817c891f149428d8efa87bb00c41928ff284ab4d646e0406f81860e5c1cc825500de0a7c14890b70672516433984cb07150d9e1cc94ea867300c419ac39707320cca12ac0c300620e5c1cc8255066701c41ec42558d7a1b9412a830e864f5a7c06142fd88020fe43a784f685f30e741cd924f0e2e0832179c69505c2236c384424f85e6289412789de85e70bcc4f782f9137d0bce17e836a85df26c449f8487135d0b0614d832685772a5c51089bd140a08c41778745140e13ba132c265151d0ace1ee87b301c10a1e1598c6484bf097c4bb84d712e5097e26d84e114a1095e26684f6847700c411d80d884ab0e741cd85a0849f0a1c17f836a83471a2415e92930d6506060c28e6a82eb095c01840c3946e2f7c0c081750186068c3c5825f01b1068e0ba81a31461030e5068a31147e030c0d1ca39126e28c41cc848f145631a465240c38ee203843cb8a3d03460bec4f080c31292032c2488a2a83471dc40708797147a068c473906711c2225436e8fff1456093c1b38165018a2522127c2b90576263c4a485cb28ad068ea03824f09aa135c4b684bd145906060ba80310302068c12a83430f1254bc5ef83351af509560c08175146228fc51b879f01c21db4a438a3883470604018825304ba271c4d6830903aa27da0c0ca3d016e06043c98a36830328f405b81751462133465387a5146d05d651b8181131e05d41998a3905821d943d4879d0f22283451e8a3f0dba0bcc2e082550672068c4e342c18302263c1998a3917be038405b8a3d09a228343b78a3f1af61a9c16043338f46523a12ac0b70eca1a241ce83970736238444a825514561aac234904b097617cc38341a386621b7405b876500620e6c1cc940703461d12179c3310dba0af405b87650d8600c41cd83991466332c17988c7113a27ec19994070e8a271c0d1c4d50c3e11e40d18a2d09c225b2268c79d073a0e644ed803104ce063c1c4853d1bce1cc432e4181830228e426882c10b630e5c1cd86ab2c5d13460c08a39146613442d8818d147916c605b87a9141a1c4406589e089a3060451c82c19456095624284932d350606281839b07321e8c0c080b7147a4fb441f8949052e11f42fb4031925a0b0401884d1122900c612a803089a324b41cb839907ae007c01383d928825174268456d8c1616fc2b641a5873a0e640d245a184fe1aa4342437385f226a203dc4cd02ee0e12018c92d0062038403d879706e5134649894c712310b0e50582ef138108c6198832b141500c6018823112220b0c49143dd91be2872118c07b0d3a08c4491437786c65a5ca2e848f07b90cd6353869d06c50bce345859d0d6508c6018891100f61dc4118893885871de4498428b85320a941c1426585e6299a12fc69d1af5095603d818d872e0e6c50b406f8d4e35ea018c07b00620e5c1cd89190d4e134423440318062007c013802f00de0634a2d807b0dca1af41ce839b17be1a1434e87dc831b01ec03788a5123a24b41608485126101be49c892d00f60e741cb806f0d4a182cb56856c80df09941458923058224c403783970732249448a85a3031a240c12a83330d2e249a12ac18d12060b04498806f124a01ec451880927e2124c47f88f104be0c6ca99418d84ca0b044988255067e063424988f085831cd448a428b81c201ec3b68931125a0a2c161426580f600c400f8027005e1e843cd955c80df23e4037892d00f609943cf89150b9a197a037c8f900f60e741cc82c117be276c83a8931066a01bc6bd4335a11250ba160c8f908060e741fc8399211218f483285bb122908ce54781a18c4a29fa037c07b0d521a94335907504ca0e741cc89db17be0b0454a8b950c3e0baca93831b0e5a56044db89a7134a26d46ac82b703420cd403786ca81a729e42d08a7480f724d40698377003e009cb52807700f60184496945d0d3617ec3d187a50b62172416585770d0e1ac4119899514be279450a819f0b3e1aba358c377003e009cb52807700f624b42fd85c928ae2462357c2fb1b1517ee2fd89308d3724b41bb801f004e5a9403d89270d330e5c1cc86978b660f5a349c397073219441eb45fb8bf60ddcb528031005e007c013945b00ee5174244891c8bf70ddc00f80272d4a034c03d892d072e0e643d490030bf6244449a8377003e009cb528077124a1c44b53457b9e8e3ce42bd8f4a8cd326742ce89968cb30e5c1cd86af08d118d653c8a530aaa12140648a448c67100c1f892bf0c2517ee1bb88f8831b063480e45c58632100c1f88619039916f654689eb05f6) (q (ReplayFast.packedGroup 6 0x1b341f8840301c20254309857108020e6c1cc87b109a6116465f90d50e9e11e452b4161812a030c19c848712ad037e0ea809500de0c9c05b80d9037a1b342b88031072e0e6c1fc839902c211e423e829f01be43543a790af08d2030c1b382510282028c1188d8684a300c4070809500de0d541cd8399064e02dc06c81bd02c211f43668571053e435423c874f0f6214c4128416584920d120b0c16504ca05840cf81bd064e02541348a7e84cb025405b8a1c82c3059403780b701b20c9c0de86cd012a09940b04165812a266a0b0c09512ae01bc19380b701b206f420183f902ca08dc0b08a570916030c53385b70f1a18e41174165837a0c9c2cd809500de02dc06c876506d2295c0b2848714ce0ac452442698b6e030a132c39d07360cc41958a8f20aa280a0e9c41d2bce4b941de41bd812a01bc05b80d9037a1eb20b0c095047a274a04ac327012a17240614095872e0e6406183d70062030c0cd80e100de02dc06c876507360e6432b809502c2074c19c847904d202bc04882ef04ca15541438a4d141e292c3338990850f5a442438a5884d30614018426592962564242894c83a7025407f4161812a03fc26a809500de02dc06c86570c96166c28187910a5a058422c8efb088621a48058ebf07323c3486b8eee82c3038403780b701b21d945268a0f148a292c5278691057a1acc41e9406812b00c4061845500de02dc06c86510cae0e5c1cc83d902c219640e990b9012a02bc098811b05ce099204ac0b70062044c050812705ce0252131d2e725de381a11dce971f924abc7d34161806201bc05b80d90cae04a409980ae81c30c9c07085bf01850386193816101c206f603780b701b2030c3da8a8906721e1c2ab4161864e01bc05b80d901c21eb2067c0b700de0582065d38b272a21a205bc0cb037a02dc06180cf067214fa0bec403073a0c4cafe40cb87e2100c037817d04d21aac30980cf019606f405b823b0f560d0c22a803121720a1c1aa82a304c6094caff8ed721be0bda151c03103060a8c0988d8c854700c41cc90d1054642dc1c542878062097418c8ff284d301bc0be80cf037a02dc11d87ab0d7a0e6c1cc80c515d643543a78479071508ee0de80b702fa01bc2018401072e0e6c35d86a10f1e0b042348135023e2bac87590d4837b01bc0de8a93151a05f416887a5102106f603780cf14de0e6c1cc823b14b64f640de423b819e01bc2448a6e837b12544ae40cf82fa01bc1cd8399172e030c19c823b0cb206f4549895d091a296c3c384790a5a033a0dec17d172e030c0378397073200c41eb83d900c201cc0de8a8902fa030c1cd83990476196405b852d08f201bc1cb803107ae0f640308073037a0ce42ab423b80de030c1cb839900620f5c1ec806100e606f44f5806f02fa2e5c0618397073200c41eb83d900c201cc0de823b050e09a412e8598850f2a2405b8765072e0e641eb859b20d909a6037817d172e030c1cb839900620f5c11d80b70eca11142cd818f05fe09a415b93d284d300c412889bc84770e5c1cc803107ae0f640308073151a06f62cd8031031e09a43d482b50b6616fc3a18389016e033c5418a7b29b20bac4cf819f050e27ba0bec17d037a01bc0ea82c3060a02da0eac339018505f60de806f00621e3c05b823b04a609744eb89bf02fa0c1c0ea8a0882fb05f4184423b8f1e02dc52682d1068600c411d952f05f10b0e1618a9286130d0c168878f070d0c163ca836285f325742488a6e85bf00c420183f104d2097430c4207803e00bc066820721c906f60de806f019e1e9c06183390f52184454442c3869a293215dc367018506f60618031066a06f41b142a3852e43da0dec06f003e00bc06686bb0806100413f86a321aa1bdc18281bc840f007c0179058837b007c01785e482fb060c01840ff87360e641bb969706c629ac24193d914b103862e180c2812b082c1b98d7e80f744742dd899a80df00c41cb801f005e0e64061806f01fe025403d80e106ae16bc2e4820707b622f46a8407b81fe01bc061803106ce01c40be872500f505f607f806f012a05f415982a301860d9c0de946f04cb00c4132837301220832151c2810dd6136a132c03107323b3476b8ecf037252646bf80a31d6d06f604a80ff02fa578c1ce839b15d61c5a0c0c49d083e52f20bec0c3072e0e640be83d881a7034c2d1859f15010546352815082fb030c07f803100e21e5c0de409580620c740c080950f3e05f20c0c0310306030c0398263016102560188183063a025411b83890f3603fc03780c3016200c403884f0812b0c74018818301fe01bc0618403073a0fe41cc8aeb03020e24145879b249e02c41518383052a134475d82d5244e02540ed418181fe01bc0c080e1290e09920c0c03115d6030c1cb839927ce060212bccef1a862a9c680418187f201bc07f840104ae1e6c0188309030603fc0618401005e02ac0388181022212f41c54181806201c43cd831d030604e438a872103024352151c03100e20acc200839b07f20e64151834109fa12041c5425580a640d211ac4a122e906f603784f083031b041c540ff830205dc07f827f006202440de829905f106f601880c302ee582c07f8091099e0c840c281810f3a59ac0c686f9257e0b5401880af2d3e17442bc8503004606f49a28dcb0463116452441bd873221ac434887910a2) (ReplayFast.packedGroup 6 0xbac353810d0b4201c403780c10f4209341bb89bc821b093c4dd407b80de03041ce839707321e2431b807b04da3ae204ac287039a0b540ed407181860e5c1cc83d9021a079c0378031072e0e6404881771b5e10749e7810d006202441cc806f072e079c06181771b5e10740388055012905de061803100e201bc1cb8399011a1f44897885110d64c840bb8f7b088601bc0608031072e0e64293850d0a3239d47ba8f730306553a0bbc055083a0ee4b4c843a821b0e5c1cc806f00aa079c0868db11ee202343e8816390a24d620a8c5ad14fd043602a82bb073201bc1cb8f71018200c420180a1014639dc7959359255e216c7c087e7045a435c7c340d384fe01bc06082a30f69025604a83b8819b0e5c1cc806f1ef2030401884030142028c73f8f330a4e014c9578c351f2a08b47ce405581a6043406680c308060fc41ce839700aa058c30c85bf0d5a15ca02ac1a100de030402a865103b501560d0810d019a01bc060840307e20e741cd86130d5a05442ca86db02ee18cc16287ad20aa2a3450e8a0305e201520bbc0cd07e2100c086861302a2165436d81a105d60c4c02ac10d00aa01bc060876515122a340d18a1c82a30fc420186130d5a01bc06082990ae205f4319410d819a09fc03780c101a61c9c92782992911033606980cd02ee15e403780c10062100c1cb83f90e4a1c7c39381bd01fe493c6bd9379192e578c08680ce81ff0e5c07f410d8306094c14540cd82a201bc0608031072e0e64066809101a6068408686511f063ddc9f58db6821b033406980c3003e00bc13283f10806184c2d88031012201bc06087b505be0c6410240d380aa08fa066c05502a201bc0608765137a269c4df868f019a034c94e906d119e0bac1b5810d1132096484889b484b30e5c5d682e2819b030c03780c10062100c1f88397003e00bc1cc81630c3216fc1ed807112d61aac06640d3872e166c1c680d28343034c0a88579018606840cd860d178d06862cd80c3006206846378259056701cc0e8425d88060fc435386ab0c25015606183970732015480180550be6054403780c10eca2a244dd857513d60acc63784d120da00c417585bd04ba3fca159c0c3072e171c1c642658672033202ac0550af20992151c6a91af60aca143c0c3190e00c205bc06f01820e5c1cd86a7016e11a207fc67301fd09a60378403072e0fe49bc8c9684cb13bc061405581a601bc06080550cae076a02ac0d302a201bc060839703b63ae402a864b042a3ba202ac6b700de03043b283970732076c76e8c391dbe3ae4325841d1dd210f42be857f10d621c443482dd14d222e4428925b2ad2090ca2491550d221b74198855b112627ec412874700aa11cc1dd415183ce05440b18251849a08fa127c06f072e3ae40fb8eca849b01bc1cb81f11d9601bc4e4423f80de250211dc06f01820e741cb839b18763b2c61f871681a715e4061854101a6066c334416380de030420183f1072e17cc30d86171912191c328924f17ae324a0a8c1e7018601bc060840307e2058c11d816300de030438980c302a2079c1cb839b1a4a08cc61f908a84771a4c30c416383ce08ec0b1839709a22eb42ba823f05d6093c17182f6847f01bc0608765151241b44f5423ba83e030a119c06f072e30ea0eac06f01821c9c1cb8c7f1902493a0dec0c300de1a4c06041a18b3634920b1c59b039905864438db281c310747af93a081bf0b1cad040d9806e35a2067c23313a502de38a90d4812b0934544406f80de00c415d8073018501be0ea80b700de025406c81610f62037c19381bd0d9a0fc420180e10c2615c41cd8399196a43543a78479070a0e7403780b701b20c9c0de86cd073602540b087b120aa037c1f8840301c2184c200839708d25a1c09a80cf1dad05860b080df064e01bc05b80d9037a1b341f8840301c20254309839707360fe41cc85030f1a058c22a84690a5a14cc06185b70c7222ec0d0843b10d621a4424900b26860e920d0c3990475058e0ea809512ae0254524848704c9058606f832700de02dc06c81bd0d9a0fc420180e1012a184c1ce8397073605840d087b120aa08fc0b1899f131626441788469026a3b5a11fc251034202dc50a81d50916251a0b1c25104d202540d0816101be0c9c03780b701b206f436683f10806038430983970736058c11f8a4914ce4dfc23484d90266378a0b1c2b904a20354134839d00de02dc06c8327037a1b341cd809503421ec482a80c30b6e037c2b8876515d6435436d828704f20a8c178816306ca1a444214163865e038403780b701b21d9452f816314e90a8e197806f016e03643b28a8314de058e0b18bb4850f0cbc06a83f10806038403780950c2602dc06c876513fa27fc0b184d9198a2ed2128c39b073209a423c825084d302dc037809501b206843d8813b064e06f4366857108020e6c1fc839909f208c63a7847d053e43520d0c161064e01bc05b80d9037a1b3404a839707360e640d084790a5a552a0d0c25100de02dc06c81bd0f1a10041fc813b08d6140428180df064e0fc420180e1012a184c1cc80c30b6e18e411884e11f6a3fac7e481a1263e579a118c095151d05860b0823104cb01bc05b80d90a06037c1f8840301c20254309839b0732116412884790a5a3ebc7e094af2bcd094604a8a568463058422a80df064e01bc05b80d9037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10741f641bd883a04320d6c6f505cd069e24e8507098506961f383ec8347116428c934a82cb059467a419b8d7e57c20c6c11b1be505d610082cc82cb066c0ba81651c9a01840ed818d1ad64b640559483009a4c7472c8c1f00d64b640f3840f23de595c3248929227a59540d881a4831b066c0ed817502ca393420e839100c2068c0c688d1288a52dc435801f1cae104404192ad093613747298435081617bc95e91c507be4f8a0c6c4110106307c03582010c9247bcb2a8e530266063472841a591a24e644348211034209b41a187892651068e026931d1cb1066e0cd859b02ea059411b8e4d183230746b5884f03ce068c72c82cd2c89068e0cd8d6b1c9a30742cd8c1902ca08dc01b804d083a505c990419b82ca066c72641a1809a402c42893a9188a53520cdc04d083a234460b88690af2402c428933f08d6274472c81330c9a4cb495a821102760ff45998e53086a36aa0bac1751c99063624e938b0a0e5a0a0b2c1651c8d05f6253931082cb393454581651ad505de0f68e5682cb04cc72381652932395a0bac8d12aea392a0b2ce471c9a05940bb817482f314f4586417782ee00dc6b54177883a35ac0f5964082eb35cc5458e6282cb05940ba84171c9a1074030817703b6391c46881b510e221a443687bd10a21f2c99f85a700cd05de2f48083083a19142b38e510a32475c435886910f2214413b949f09364cbc72941759c9a391c4688e5910d2402c86b416582ca00e472541659c963934ab8841d2b1e39e20b1c7050c0242f4acb415fa61e18520a8c713241904fe025842310d221b480587cb013602649bb837b043e08740689150821b10f443582dd224903fe00f80b92bd9034e13d827d0f6d033e3928413027e079cae29253080a590a066d1c7210d030e0a4842d24b903062f5922f0cdd02de355910e812b1154a04407b80a610a4934800324bd01c697993b080df11dc90840559d5e53a2018c01f034e06b4019402f872212748b3402da402331a013c2fb05e5007e00f802d0562009c03780c1003e00b43d180c30672255c2438a48804f01bc060801f005a1e8c201878d07f2030c1cb839907ae16dc31c83f1004e170c30983670a0600bc7bc8f9d1f0a109c066843b1b7221ac434912f10a2550c044402f80de030400f802d0f46100c3c683f901860e5c1cc803107ae16dc31c86cd0b86009c35d840107360d5401784ed08f211f48578531053e0a9c86a86f702ca033c7bd8e811f0e3e44a5788ae805f007c016806f01821e8c52b402d803e030c03780c1064e1724366802f046600b2017c01f0d7601bc060839b073211e411884cc805b007c35d806f01820e5c1cc86cd21aa0bf476e96ab1dc5009e03783971876007c061806f01821e643c184cd0d7600c41cb8399016e0ccc1c2401f8186100c1f88397073201c4013801f005a184c2d683d6805b007c038806f01820e741cc86470ca2164200fc027003e01c4061806f018200b434987b4805b01c4061806f01821a4c02a80c306722554540801f004e01bc06087ad0f0e123452a4027803e01c402a81d5004e2864016827f050227a417689fe805b0154013802d14c201c403780c10e3e10041cb83f9249e35ec360906f150a295426b8c8e805b01540138a8100e201bc06085f3072e06346448a47249e1b042428a54804f01c403780c10be60e5c35f8c89249d007e038806f0182007c3d08725004e1afc016402780de030400f878900e21c943d0879f0062009c12980cf01fe09a4927402780de030400f878900aa2a1403887270e4a1e84013802d81fe493a013c06f006210041cb83f90d8241bc1458c8f02f2097a00fc071018601bc060803108060fc416f807b0f26184c04a80d3021a007c1598cb8803f01ec1f8840300e201bc06087930c26025406983430d7a0b7c1ce801f005a009c01783990b2215243a6829d21aa09740a88030821b01ec1f8840300e201bc06087930c26025406983430d7a0b7c018839d072e0e64648810d0b221d3486a825d02a3060c2e2952b040d0436038806f018201ec3c9809506860b7c02a8031073a0e6c54189e9021a0bac17a90d113fe060c82a825d040d043602a8a8100de03043b2807100f61e4c04a89e9253a232440e82b715061a2414440d380e217cc02a80c300de03043b2839d0736166c2b285ad20aa2a0454189e913fe1b7c17a935680f7030c19c807100de030403d80950ca20c9a04ac2c508060fc430c83130c6501ee038806f0182100c1f8830f064e194430985b10f5501c606180710d3201bc1cb8071006201541cc8251136e098403d8f291e56107421e816310d101ee02a807100f601bc06087a9006209444db80c301220c2c29f407b80aa01ec03882510186066c4cc8a19047a273c0ba8055143201bc06087af01860ce44aa8031136e09840378397073202440c2966d12f2057c73b8e7527d635c203dc03100e2015412889b704c20f72038c055018601c40d28a7e80e3025402a80c302a201c403783970c0e01bc1cb8ee700e20254982806f01820e741cd807b04fe1aa418b8717051a034c164818d049a24fc4d78493137901ee0388095260a174403d859b00de03043b28031072e0e644f58edd047630ec08690d50db61bac38a83731dc209344de89c113524a7416c88c713f6060c3a3874518d6392a086c0710476) (ReplayFast.packedGroup 6 0x134a45886905ef214491a82f685e7522c434900b2536363a0bcc0670ca6057c101841d01ba0e7ca4583d902f23342101c1db0402107406e865304060bec02285672af20bcc30a42038ca6107406e839f29160f64101817990da1f2c0268039245a05e217dcaa705cf046c6ff4203954e0c820afc06701ba057c82f8dd90ca6014c1018ddd284e4f2a0bcc86b10d2212442883a722b20ef20afc0671b0e03740af852702f2110a0afc2e700d6194c1008ee118a601142b391d902be55e2173c0dd23a6149c9a6813d023633aa101c5e906324b9c4348dd72bce08fc2958dde83b310d4158830882f321a48058cc7023638f2033c0dd05ce019c0ec820302f20bec6c041799b02076c05985210bd219145ed83070e4e05e2183c2050599080e0ed80dd0bd210743228203008a159c5ed957905e71be422a92e084070c1406e41d980ce0b9c6c380dd082e07642938203255e3f6c15d8e3d2b96331a101c527082e49247968131060e3d8a0ecc08301ba01ac0ec8f8d197a07449a783df008a424c29385371685076620b85e90c8a3b845ed8567059a1be480981e7040603746888ebf1da203ac293835903b2381415d85371e0e19042368b07170e3fdc59741d9a18a05bc41c87fc80cf0b9c06e82f300ce076417942ffa5da21ac43c846525c2338c37c865117b507666c781d91af9019e06e806705f63ae40ec8ee880cf076c06e841d25da21ac43c852100ce3ae402285672af21154189406781ba1074976886b10f2148417f80450ace55e422a80672a7a0c8608d8ce480cf1074976886b10f21484a9e886d10ea1f2c434885101d6535403384990af206c436185d10ca204c408d8dfd08ca383a18ec11b1c190bce1798d8685f749240ed42f382623c3475f8ed1217e0d6444d42e7883a037417385e905f6522c434885105e64cf4000923503b6362432294cc85e7076c06e948b10d6212443c85210bd21074322933d08b20bcc1d142fb85ce0bec6c3431980a64b9ca3684351bad0bee06e8319279621a480582fa863303749e588690c8a17a402992e728da10d478342e785ce04c418c416b82de05ac249813b0efe1cfca8743179e1a5a1475f42e781ba0b9c18b83199b1e5a146be4317a91621ac43c82ef0a421164189d53d061f046c6fd42e781ba3afc9e5887114d20b9c786430b86b243ba184c43526f240b414f4307ad123e2c15d8e21198e04f49324305883a522c43588690fda402c08d87b91bfd0bfe06e887114d23ba409882fdaac23b2a17dc41700a64b9c6638fdb057638f217cc05325ce0bdea3684351b110bce2a683a1258e548a177ca2329150b9eab08ed085b307aca2742b9842619da06ec0dd1c990a2e324828a84bb1b1c54382b9174d05960f7808c81bb05dc6b580dd11a221ac8a58e5681bb059406e825d0c9217a420e8b331ca610d411f946d268e396a145c1ff0e364caa12ec28b03b5093e0558b0282cb09740b282d9049d0b7ea62843524450b669248e57221610741688e5085ab1d4429e8f5e85a31464164d14d08750b0e0f992b281bb391c06e824e858304ec10883be81bb07ac9f5401f803e037215ec01f07850aee00f92568573007c2744285803e0a1215bc01f23410ad600f9232817f007c05f42b3803e4e7a158c01f0dcd0a8e00f9026853f007c2054033803e00ca14cd14b28990a369658ea4851750fc72c4289a6420a1e4358281a25e2034607427f88b20e8a13ec6490bd2533212ece4b0372093e0bb8d6a837b21341d1418d8e924852007c213001d05de099826502ca00f40bb91f7037a410c0fe81e70846394472b930b034a06320dece4d026209940b281bd049e0974211810d1c91097601e91f71cad093e01e91f7184a308c73c8e7104d23a8210fc45904bd06f6098821f037a097472f41bd843e06f4127821f9c9a09940b2803d28c209f45dd8e5d02363adc10f8df284fb2eec731427b8846043213bc7512b31099613280a302c909a64e885e103e2014c20e839111a24cb44358869043a0b7495688510bfe180481993592786153c2a986cb0dfa1122132c13302ed003e16d84a30292490c3ef87ed101a003c085414b83d2179c10d834f101e202c40687e5105a204c45a90692052490c2528243289218ac0a3947706b64e1a06ac5e1083a0e4421d886b10d22034956935b201621440f1849f256a4f0c06a814a82ef04c40bb424f839a093a0dece671cc606f475b4261a1be0ff212ed4991d1505de08d8176849b21ac434880d201649e211dd321046321ac434880d201640a4005956e839b23b48058869298905de6f98231049a05dc72f83911cce398c0e68eb682ef09346f9825d094205dc7378e8b0e0a108c11d425f8a32440212ec24f049b37cc1268e5f1cc63adc25082531d9208fca9d8e65268a09668568868849b37cc12c8bbb049a39ba12ccbbb1d0d08fe2f4823e84a71c0c28f90fd2689087e20e88d110d61fb4a088003267905de6f984a1083a014c0bb9175042623b46fc821f1dad09462a895870879093ea4c8ea0849b108c21e886b10d21fb48059472847f191c116423b887a21ac28c9450846354646f9823117763a347378e870bce08540f48233a8aa12841f391b48463546472f8e691cc60e442f3929b09424b0210fc7df0fda2034a08800f801e0772103d1cf233d07564179340839b)) (q (ReplayFast.packedGroup 6 0xb9e0708b331dc5073600d827722163ae41b381cc81c3129c21a852f01c109de00d8177076e02b40e6827705f60d7c1ec8f3312262ccc173435f9a0e3b146178c2b109e079c16642fb9a0e30bc61581f3109d09de0e68177015a006c1b38277076e0f647738b3312260a14771427782ee2a2c13b8d16839b05dc0e68d7c84ef17a432282cd17b61cc410241cd86be006ca4c81772462363200dc1db039a006c17d8ee11d7e49241b38f0a839b076c0e6801b05f62ccc75c92491d8a0f540bb841d1d8210d428c94c50bf221a46fd900b10a2044c25992b5278602bc13b90b286e717a486c4367883a077a0c5d1bf1795015e1048b5680370bec0298177083a0edc0268373185a364c6ce8d9917ce492402083d51b3e2ccc6cd84350a325314435887110d20b74445900b10a2026c95a9359042204ec2bc91af1b463b241bb864300361d6c3ab805706ce062c7af43778bb2414c300401b90a24d642bc93c308d610d41ea924928da190c39f87570ef60d9c2468f5f00364eec596437382ee07346c342c180a6402c428809b05824ad21b5c51f087e21acb3195e9012b153404a436991c61d2a00dc3d5281245942e0801b08a50d9e1f984af22ca4dc217dc2fb1a0e0bec0e68d1085f7234c17d81db00a605dc46888691b1a17a432282f686c707e44b1435f82ee360217dc2fb2932341a17dc41d076e0bec0ae804d261200dcb308ebe85f710741af82fb006e59846178c2b055b0ab48c142fb876e03740bb8d7d00a6187c0bb841d072223449968c1710d621c44348d551b0e2f840ed8bdd0432085c2bc92d51116402c2ee85df277e4ad42c08d890276051445188a1235e1fec47282fb1b210d7e1db811301b90ab689782ac86af23b440b87e486ab0fac1ab4345893a141c87e938a86733b1415d8ec0865707a4177432790d2428218ec52101b90c5e050961d2085096612c938a85f70d7c3a5832a831b014c0c64177826605da177c13d17a90b9e1428f2e82ef05dc1db9445024a037409e80668343178437f94f70ef505de0bb81a1083a0edc09280dd0a424bb4553886b040621e416e82e7065e09fe098930a84cb21e416e832e82ef068419c832702ee014c98e85f300da105c0218083076e09fc8fb8125023609949738aa705f6302c18e8e072caa458a13fcbbb00a64c742f9806d082e020c1db8eb918623b1c8b1965506a9068617781a104fe0ce418b80a302620c9c029931d073e0e347858551162a4c2c786864f0e723c3c3808b16862f068417783451e150bbe1db827f082e049406e905f0342014c973841d062e3c1c21e82bb10d2235c70241a185de10741db83270262049406e92ed10d621e416e852103424c2c2a882aa864f0ce40ed42ef84fe05de1db812520be05dc55382ef061d09fe043841d076e0494026827f064e55ec688432784fe021c1db8125009a0c9ca868d4284ff021c1db8125009a0374193841d25da21ac424827f010e0edc02680dd083a4bb48128d1684ff154413f43278262105c19c839f076e0f6c0418087083a014c09280dd009a046c973931d064e0d8c100836726e639021b3c649265647bc2a686a506ca34fc71d813d12e10d9611f83310e6d0d8e05881d1269e2afa193c053263a4b9c20b839f010610749768aa7204a0c9c6738ced0bd210d411f829f19e6126c129432b8a3e0caa1abc51908b217d21aacb331d810d3637f8b20868b526475f4331886a0cc21a1c4b1053d0ce604383b70b36049402643358c9e3ff2199c03928310cc625885f1053d0cbe155807980f242d2195c6ff0ef90c9e193811b1c490c9e8e98323823633c2189cd5b060b179c96a42ab8e0a48fc89f404d81ba01341828312854b0aac152815320ed0c661048b5e86274f2c434900b198e0c22185c11f1acd0c2608f8d54860b04cc02641078fda203408342d58bd24822137c1db1dd2492468c417986163b241ae8eb682bf14ac28a8f16809b0374026815f02f20b5413742f987d6446216ac05325f2076c6aa92af298a362443484350966402c4288f5f20224d6429e82110af2559a137c04d02be27446c7426985aa14020bcc04d1b0e057e06e815f02f209a41378aa703b60f54182852105f20c1e090930a85f317840f882f8860b148403f8c031bf50bfe8be887684df09a406e826f02f10bce382852125da21ac43c82dd233109be1828521291621ac43c81312616116485a426981ba05e40d0caa7040505e60af80dd03b605e40d0841126e21534134807f1d7d09a6029841d0d1906860bc94991dc23afc0e480a318a231344e88f0d0c9a014c9968269042209bc9854179a79621a48058cc702f1057e0ed80dd02be068417942f98e0a011420893e3076211542a6887f21690bce02992f9064106864e88053291621a4805901125e204ec97392f705e6046c20e8851267e11ac6fd8e0d1c0e193421a81a113e651b2179d48b10e61ffc9ea823d2275080e08d8e0a82bf057c06e4179823638fa0afc8d110d2402c663806782363812026c06702be01340ed817901b9006e00d92c482f3194c82f948b10d205e42f482f882f3417c179404d81ba057c033820302f23374026948b10d20bfc6f485e90c924b9ca3684351bc10bfea13948a82f3019c0af8203083a03740bc82f30bd20c1c66a840f0ace0b348e181ff05fe334a183c5e90ca6) (q (ReplayFast.packedGroup 6 0x93c0928326849f014c2148005049e36c473b81310236387c09e8471040d093e1db83dd07b60ef43248005049e020c20b81310402046c8f796570a9a1be4352836502aa0e9c7498df31d9e41449d943a7800a0fc43ef8879109252cc1d380391a6d0fc6029800524c6331c71843dd877a001482f8d84878704f4103436d881e17a48ef86170c36191c1b643bf8a364d8a1dec357074b001475e435786ae0e921dcc12b016251821d8c14321cd0e96901832686af001409883571d9d0e860028efa86af04940f4800506ae0d64727439d800a3b7a1cdd4f9073319fc25c86710ae502e604280b900650e5e1eb8ace872b442431e4377810a4a3414f436d85621cda1a1cd0f25be3af219cd2df1af90c9e0028d8485f30a848308a6285ef467491441098fda44bc08442dfa60e4e5a16ac405058109de13b94c8859307ac60a42ad83ea3a5213bc1ef23fd09a60f59506839b16941ca81cc83af22e4a9841d38bd2191c31c41a187be02cc58141778826191c16a411188b24e12070c757244d035628384be803717b41a1400581c2006c0bb800501aa3634468886910a2402c438888b10d60b7443c81d31666362421a8053288a4cb466394b726b204ec1088d5508d615e408884b309f21cfc3a885031b2206841848d8683431bfc3bd859d05f217f2070c3b701ba006c0bb800501aa3634468886910a221c4445886b05ba27446c78b331b12014ca22932d296e4d6409d821108d615e4088914f0e7e1d446c38d910a3e068206ac00502ee074c06a82691b1103561db80e101ba00140bb81d71b0e104c15d8d55198e035480583271b2109a61db80e101ba1454221886920163122130c90d25e64efa070c177000a27446c781d71b0e2ccc0708d8883af074c0bb80051666362421a85e9047e3644854886928da19245dd8d7c83a7001400d8177287e363a0e6c6c90d8a406a0dcc6550a622c320cac525161d044621a8501080a190a06ac84502fa04ec2358ef32569001620e8391039a074c00280d50c92075c08881b9094209647718519298a103c4358195225e079c046411183ae073400280d50c9217a40e994c5166621a470380b920162144a369011256a4d641fd8211027615e408e82610221075e0e6800501aa19242f482df03a5035600d943f03a610741c894c510d621a4897900b2022075c06a8e0c83af006ca1f81d3298a21ac897811d2a420232002c1d3083a0e44a62886b10d244bc8059011000a035696a81d7011900160e994c510d644bc43482c904ee12ec002815d011a09a40f984b31c1500160e994c510d644bc28c841d076e0374156915d03e6043400280d484d321449e1846b20164ad409d843504d10b2659981d31e264534a624277803650fc0e9841d1e3e53142fc886b1c1a44bc08e93971db109ae0f3819483a7073420e8b3304d6074c32485e904ee3c1c21a823f28da0a669a38f0e84ef09ac0e985e9039a19249d181cd04d6074c32485e92a222ccc20e8ed303de258a0e9c01b287e0edc78681d3003650fc08f8e0c84d70edc14c8f0b023e382c0e9c12926fa03720e6c01b083a0e440e981cd0be62eec28c843b10d621a4424900b23463ae4207943f20222ccc76383391bf64b540eb896283a7006c1db943f166607345dd8ebf1d8e3b0413b8284839b05dc20e958112c5034e1bf86d681034ccc97d404d8b0a3b9a00dc081003605dc20e81db00a62ccc6c481cd1b1a194c0268d8f0bd208fc17b93471b2101360408177076e0134029841d072204a46c391d70a3221ac43481d32016044c80880d31aa907360bb8081076e013420e83910226355409495951b0d034e31092d48103006c01180812272076c04080d3083a149c21d886b10d244bc80581cd1666331c1b6826b1a2e339420782bb25363462135d2491c16023408e8300839b0204293841d0591034e20e8527087621ac434912f2016331c6ff811d1d320232040c1db003610741c883b701ba2f7c1358053010200dc96c81e7025252a40e691d710d221b4805885101a61f2c9fb86b7269107366298f0b0ace47048ec4081876e03740ed801b039a0ddc0408d111a2e159c08994a319ca11541c5c4a104bd0dde00d81db076e03740e68081083a34442fc811319c90db668992491e250ab60898e0a84d7006c11b8c39187a09ac1568d0a84df044c6ff426b876e037400d81db039a3b848f281e7187e2f7c0e480a7298a21a4891900b06da09ac80841cd876e0732116c64d17be072402085d522b5006e0bb822d1afa06e400d422d84de0ddc0ed81772d0a363c32285e9083a014c17b8b3310d23624220822d1b210dde137817706bf52646c6426f9f36006e137801b02ee35f200dc26f00363b1c137835f11a6341a1afc35f06ee09bc20e81db1d7e492476285db1e6e3adc2fc811d1bf50e1e31d959c870b5604499435f84de0edc1af8d07227207321afc35f06ef09bc75c42e78b021b2c2ee85fe84df0ddc00d826f05123ba2137c37700360a240ed82e71e3e2a2c13742e7883a0edc0fc82e71a320f545138f0d299e17e406e81131c1905c638281711e6d0dde00d81772d0a363a1b3c1131bf50d7e88581da85f700dcb1b42e7883a00dcb30401b8036076a13bc0a9039b04a406e401b803609dc88581cd076e2ccc17380dd1dc642fc434900b198e3b9c6ff84130575) (ReplayFast.packedGroup 6 0x35bc27c96311b79074e21182d3059a53141888d5b0866016c0c8853d0ea2074c222c03f08e511062f4840f08ae04e2148c291059a06442228ee085230b34169842303220a442228ee3298a050c07e429185a60b340c885370a42108c2f9806d298a21ac434887310f2218c3ff84411b6a050c148900888830f44517844885a7064416984791ca10b4e2f9806d03221104725828b859a4cd4219805b0322103ca4d94d707a2158c8b7805f078a02dc14580af23aa0b4c8c6444183220b342f9806d086617a460f84411c9511e6a6e8d6a88e74a0c05c4469aa024ce2224c4330bd2103ca6b83d1245e0f149468138888b4cd402d840f29360f448b7805f209e112c971844523aa099c1ed44458be601b421985e926f2110609c840f06ee535a166c0d91dda064406e82cd20be105c06c8ebb042642fc434900b272204f40a18e0105763bc2213d00b04264e421d8c52107610b360c880dd059a49242cd80d91b063b742119603004607ac75d42f997da5002166c0d91dda0be40c880d901ba0b3475d8e010807149c221813d04264e4c43442cd8322037416682f901b204846c18ebb0573149c22181eb05710b3606c8eed01b20be4201819101ba0b3475d8ecd2a2e380220ecf3b154e384a201cebb03d23b32166c0d90bd20b3420b82a32186064406e82f91d763b3477883590426050c96842cd81b20ef416642f98322036420182f92c763bb406e8e01154e3bba17cc0d91dda036482f84030322037417c8d831bee3b7217cc3bd0c9225842f48da71aba0b6c5538dc12302102c6e18435050a0be481d8a00881742b4aac4403823a417c06c83bd059a3bb21decd8303de3b32166c19101ba03644b08d82852349dca724191824a04a40c88d85052243e477d42918522064476f42298076108cae692a3129d06fe10992d2832304a409383bd059a0a44205840329ba1924053803b084617cc036933500b600fc07b912310be06fc04490b9225e21ac9a284410a0612442418f0f04522a6c0c8440b9dc23a648f24403a9ba573475f81f51da11006211843d07f74cf4434800129410fe6250845923910fc68e88d86877b049c1de81131afe361c0d18d54877b0a446c043bb9d7607d476642cd81b23bb416680d907760a446c18edd007603642f48ebb084625d44a781e703ea153495d8ecc8777036477686490bd20b34a88829101b2360c76e8ecd084600ecb1f42cd852203647768d831dde537476e42918252492416683bb07a2017c1de80f70522073c97143e980be0f6e82783c3a5c6073c14b847a877b103ca6b949b07a2016c8b7856308660f1405b844b00be492407b90cd25c6073c14b847b256e1d5ca3843bb81b23bb406c82cd1b063aec1b7c42305b10c9e1e891d5231a017c16942cd81b20b349038eec859b03649038eef01b2481c20782cd0576049c6c184231d9a3804a6281ef07ce042443542cd81b2481c0898ef104b2380213ec6f9062908fe10982db047d08a6114875306de2d3a127c177184215340f387ba8347128422c851903460f6c260423f83d20fa4adc883681ab1be406a41d99e56365c0ec8e14830f17a421a8187053d076601d81e0831b0844ae784fa82eb084432140d981b205d4099824e82eb036409880d9077a05d40028edf04fa036411f811b000a3b3c06c8417077a0804b2b80830c9247bc3528bdf0bd2157c0ec854d20be06343ef884920fe00146748d3519f2081e16d820684fb049406c423f8266036619383bd01b217a43249511049e07fc166859b000a09f20c6d2b5031200141f88e9281b300146c2823f049e063408983bb081e492406c43bb847e0014127859b077a09f60118ede847f047c0c6c005031a380a103c42900a60f0a0c6c3bb000a06346c28005017610d412783bd0c9217a410391d90ace2f6c023957908ce08fc3f49226840f001413e418d800a3b3c0c68dcd1b9610940a482db00a6081a1ddc00507f210046c285e9094e10d41de864926f200147678bdf076e02ec09483fb2302118c2b1856b2cfa1d5c34292290852014c23583bb10a61fb440682ef1c9d0fee00283fb28da1f42200c3f9000a36149188005017609f61fd827d0fa10fee9d58ede84fb09f41de43f9800a36140c6c0050176001477e818d215a000c8fd43db90ee000ca8d43a783d2003c701418982860622174c05305d10e9670192151df90e8641a8204873b044c70a436582563b3a1abc5091ba90ba6ae99214849f0e841ab8005076e014c1278bdf06ca0ba41d2839d0c920e9c6878e031dfa00dc06143a58226103c06cc2bb00a610a40028d0f1c9e036477e439d9a3a0d0c03242e983b600141ab824f06ca0e941ce83db05d2380c7618efc85d3029c3248435081e10a42f480050722380c084823f28da489c3ef8f0521461f443ab875b20221b1c04682e915e90f6e0028e4f00f6380a1cec24f081e0aec089800507b64abc7274365849e0ef41b28005073a014c214800507bb36147278e03026204f476782db040d0f6e0028efc874f103c8b18563008e17a421a93792cfa1d5c8ce83df0ab90d960028364873b47f46c2436582363612127c24f077a00141b28edf0c92014c2f480050076049c05d808f0fa251b408984351c06030c77e4365873a192402985e9000a4ce492987d10a9a51b421a91f503ce393c91e8efc849f)))) (q (q (ReplayFast.packedGroup 6 0x35401481db04e205ac0f783e8859f4b7c56140298866104c2f9806d015217a4324963b26f20b3c13881e71842595c8f7872b0e323a6412e856325160acc89b845b00520064a4b84530782298ca3542cf8c9210cc20985e9073e09c40f3965723de1cac2a68573059e150c423863d2016084460642b38866104c2f4924d243615ac89b425dac7619242f48285094e00ac14c8029004215ac2b1946304ba1c64ab142a38bd219149bc8413053e0acc8988176853300ac14280210052129c21985e926f2104c961863d0eae163412e872b0ad61aac1f084d309d645ba015c2850056008401484330bd24de420986130e561c648cb825d894e1a1423a916f08a6116c1f040d58152036412e8d0d19a20354135c36f1a0d03562198d1119a2192414c8d0b04d6344ca62849d0a0e103c5e485f300da17a4435886910f2098c0a48ce506ee0354878426b881e19242f482a319ca146421184a1268a21ac8978089011a001c135429999a200eca6d8d1084bb097414c8f070096108c973943b1ca24efc0898e048533097421180d91dde10cc6c382d31d7e416c0ed91770b1208442918c0d0ea2402c14c42d384ba361c01b85e905a63b8420782a31c0a102c2478f0f06e60c3410881e11da1102e939934485a7192412e84231b0e00dc06c8eef0866008c138943b03ce3034108837325863c3c39f93892832253c43881b10b46222c13683510a4a1dfa12ed35d04ba012c9c592e710d235ac166d00b277e044c6aa425d81b2360c054825d0c8e19243228d911afa02b40ed81d125be2b8c01c82d31b0109766c4804b086617a4ab98d81081e449c1668519298a21a480593a904220dcc9618d9121460972203d05b1d810fa682d8eb687c7107c853843a81ab184c22a80d4874f11d4845432787d6138a169c40f0d8e428c56242cda24e10cc2f493790be601b46f0804b298a21a480593a9042218f431f858d0eae4674938928b29450a2e250942084c7108c80588632c964e42127c1490a0e4bd2114cee51df505d622a89011ca5057e1a895c881530b340548175095a057c041905f026e0a147678efd074e3af20b4cdcf0d8e37520afc22902be0b340ba84ad015217a41318285005200647018d85267204f4929824f21721f5c2a68f0508aa430429487ef02d23b3c07287bf2575098e11482cd02ea12b40548e031b0a3a2477e422982ea02a41f18ede843f4cd4193417581523bec0ba815f0152087c80f8e02843f087c82f841702ea057c054812105763b3c75e8efd0286142c87387f910f252ea10fc0a91df605d40548191a1f236120bac0a9059a05d455282d31dbd05d605481751dbe06445ef828a8323064409c417581520b3421985e91dbe021402d840f201a05d4917415f8152064472741058ff21fdc3f6900b26d902a61148191059a087c25680a901060a140aa81370846041482f843d10d2402c1318001129e15340bb81790712057c1f483f1827a050c70343e98a762ce2114c191059a087c25680a901060a1482f84231c8e10f472988690312109a10fc21f0846041416685e90152105c041916b0936417c11483e9087a21cc3ff83f11c0a04f429390e7080704c476843f1884610f44358879220d0fa675f83b1954e37ea10fc105059a17a40548417010645ac24d8191043e3942114c11b0151041616685e90152105c041916b032204142038e4b0bd2105c041916b080e12b411484031bfd08a62f48417010645ac2038285095a417c797840b1c210416054813103220b3405482290be601b416985e9082e020c8b5849b0762108c85f886b10d21fb48058dff027a0fc408243b18152105c15d8191059a08a42f9806d05a6417c1f488730ffe3b847718ecb07623ae21f4c8af278e3e2a169c083007a0fa41694229810600f42f9806d0452392c1f4c43307a20f148494229845237cc1698e7904b239ea169c5e9082e020c8b5905f266a016ca4d83d1089a0fa48b742298bd2105c041916b0be601b42198e4b02eb535c1e883c5251902a60ba93c1015105ae20985e90e6208a2054c2cd02d612b40c882d3050a35ac220963b015e02a4a4288f30426519a220c4231aaa35fca4282db217e21ac43487ed2016040c1f8c00925dd0b4e166816b095a36242058d5482eb0b340b584ad02ea0b4c1f1842312ca37fa1f1d28105990b4e166816b05a617cc03681911b0210cc25684a7054a0a14209949b29ae0f44230845b0ac6244c34280af0e321d5c324965704924b0a169c2cd02d612b49408d5b081636d20bac191059a05ac9408e4a82d70b4c0b58175088214841f18aa7023a35520bac16b05a605d41f884419bee361a1f8c52107c622bc434900b10d621e4a6d84591afe00049d4846504220dcc6c8417582d60b4c0ba8d872b8e21ac9e38f0682eb05ac16988d502e90a4601f80b882eb36240a183f082d717cc036816b05163b84169816b0be601b41458aa7023a37fa0b5c2cd03220a440b584411dc105ae166829105a60644220817508921484a6281d3154e21ac4388873042237fc43c888b0ffe0dcc76582bb1dd60d740b58c3688930644ac8821103a7108ca62931910d20004b0f417583220b3416982910882108c219805b1b4a531443488730622402c3ff8d5b0966074c2248445057617a422b813b09ea05d49c844578966543c86f95288893) (ReplayFast.packedGroup 6 0x640418417249a0124893849b0402595c37c8efb2b4e3b7a024c0a9001e343c00c8131001e012475e80a90686074400c8083082e49340328e031d9e06b40f482db0321019600780190106105c92684b31dfa10b402580491d7a3b3c054834303d250da024c019026200645ef800f00963bec041841708660804b2b82b123de493404380651dfa10b408d839923fa0f72007c00f01b200640418049050a3bc420f80a91a1a047ca5c8e00801f00640418049050a17cc03684170bd210cc92684a9001e19140d49379056e05da007c019026217a405480190092020c60385f300da029414280691a2633946838d0903d2003a034c019010617a40248c070be601b4052828501ae01a40ed92df034e107c21e818703d209820d3c3331dc5035e760841f28760b4a034c0190106105c92685e9009217cc03680a508663d3425484ab008a4a2c03493d0814b020c20b924d08660a142f486490402595c9bc8c21225a16348824049803204c406c80490152343400c842300960294a1e8eba814b3bbc2f9806d082e080403296571de21be41a240498be601b400c841700920aec03280bb003201242f9806d00ca02a40528d111a12341c20b82bb19ca035c11f8d1a814b006402485f300da019405480a51d7e4d3c211804b2872010a052c019009217cc03680650152010c0418417249a126c2f9806d03ce035c05292df2cd1061e1248eca814b061c75b4049815201246888d131a1200640528d0700864e2c434900b10e229a4435880d083e079c10988eb0486002c0ee82f10689029668885070106105c926849b086617a432482012cae1be40d38877215a098c6728143022a33d2024c0190106105c926849b086617cc03685e9035645dc3228589035208449bc8523005608048f796571fde4d4437c87890b8e113c25a8275079a029402481e118f63814a608f0683c30784261961f10ed00ae01580ba835700640418417249a126c21985f300da17a40d5804504a60db41158ed118a63c1c1bb8e05277e052481087de845706ac00c82530152010c00c8083082e493424d965723fa1be40f084c3205e08ac43788ae84a7006405481e70402094c75f934f1e0e107c025943684a7006410081e70236094ca628261a5be21c412eca692861094e76082591bf5078628385211ca506ae0f080a9003206ac02141e1803206ac0ed81e11dc23afc124c03915c5078600c81e703560784092822b8236394c12c8df283c3076c290811b03c200e457183b083c33ae476592df05f106ae0418417249a08048f7811b073506a621985e90c8a16248824065882e17a40418435053e0cc4324820126f201920cbc04b25cd064655e80911679035e32380d6830f094c76440bb8106105c92684330bd245dc32280ba8057020c20b924d096a12dc21985e90c8a16249bc91052116548c38f802b243d010e02184171836024a032c18700c9035e21985e926f2020c20b924d095e0cc41b987510c7206ac2c6822b0d0a0cfc38f87ad0d3e548a05dc589017606a41ca40bb8866162429183cd0dde13ca032c61720f25492015c4330b1a152c0cb839480531484ab640198152036400c8eed1b0a343c01b8065095a00a475e804b005602ec9108ebc8177380c3ec87d1101e402c09781eb1c9e5a04807402b81520064687804b005202b46c28ebd01b23bb403284ad006e3b3c44781f50fa2402c1d280d7050900a600c80d91dda01942568e031b0a02a468780370be65884324963b1d9e00ac05d804b011e1f4480595b900520e92032c0a90032343c0f080d91dda064476f9127068601946c241e183c2006477d8d850152343c01b80d91dda10cc62585f32c4217a40ff81911dbe103c8f7830d2cae0ddc78286f91c06128424793f283c3006477d8d851d9e02a468780370112012c3e887d50fae402c3e5902f06f639cc7278113074a380c0f0912904221c0c1b98f04832300640c88efa805710cc2c48523095a3fec32285e914c6449c8bb859b00322f7c151802b04922424011847082d71c0c1df40d58faa1f2c9bb4019815203642f480d50032360c686816b0b36191412e92311db9097621180370826008c41a83bb12d105ae06c80a9003234340ed8d8301aa05ac82d8eba82d7360cb1d83bd04e10066054801919a205ac8bb91270422360401c842300964e9c04d87df20162124434828327f105ae06a84ad003235540548cd102d635f40e88339015a0b3c47b8647050a36441308d8882d7108ca1d80a9003233442f9806d01aa012c32484ad1aaa48549d48d890053084414c401981aa104c2f9806d015217a400c859b0c8a449c01580291a16008c1d040298be601b406a80190866162429186450bd2298c15180a9006e00a4b14402b8b1210cc29186450bd2298c1518021079a4de42098c2123d2597438c83a7265100a68bb8211224e166c256963b00463b2c0f08dfe80330354054801904d612b40548ce5179217cc036963b0052342c12e81931a264fa40464029815217cc03684ad19ca192499c92530fa21534856802b1a2500660ed80d5095a02a42f4802903a205ac05682b30c8e09c40f3836f080e0a1400c88f725be3ae476491df0d8e1b44497436f83b6107c21e88692016416c169d3bf1bf50ace21984130be601b42f49379059e3ae413881e70c2e158c49482b282d7)) (q (ReplayFast.packedGroup 6 0x439a1d3c1eb12e90e96b329592874352c4771439b8846077a1ccc8b705923eda1cad04f28110e1e0fc950686f703dcb2442f985f23c521bbc41101420ce21bad4db06e700048c8405d879e1624219805d23950906120952d2b410c36438830d10d10dbe7608f1329323bf217cc42318aa137c21e887105f221a21b6c869201640a41abc00129b50cfe10d95a0867702c4052c53701490ce69b89335051a526a186c4df05f329a445c962285eb0014778419f83f2176c10d842f2c9a2ddc814908d21ae41a4a248629033e4cc4027833b23e50bb61178b7485a74d9494384c48577082456a42b3804a0af2150c80f14d207e42f08249042656c488142938fce219a13ac35904e707dc89288b11032434a124c1f90bc24374109955518f908e620794d7051a4c920ffc0051d7507762179284839f108429280bc834f21c443488b910c60aca0bcc38902f22e2208bc41f087621a480594b4817b00ec9ef4059aa12128c7174055801e3ba2015c0591dfa016401581a7017a045c3a082210eca003c0988ecf06b6073ca3f8055171d073e5bd957d16d5069e02c80bd022e069c3408d84834f016476f41178056016475e40bd82ee016608b800f005602f402c8f150436069c050822f15c9069e9908869201646c4689411780563b0402cc0bd025a016405e81170e82107c289821b026210fc43888691116402c92181a72896045470241a7822a37f208bc02b00b23afc75c838f0e5d016605e812d017a003c7748f0d071e4e2c9af886b10f204c476c870300b102f605e8d89005602f40078f151d821a0477140bd801e00ac05e8117083e144c0d381cf043610fc434900b24860c220e7c41f0a2606a6143843e834f045c20f8513087e21a44319245023e37ea08bc5131d8e363c9f28ee8817b00ac0078117017a3c5476086811b11063e2f38386817b00ac08b818f083e144c0d3821b087e21c445c80bc834f107c75f94c31af9063e007815a830f536c7aa415b9b1e537478641179dc60b4c0078ee9281610fc43888b90056003c16380bd8bce4582015c125025200aa032c03727bd00ae032802b022e003c6e68dd30e8202f2015c1171dfa045c0ad802b1d9e09d477d40bd814e02f458e4177801e3c0a0adcedf022f01940078117017a362405394d31b1d045e032800f017a045c0ad84211dc600ec783851f27bd056e7cb94dd1fb9045e05394d31dd211a478640bd814e1d94abe875d210651fc8d3866d02ee208c139402b80ca1d94619802a80cb045c1c780bd001e019466b8dcb1ba6373424e842f0096179c11091b880cb045cb168064822f3b7c05ec0650b36003c08b838f02b610840118cd11b12361c5f08bdd00724d7c99d80bd129d056e0118d8e822f003c169940b087e21a4805818680cb1d9401580651d9e045c6878efd1b0a3bec01c87032cf5045e7bf8db104723e04381849d05e24fca032c765022e003c015806503b6110c4358869225e056c6c78d89272a361a0add3ab032650d4a904065822e502c21f886b10f23b2c77190cf1dc100ae032815b06ea003c841802a830f3ba48b68d0a82b70dd40ff8065001e056a08bc5130a3e3c1a032c131001e0194abe90470356063c287818681af07441a18ac280cb003c03280d7022e103c0078177171624ec05687630dda1d7415082930c2619ec37791f9039e48bc21b83d125c6071cafa4117801e0aec28781a881af103c0ff83750c2a4d8430c856b171617b436988bd0526069a032c00f00ca045c0bb957d0355019608b82f5001e08bc124957d031e061c0ee806501ae0bb41108b7910ca2dea124c00f05ea2e2c3b1875d05420a4c33c94f90b262d3208bd047001e0bd408b81e7057609240d4c5350351092611780d705da08845bc87770491045e45e861529f21a7c36993e10526045a17ac00f03fe0dd430a94f90eba40dc5c542f1806e00ec694415ba0ba056c84242ed9f8614247e5402b8a1e14d401542d38a3e144c7c542cf95862bec11e8ae485771d8c3ae82930cda1b4a05dc6f301750ade96f8d18847f1d9411f422d87aa08b205bc6c1016d03fe04280fe856710ac31642b18ae24a3a151c5f320a50a760078a1a85331084a9c428d87562f32142c87b1cf90a0e211896284eb07bc818426b81ba3a12130c2611d6e07ac6d3426183d207bc6ca422b8a1a3cba013c0271425019611581eb00c909265b6876916dd006600c823f049222cc7494253831239ec09e8e22830f2e9c0c38ba8803300642f18e9a8493145c2848e90847f14ac96585131d3908e67bf85091f0108ae28f851303d6375a0f0c46b111907760ee85090a3e3d120eecf4f0a263d0a0decac315aa08e457241adaa761454aa341ab96322c743b38b1a83532eac5d4876b1711069e1ba811683232b5c56482f51595061e3b38baa82ef2c6c58c877515f503665788af905e22c42034c06917062dfc17a8b8c81af147c2898dd72b9a3e2a05dd0df24ea40ea013c9e3004e29b2054c6c12a29029663d8b0c80d32df45c082ed170901966e583571b9901263a885310f6500ae5d58ba70ede2e2200cc8c50519003e00780d91dda00ac0998018805700640418417249a0124893849b001e02a4015820123de595c032854d0df234d46948459037900ae05d8645086617a42c48a630106105c92684b300560a749644065801e) (q (ReplayFast.packedGroup 6 0x146ca4181a3aa016c1e88041266a0ce41f78395078d02ce2348ebe8123016475e403180620fdc247408b80b23b241b78eb70116024475e8451030202cc0f890ca83033adc002849f2502365400281811cbd127e6c981811cb911460488ebd1d6e07c4286853308a1126e35f83ca891f535c1e8804100620334245c3ff0a863d5a0c0d4ff272d02460488d7d083e3adc0f9848f1e5a259c68f8eb7091e001479d81f307a2568a048cd9703e63adc7a1849d0a0a1132045c05906de02440c0808a84ab107c12a408b9d6e365c045811f1c2906062458d7c812301641b781810121123e0f9848e89333d4499a8f54891f1274283844c83030e3c24581811b31122e0f988be8913001475b8f3b07c31c141a24091871e3d0c6cb849d007607cc216895f011d0166048805907c23b9a241ca6523e1119653488b92016067a1f0c46507c112060aa825315610f8604880591dbd022e85687d1272d0166045836f07c20164240841f0a1a10fc434900b230e395a038c51500e11206096841f1b1a541c097858288e3001477b43fb800a360a1f0d49901173c041b78059011604cc05783bf023e05540c48aa1026a083a045c05901160dbc687804b071e1784993961685271a34453800b2aa5022e02c836f025a0f8402c812d1b0a0164096829307f64cd401d83bf011611c410783d316ad11c63ec88b90a661ca41bc87b10e7e423478143fb80b204b41b78d85025a00ec1df808b0fa221448bf8eec874b0e341078b608527024402c9665071a04b41df8b61025e083a02cc09100b20a4c77342ed84360bb21b2c00d110d0a4e02c82931e1501c6038844285e30004814429386de0a4c20f83fb27150a4e02c8f0084c717641314255a5d64b9a02cd49900b106865538e0c80b30a4c12a836f085a34d402581a122ea046c02c429386de09549378d0e84ab024476f8efb04aa0684048836f05e212741b29335071e393c781829327610d96178838d2cca14dc2828ba485e3028402d95db0749095677d8eed04aa0dba0d0c3650342024417883e8889300146d743e9800a3b72178c36506de068417880052a3a37021b2c1a106de11240fc836503420dbc9d587d110a20fa4621836581223b7a0d0d49903410bc620f803b0a8d06860d0809106de3b7c17893351b0a0efc9d587d11df61274216965b1e050bc66c280911dbe59941df87ba834302441b78d851dbe0bc49fa87d506ca212cad44091834211c40488473800a3bd2157c0051f5d0686238836f01220abc23981a101424a041e883cd2a7d11ce1578133055e11c4048836f08e60f3c9f18f0b08ff1154480447388e20dbc04884730a6e14340e89383169511ce048847106de14340e8938308fe06145a542af855e4a04157917b08e611c4059847e88e70abc8bd809108e20abc1b7850d03a24e0c2398f2088fb14cc58643cd8a0e145475042fba9be3d5a157c2fb055e0244238836f1b1a4cd4785938b10d60a0478f42af85f600c415783cc85f702441b7847108fa107c6c682fb1a2d11fe0e89383158511f6048850d06dd11ee003935e88f343fc80944738a662d2a238c09108cb0dbc22bc50d1805114e9b281131ab90e56579839481a7034c3d5403187a2016c0208030835f58540d7445184162d7a220c50d1721057e37c815e8123024478043c383a22ae21ddc3ef29350dde0f5943086cb10b406b409186ee0f0c1a1809106de0eec1b28d0f042610b437043bb86ee0f0c1a181d1077e0eea1e1c37707861102225c0a103410f0e1e8805b00824a7c1df83cd0063316c1f783c71eae114401883c308960c64a0443c3838e0f0a220c091024a1102227cfa3034a38a2226d40d227d1106048836f077e0a5c104844116b911266df8053086f40d46e543cd841226e206bc1df1b95024672780d702660dbc1bb80910a6e14440e88343169509ae29b85111721024606b8377253e02420d0c4112936535c10f828c8123035c1b78091026614dc1358b0c8123068421b8091024606240aa8b3483430f34727849d25623bb206bc377034202cc06b442781d625f21eec3d1172106860d0928103420f441b78537172209ae28885051d2106861bb826b03410c66338856e84d70dbc13585111c9d09ae135836f1c9e3bb423688852c2d09ae1b7826b06310f367d192af1d2109ae29b8641084e14141358f6f1b7d09ae32084270a0a115429b81f9173e1134236826a863301041b783bf079a141418c43cd8a6e372c74883cd03f214445af8e9f08a21efc107437786de0ddc1ee844f089204b4687926f1df511261e784490162048c0aa81891555112629b8efb0a0a02c408d8448889f0ddc1b78d0f089e3bb41749616889f3bb48c58efa86cb07dc1b2444d893a4a9a224c15503122ab200cc01916190dde1b783d507ba11241bb844d09761414a9f444da2f63bea224c3dd024a0f541ee93e306de19048858537084e1414532849d1ff2153421692a8888311b4776443783ee04dc76744278a6e0f321eec3dd1b09105e1ea840b25c6105c8278c672bea0fbc2d59370882f0104a4d83b307de464c7ab440b80b60f5482685b929ce4dc2203d4df01ee4b8a1eec3dd06dd0fa68bf8fa2852f11fc14b8c9e87c337541eec42d03bd0f367488fa30a223dba18cc53706310efe0fc8d848777082459f43a183b60e846c443b1827a) (ReplayFast.packedGroup 6 0x103c924800f01ee044c70a84a104863ce42188f5729ae4b8c2b18ff4848749247a3800f1e96485ca12422b9e5608ac7a140cf87a6319c067941a845743e46cb40cb819636120a8c4311eae101ca6b40698f621ed47fd82cb00d1032e09481270195033e23b84750b0e162c7938151048d032e0598ecf0092003c07b81130456492420780cb08623d5c97194df29ad032e767800f019e090c131842f03ea032a121c00f0467480c7d440cf9c52033c71b422b801e08ac1788f86845707d4115803b011e1f64407800f069e4a52115c113001e08ca024c0491d790586382839109424b54415885310ee0b4a0afc0f700dd01260248d8480df4cd43a8805b0a620f44971916f00be4ccc23b8f268093049c024833b1fad0126024806f05e23f52037c0b30092058411581f90a6202343ec84ff14d222e4037821b215642340af824280df10c47e184a7029e32dc02d843101524a047c392511fa201bc633423385e238da115c2331d9e0de40fc8531011a1f6427f88b904563c0a140c40b176508ce21881f90e0a02343ec87d709fe40bcab581131c6e1284262845508b23e1c07b83d11eae5024a6f92e282c308cc0fc808d0fa2402c0b090d702523f0a0b0c7d120161f6445c8a6902c108ce05d853103f202341bc8233050105867d48c991936067a05dcecf03f2058404640499e0202ec05987510a6207e416a933506760de4024891f26661be439487231f7e15dc1b292e31efd0cee0fc833b0fb2023219dc2a11d9d0b5616a8379123e1ca406b42d59d9e07e404687d1200e1f6440781f9029a0a5c7d18e29108a04ec6a040bb81661d4429882d5266a02ec1bc8049123e4ccc37c87230aee4b8c12490f91f0902ee059814d086a3b3c0fa833b1c6a082c05d8b5486cb00ec455433b9d9e1c1412442d585aa480c7d342d5824e07e425d814d1d9e0b54714808d0fb2203c227821321750b560fc82978ea214c421490a5011a04ec3e882d5118505860b082819faa34cc7d442338fb222e427f822ba1561be43d8873f211908560b0808c83af4444ab541618fa2402c3ec84ff2ad6435c7d340d79f823d0c7d1842901ad02ce09280b28197179c10a82328167022c00780b3018e04a40b080cb011602cc924800f03ae36746d08d9b1fbe36520ebc1610196075c0028dc283af022c065800f02c2075c0028dc1204621a41b2919083af00146e34161819602cc045800f02c2031e07b80c682c337340078dd30856365c9248dcf1b7e49040eb88588197022c059800f01ee031c06581611d760014065416182c2001400780f7018e0e620b0c41f001e03dc063850d087e21ac140847082af2a74584848d090e2c642e78b04819704a404580b301963d147a1849d0a0a3d140078f4b085649247a380f7018e15ec79c8297072211b4920885310ae217444484e30c462e842cb8b728197022c17880ca818f103c92483d12936535c971805b08be158c7fa83cb018e0a9c1ed40cfa05638ca065c00f03d6044c0ab91a4816702cc6be80b30116003c06780cb1b7636d42868443043630d4434800d2016490c6ad811902c1032e09480b3019e022c0078b410196379419d8dd68197022c05980cf001e08ac9c688692016032c10d81132486358219dc373267908ae6ee91d1022605246b340cf9b0a02ce045833b0166110476485330232003c067822b28163cbc79a8e1d1c2210ecaf584a310d6299442e862307c5110619d808b0166003c220847b271a21a408c90ad1bfd1106045836f1e2e14cc067436f883e143405e40b386de0cec045800f01663d6479794fb1e9d02ce1b7833b0116003c0598f2d1e6a408c43490ad022638421b7c33b0116003c1b7844108f70bc47cb444180760a24a6d8fdc86df022c1b7800f07bb0bc4774436fab6e0cee045833b1d790bc610d842f0bce07ac1408a3b0fbe0bc219dc00f1e061a0476f42639f4640ac7df41878076061a0abce37215a3f2a08bc85b0fce4e3a045c05901163b12032c36f00b2022c0328e67022e055c69081971e91055e7a48d9f000a3cfc9408f331d12047c70c411780b2022c7a48d9f00ca399c1b7841f1ea6045c9848d20822f022c02c8d9f00ca399c7a98f49000a3cfc1b78537022e0f447338f490a2a02bc58041179e9223547994065811601641b7811701223d242868d9f083e055c0328d2082af367c0ab92811e65055e45f812f1975045e04580591e920dbc7a9811304b23862048cf49000a3cfa045c08b0266055c23d805906de024400281ad04c6398c29b811707ba3cea131c09108f60dbc0ab82630a6e0cec1e8844084c7127424180dc82af055c02c82631e5a04cc0454483883e4f1c135d2e710d60034956426386de0164045847b02ae3af424182630266045c12a8f5107a609aa241c1331cc5045e28a811684c7098c00281331e75098e0998f4282af0dbc02c847b093e12ec29b849d02ae141c247956509063cd421981430a0e1274a6292e710d20034131935e891f559472e41579cc23cac6318d1d028610b422c838f093a123c7a593351e8e15440ab449f893a127c06e8005293a3ca224fce6125623ce2247c8670fce496223dc12501150e5680282211d8d055e2f08156822f045c68f408b811602441ca80af026a0292234d38d10d644bc2f0847b22b9114653291f11b410e56093808a8673))))) (q (q (q (ReplayFast.packedGroup 6 0x192c7eb404f84523612024c43117d100ae02b80cf009e003c024802b028e04b4097852f1d6e056c117818302c6368429287f282c7073c0b14183845e060a0b1cf3503de43b20adceb71e563d2c5f98d96828f04940678d7d019e3ae406780490eca058cb0d803b29ba56f484d40cf819e015e02b804f081e535c00780f7018e4b8c21882fa819f013c00780490056051c067822f02b5060e163852516e9056e297852504262dd2067c1250092051c027800f02b6060c6c080cf1b0d060e0c18ee1050e51f20c1d4dd2b7a43b20bbc03b074d056e0ad8ee8828f013c007814702ee04b4097822f04423b3c10281e916a505de09281639b0a3bec87c8ede828f05dc027405780ae07fc75e8057809e003c0a38057000a11c41788d82828f013c0928d8505e205da067c36d28f9015e050822f1821013e02b8ec50092013c06781630896015c0a3417f83620dda0a3c525028e4cd46c68423087e067c78f414787a2076c07b81471dfd058e027805708e5051e0a392e282a310dc006831e80af033c18b80568167058c85e83eb21fa10e202bc0cf00ae4a040a8405780ae35f405980570092033c0a883d11d7e1bfc0bf933505863b1a0a8c0b300ae07fa059cebd00af033c02480570166054420694d70a9a108c29293fa82a305441fd80568167054402b8049019e361c37f83fb07a2108c98b8871117205fc99a8d8f01660cfc2188579283505fe3b281db0d8e2e6ca408b9c80e700140398dc082a30e6c02b407388460daa02bc0f7019e015c1ea804100921d940398efb2cbe04bc1df8ecf041e1c045928b6316ca12542498b5f09962d6202bc3bf00ad01ce02483bf0976049c039414780820a02039c7651d9e1c041078072819f033c75c804f0846013c0678147025a3afc1fc8366819f033c77380cf009e01240a3812d01421d9423995d91e16116458281db295a45a20a3c04f028e054479984231b3e00ec0248525070905460a38eb9028e35f40278049054643b20a3c0cf009e01246c68ee70076108c29293de81e3086c0d340cfa932013a059cb411b12363c289821b034e10fa039c73916c901be29286c70f024272034c423087a21ac42482dd10f2094430083551bb1013e75e81251e02049c6c280491d9e1c041244049824a0124059806f001e013c764800500d2492420780731b9237c421883d11eae535c10d903916e101ce1788f2280d33b2400780691b7a37c48c8800129b604a46ef4069801e04a42118ec905e23fa4a618fa0809f0124037800f0166013c034807306720124059806f001e01a4039804f000a3d04211932110d6090400285310a32299408981091c2501a6027804900de003c0598d7d0a6201a409782771d6d01a6034842102264e244358ebf298614647088a65021101a60c38f34809f02cc037800f009e01a4039c40f02a101a6059804900de003c02780050be601b42078041249214c40398bf5019e14646e0812f1b5a1c9497f8da7023201a4309837106fe05fc0c183ab22ad033e1768dc680e70124037800f051211c2027c0b3009201bc2f9806d001e061406782630a62057407b811305a636ec6db8d5b02522fac5f780611b664c848c8851910d201440278b0d17222cc4805807320d22d2c0a381b301e20a3a169cd8f02520ac68c8800129b6361a067c05b086202a429880ce84c70124037800f05124f04774418580920014037800f030a108c6e38daf2322000499e8262830b0124059806f001e108c1448184833f4644435800123b906160028f7b00764cf49ce8fb081f7162c89980fb25c5034e650819e80df034c0948ebf024e06140698c2d1d9202cc08980f7007e01241588d9f18ee386400284a11e7e10c41e88f5725c601bca6f85190766115465d936a8563034c0598049030a3b240898531185a03dc00282b117ce355c6ca806f0942146422842b1800a3adc3828c2d03e602343ec87d709fe40bcab482b100b610c4054806f26ce386a158d3671c25061609380d3030a0ac40948f528563034c0248d7d05623ada120c1291e7506160698049030a367ca6e8f32830b034c0248113030a364c6ab822b88b20e2a0c2ceb703e602343eb902f0a3254149b28e1081a7049c069415f870e3dca069c0f70092034c76d800502be04a439c822b030a47546e482d51f7508ae7f38ddf03ee0a0a0c2c1851bde4784a2341858e0a061428c8ba882bf034c024815f1bde3e7cb3a95cc82bf012406980051db607dc0af82d31b91057e0698edb03ee0a0c02440d3809202cc115812901ee00140698241196a3b5c7d78ddb19824b8c0fa815f03621fc47f2424181a6012400280b3045604a407b8365180236a45fe8dc103ee10c47ab92e302be15e40d88ddd043609021b2c39b00910d3e0028d5d21920cee28c929126c90b560fb8f3707ca258a115c0490456526476b422b809208ac6c681f5050508ae02481f704560ac4169c20f16ae0f4c1d296651b010ac69cb912f299108ae02480d3000a08ac131c1291b8108ae02490c906c5067e0cf8fb083b33d846d390c92985034e02480b30a62083c0ec858301a507669c080d38a322d7a065c39108520fb2024c125016601240658ec9185a31d4298822b025e36b4392811903b24924230845b25fe482c2b1928b05621d3c06941d99d9e003c7a5822103b108ae11582439e86) (ReplayFast.packedGroup 6 0x1d94325808a817710c41e9941b00b61112047c50b011d02860fa81f71ba1024619e83412919023e0a192652761015e0028f3a8057049c0154031800a3702015c0310056013c924933501e900ae02780310056015c32d840f29ae158c07b92e30176031a02bc04f0062003c01584331eae18c40a88146806304a409280311d6e015c05080d7009e492404880051e76146404740d7809e49247a18f391e923d2c02984290bb6035c6cb811502c2385206bc04f24924dec7a440a180ae00c4027802b0cb6035c21180fb01420454821860d000a3cec28c8479094237ea07dc03100ae035c21180051b2a09844b140d78056196c79c8f43009e090c7a28ec30739015e094800f006200ac02b864b1d7a586c09280310122001479d808f9d6e00140678d9480af0494018802b028e003c75b809100ae0534047842301ae366419d8d5681af07cc0028eb7033e3cea047c02b028e003c01880570ea2053429880911d6e013c7a18f391b2e38540298705085207cc25081610bb2061c45387d110ee181404784c526c615340018455250e4f14429950f0fda4a6202bc0310122035c018800500ad035e75b8f431e923d146cb8505019f07cc06b405789123cf2018c04f00ae0f4402d8031019e03d602783d1008200ac5ef865b0cba01cc97180f500d21afc2d480fb29ae0ecc1f783f318ce053c827406987a2016c7ab95f528520eea018c069009e015c015800f266a10cc0a38f570c62108c1e8805b01ee3d6c0d8933508663d5c2c6844b00622e6484f85312a1e04ec0df415187a2016c99a90cd08663d5c2c68031213e14c40b9950e81a707d404687d90fae13fc817817680d3013c02b83d100b601a400780cfa492103ca6b80f7018e158c7ad80bb88623fd47ab40738b6a17047ab83ef29ad01a6027805707a2112c02d80f71eb606c40348dd103d6023412e87d880d33b3c034804f08963612034c1f700d2023202bc02b009e054402b92490cba01cc885876524924324092800502c6033c05d8f6d19063dac18691d6819f00147dc8dc51f5e086c28c898c8177001405d8dc717e2370418690228177001416a80d3011901ce02b804f02a24924092910b00e63e9c7d180bb1b7d01ce0a8804f2216049402b92491d9e01cc6e98dcb03ae3742039cecf03d601cc7e082151fa901ce0f580bb195a32a47e180cf0119015e02b802b02a2192c02790c9000a0f5492481252216058c0af83d522164924092800502c601cc0b58fbb1f5e4c5c482944682d70f548859249024a00140b1839b00e5035e79b83eb0899015e0a880571d9e013c092802b0c9637541ad92491ba2442c1398dca80af0544027910b024a3b3c01583d5249201040f58113011a1f643eb84ff205e035c0bb805702d638d20a8c17102a204942118005031a369c1648f6c831b00140c6823b1b8d063621181f5182a11c20b8c15102e204946e78dbf2056374a0b8c2f104650546094800f02e20544092818c833f1c1428c80b2831b00146e08da71b8a531428c886b10f2114a0a8c12902a1061e805885126b24f0c2bc846b031a0a720a8c171001e05440928dd082a33b3c0b8802b2192051c02781251b7e372c38281511b9a14c40a687511abe1284382805302c2176416088a710ee560c26284c30a9a115494393c510b6543c3f3961882a304940a84171a1920b64094800f010e035c76781eb010e00ac0a3808d0fa21f5c428902f030e05c479b870508aa0fac2268491001e00ac0a380f704161cf43cb8b28830f003c7d3829722fe3f220bbd5830eaa05c2039c0051b9201cc6e2415f9ed63b6c1b58ed682a3372c24e842d02a1013e092815f009e35f20afc04f1d724f040278ebc80d30a843ec404f809e04b40348d8100d2057c1ee800f07363b9a0afcedf00d3013c09680691b0a057c211838f02322f745f08d8f1aaa052c0978d7e82bf003c1af406982ee01a40af86811e05057e01d83b7001e3c0480095ba80d3013c096806902be01a476f80050846077c1788ee7001e3dea034c069009e04b41fd8069009e04b46c24069830e001403482f11ded01a6034818780764894776415f889236c2034c005001e013c09683fb00763c444ba404f824a01a40af8db3009e0bc47c8404f809e01a40af84231b66003c0ef8ee682bf013c034815f030e36ec21194c5232221ac0068dbb02260c4a0c3c04f00d2057c00794991b71057e0af8069009e3ba40c1c19f2989057e034800f1dce0e6c02740d38fa2402c3ec88b914d232740698fae80d3049c0c18069001e013c0c384231b52057c6ee418782ee013a0c2c0051ddd060e02781830846044c1fc8d5483075374027415f846210f2034c04f00560014034818302be0f4c0ad8b990b6a506c20d89631b0d057e8648dc102be3eba0c1c069009e00ac0c1933507a6056c32e8b990b6a1d94089941b083610c4a8281851bea3b5a0c2c18507f235920c2c705068a0be20c1c04f000a43240ec8113030609a46e24183869e1c140c14163a18e3b5c0fc8da680d3082c07b804f2b020e3403481852cca058c59184911805058eb3283a91b0d01a6ac0804f030e5994034870502c501a6b3292db00d1061ea828d8c830b57346ed4183807641ec1b141638f7635fa027c125009d056e01f837a828f1984007865e819f1f6423287d0809f013c76f4057801e)) (q (ReplayFast.packedGroup 6 0x884033c04b01364c340258039274e026c024c4912abe1f7a010c40d112e472c1e7801700421b041d790f500b9001e0338d0b00ce001c0b9400d809242fa003c00d000e019c055c1331a21012609e8c2910d5003603380490019027e211936880933344211800f26d2345a006cbdf00ce001c0068d10802708842ed842326424cb443588690016203480594e103ca040404e400d8846003409480ab023e004c04f804922f6059204fc4231a9e340467795892641012602493212c024d12024c0fd0312344a009c1290023047c6678ce1199a149c09e968c801b108c8c0854d22f6118c206812926d2333c67085270bb6012437c811f001a129c269852d026a338c3808cd2801b108c5de8bb919ba33346708cdb0a1a052425185db271a47c4435887110d2004c006801107260b743f687bd2016218c04f810b2be6139c272822504461b7c312846f0399019e003810d00ce06c409981b2836304cc092813102363944702930b0846012c0cfc13d25de30a43ef4067821a001c0334145827a499c9424067826604940a28f0d264221a480581dd00cd04360868007036206fc0cf803710c205da0dfc129033e06ce0078f0a8363001c6c381b1084610f4434900b023e108c6b592851aa906c60948d86835f3a642f395d4831b1084ad5416b8cae14b41be8246821b001c086816b228600dc09488611cb105ae8a18f0c821b108c0869143087a21a4805830b02524a146bc4165a302118c0d78047094e1034218811f1b5a15ac2b182a52cbe48ec15a8685122e24bc38c84850926134c09a891b11de13ac9eb90ea82a31b0424d4145a2863a8a086d1431bb9006e2868c78800f006c6838007003607fa04cc4a103e20542003c01b000e3ae2024c1b10885001e00d8049000e05140588099001e059482181e7084604c408641659cce2a9c70c4145824a001a086c4bb1d6e0bcc90781648133046c003404980360e52003c007009202642119309001e067c73340998132003c6cf8423023a043475b40999aae4bdc6b640498092001c2119309228639a2024cda1000e05ac6b64007815a044c024961302ba003c0c6843317be366c5f38d570846012c2508519298a21ac434900b013602641088145000e0f3c8e585892c2a2c042758642800f108c0078d9f000e4ab20c6c18d006e012c06184691c3106361278d56800f001c490892b17ca2f8c0a395a50eca243c19694188093108c28c843b10d2402c9528ec68037012400d8172814b128405240c1a01603020b9c0051a1903ee0c6958a8037012400d80fa822b45344574109a25e1fb4aa28088814b179c0f782db07ce2bba00dc01b014a04c421181250a320454007811b0211045621181b3022a349c09581211a062a9c6784115822a340c290817325d9045608a814f19e106ce6a791fd1a062a9c19140a5803600a4668842305a2345a014c00f1a31006e00d8131003610845ef8029014a049428c81098212057c0b2c173087d057e67b8aa719cd04266808aa719dd029608d801a805312ec8fe8029023606cc5e28aa7178500a610091fd084212ec08d951f02ca508c29b80a500521044210843f14ca5a0a060c1430182057a00dcbdf19a2006c08e851908424f7c21f800710d604246724193a71621a40c6d00b0442517c443401b8976064c00d813882cb10846738cf70622540a052c65523ae33cc1888d048037064c055801b014a03dc67b40a5884205943e8900b0bce08840f78a3b00024ea200dccd3199e006c9e48cde8037333c5df8085097643ec66e818d19c6195405284310966006a0c9c113037e10840c98962837f10846698ccd1fc65312060c675272101268a180488037103c00d9639018246720d9c2010822020c218801b2c72119c22f923b2516186c30b865523b506c645485fc835f117c93841a7823638aa0c5c0051c0105c66c19627022a04ac0f381711c0101be0078472809303ec024806f26ba363a037d35d00dd061e0c581a680df061c024806f035d069e21983cf078a069a0d7c423087a3624166886880df003c0248d8d030e01245ef806f03b60fec0c5c64d086a0f3c8e58589078a11dc23a96150c72298c3ab81c122ca174a037c04b08460574802843d042221ac43488792016026409d818b1b222f845ee85190dfe01bc0898d5509424d94211804b087a21a48058099066e08748be8007230a03bc1a4418b8c9e062a0d3c64d079e454c0d741a583f611320c3c049030e06940d3935d1af1069e007935d1aed06960d28c8d001e36320d2cc8d1b1d061e0248187084600dc0f99640833f108c59b41879ad64bdc2118d55023a04346bf415182a244fa024c125009105c60d28ecc8093020c5ef81710942061c55380dd02ee3ac4613825f04b21154754901324e201220c6c70306ba01ba0c3c1710a325314435887926ca4bdc0988e4882e305c408d8e0d001e382a0bbc00f1cad02de1e78ff90ac24f8c20880832396017419880b682e70994435417182e237cc290827f0e0a07c405941718846043418340fb9a16450c07d416b8a4258f4a014163a24a3b2a0afc49d246d054616d87ea81f703ec0a88ee9001e3b9a0a8c42302620434765414f83e2069207dcd811a1603ec8a0902281f70154154827081ef08840e940f5804a02e200cc1470a72006206bd56b043622c440c80e2818f) (q (ReplayFast.packedGroup 6 0x16a47ad904f2be902fe2348ea881335504a0140658a320192036c007009210c47ab82370be607b4057918d2b5a0aea032c5271ae501261e8805b08623d5c0418ff927c6537c7ad92ab017d007602380c5075d00561098293203100368e586830041001e00680072932001400e80151a19007600280151dea001400a800f1dee00344d18006802b005400e8d16808b1624b0a864b01fa019200ec01500da042c00e800f001a001c11b8099045e466c02282b704260122022c099020601140068007046e0ee468981072719040e02280830826003400382370862129c096829f0162024c0918609054a313a00ec015001e346400a810b001a001c11b80ad0976003c10d822f02062b94563860d040a183c57082eb15d200740e8865f15761d9433188d9103e232ca498ae705961e9456c82e115b500760068007046e02b4007822f15c21a4403680150216043425d859b180a0f3c1d687f5002e00740a88461176e1a1436d870f11b220ec2ac410b802a042c007800d000e08dc04c80450772344468c800d000e041c811410d801a001c0078cd505e234b2085c0151a22003c00680070a32110c081824d1a31040e0f58cd0813300346854049801a001c11b919b03a22aec09480b08073084c56e4011846e560410492df078500360089499002a003468b4011807204cc0084039802a344401c8015009233d45538015064100e601c9499013103f621a81728133005400680990092046c12b4099801a00546a18401007101260249499002a003466f94dd1a85014629393e4808710848c88001267500a610d8f19000a10841c79321232254dcafd88710002014445c894f267642342a9854f280a111c8d6400d801a0054014400d801a04cc04c400d813204c40068099020608dc00a811b0086079c07e8cfb049a42fa07ec01501f9041e1188d08820700342108015071e044c07e8bcf17a6348c0a58cea81fb108421e886b19ca10841c78304801b0264098800c8133003c00a80992782338204cc01529e2334200ac67d002900c66aa83f91b0d004601c8031002a001c008966f0132333c66d8143001e5a3c67040998132003cae3886b278e4c846a4409986de33f2008c0390062005400380492cde003c008800f2b8e4e7443593211a0642846a94049802a00e40038031001a01240a08585199e407c08e8ccc80930474007804919f63364675810b1a8901261158ce4807300340988113001a04bc0188015000e00e400780fd001e161466684a1084614640b24039802a001c01c8ce4801b003408f809880170b6c004c13d020e1f7c977800b001220bc0f1400d813204cc081800f009200c400a80070312003c0cb8ccd199e003466f4103800e0054024810319ee339c6698d2702174ce409e968b0fa1040e0858ccd199e338416d813d0205042e08593390fa2401c3ec880f19ca07bc177410b97e6340a068c1432d1d0266085811b009200c400a800701323364068800f0219034666c8d2319f603446a24099809200c400a800702be003c04c81898b0a334a04cc189001e065c04c8cde832f003c2c24189801e06220afc049000e00540af852121f23384110819c82bf5374667410b809200540858ceb1a460b6c67d8423027a040c6a2800f1a8607c40cf800b00120752081c5e7044257943ef87ed101a447c081410b802a0124003838f0216003c0cb825702be026638284230131057e024801502bd065e67b8df31a02108c1f6410b800e0054024838f0216065c67882210a4206769a2886920160d5c9d44197800e0054024838f154e042e6818cf71be6108c25082210bce46cc08541898b0a333a0a0ccd9021b05046a1409988b24b82024c129024a012400a8007021a044c04c4165a97e337a086d65919a5026600380150062012404c80fd99b257746a140998b0a0262024c125009102660d18ccc8093044c00a800719ca003c01cc04919c200ec01c4049a9e208ac66c4039a9b63512018cd07002b0434099818900620124764800702ca03f40588039073e02642cd842300960054199959f087a4cb40ce82bf10d621a40db912f201620048b9960f22ba2f9207ecd9f01fa399a04cc1472bbd012608681330062001c0c48049084645140cb4049821a0264422813b0092001a04cc0070062059404c8189007225d464696348133368404c8d9e82cb04340998031036204340b28006832f366c0cb8d6c82cb003c0b2843d10d2402c8a28d9b277e444a0d8c1b1026604320d8c00f021a00c4003818922863684734939d24e64284764418982520436018810d1d7d05ce3a8864b0c710596210841f1eb104fe1c793210bb621a46c4950b1aa903460f793ee80630344099803081fb49cc85040d1800e4f04068800701fa3634080c00f1b1d012621192f50f8e01248b940d1800e050401c8423247210f400a8be1027d02662ed8421264221c445c95c310d2402c01c923900960cccacf8015265a45cc06882bf044a088c53840678bc20262018c10d0062001c01c812510c23942018c0070202003c2c2800700ce00c4086d573000d019eab984230202003c003803917fe2fec6ed9239003604fc9a240318202003c003803917fe2fec0188ddb084648e46ec858900ce084419a8ddf027e4272085c5e709420b6c88f91ea8203001c08095731e19040600380fd8842) (ReplayFast.packedGroup 6 0x7c00380710846146421c886b0bc2044c0b88d5507224b52040c007003e01c40368d86803f0204036801f000e028c821801d001e05ec06e8099055e001455381a68133001c051904302f6061418e930b0e0a001c051904303ce02ca00fc01d001e363400e8bdf003e061c1fd401f9afe001c036808100ca361c00e800f07f6016c1e8916f008210cc7ab92830b1a427c1fb82bd003e15145ef870501320f4402d8151208259c411381c501f24b8a04cc7390a7a2e4a040c007014e4814092806d003a003c0028dc11b8a09ec6d340738c9e0e043a88531010101b600e800f000e01b499a802680db00140998d82803b01cc238800508420074039806d026604d4003802b01ba3aec6c182ad1d9901b60368073000e007482f8099025203742938421077a360c8dd843a813304d400e406d80e63bd4039801d026601b2039c00725020072013c40d29ae316c245909e803b0074013818480e3028c9ff4027804e00742384027800a01c4013807301174c84434900b10d644bc21082212646026a039c007005647f400e8d8280e30074039807101ba1084002808b010e0984a67408b81ba108400292ed154e01c4045811b1c01022e0028d950462369a038c0dd084200149768869201604c40389319000240a475d4073804e007406e842101820074002800720be360a038c005154e04746ae4027803a11c4002801d1dea007401380dd024a0074036c0051812360a013c0270a420074002806d1e82300c7dc406d800a009c290801d084201b479f8443062221ac4348e2b225e402c81480010112046c6e2406d804e0074290800518063aea013c027003a001c0028fb9084601b46e380a32086079c0fe82f31ed901b600e800508460b7c7b68005154e04747164027803a009c00280070146410c0fe8ef50842148421f886b05ba21e4002832f1d99009e00e8421000a360c4a294ce803b036c0368e5100da3c34013806d003a01c4783401d81b60074013806d035a3d3c0a1968c80db007406d800700da021c04c806d010e036c00e8027015e041a036c08b00da001c06d9325004e05d2036c0db003a009c036800707a23a9c6bb8e671d620f34039844301e20162045c08b0a42001c9928455004e108c06d801d087e21ac43c953d047202bc480811b1c0d022e01380db00da0634290801d000e0f44083843f015e21ac9f1807310f21154045953d0eca14e40bc890102423912013c01d01b601b40038049018a009c7f28ddb1d423d4c21085270351009e06280db003a01b401380c91cce060c75840c981b601b400e80c5004e032415c8f5c819300740038049018a009c2109581299d009e01380c5800e036c024801d013302bc11c402781b6001c024806508623d5c2bc801d00da37b46cf84210131007606d80271ca2009c00e8f0d01a23c1a013c01d01b601b401380c51cb2001c064932508aa0b9478a40c980b60f447f582e508aa526c1f781e1078d031600e842301b603140c98e52818b03dc01340c1a5da4c6443480010991009e003801d0216036c03680271bca37b423f9324804f0074003810b01b633fc211802701f635d2013c01d000e042c06d806d004e08e400383d1264a492467f805b0a6e117ca818aa710d203046b1829117220b5c13381c71eb5009e6f180c12b39007600383d100b610c47ab801d01b601b478f8027000e0f4402d84311eae036c0368f0b003b103c84394df003a3d6a013c027000e0f4402d84311eae036c0368e57264a103c84394df018a3d6a013c1030842148400383d100b610c41e384751eae036c036806b02a210fca67886b10e6079c43c87ff01ea537c2a18f5b01ca05bc1a8812f004a40e41368f1b05220454992866517d2492c06494570db60564013412f800e159c05d8115954e382a07ac43107a2016c02090872812103c22a953d1c1602ec07a410381b6001c0858065086210840038f570af210fc43888b90bce510a06dc007017f0f4402d802b014e4332036c103084601b42f980bf035a10fc435887905ba041c05780730116036c3b28f551e9e398c29c874102862cec9db8baa81b717cc039808b000e0f449f1845501b631047ac4107820e001a06dc5f3000e0f447fc80730a9a448404540bf8206001c08580bf01b63f746ee8ea3278e4b9c43580010fa5036e60480bf000e042c0818dd701a235ca05fc1030846036c09780bf08460454097c007021633fc6f28d79093a09ac21f40db9812036a085c3d101463fe414693e281b7040c06d812f0be6001c0a0810b0a0e394a0a0c1e702825912097c0070302028c6b540db8206108c9768871117221ac16e887910d2148400380db0216079c09781418146410a097c0c11b11042e003805b07a20104630854d210e0fbc1fb8f5705660f1a06dc5210be6001c02d83d1030207240518f5b0216079c086854d22420aac6c893012c220844ad0857901b5043602d83d12351042e0038181014607242f983d1256631846c8854d0cae105c2eb410382063c340818e59022a040c0038049000e35e402d84311eae4a0c0038aa70522359a081cc090842176c00384311eae15e402480652806463c438406d80da08dc2f98007020602bc083c1810cb600643b2808a820701b421182370be6001c1e88ff90a9a01cc045823f27f501ce00383d127c63fe402d865b00e6)))) (q (q (ReplayFast.packedGroup 6 0x7e014803129e2007c00e8007009e029c02b80410a6a000c007801d1dc6076c7758741032a18745894041803a001c02780030caa0074003804f014e24ac770818f1dc5007ea788003003a001c02780a71dc614349c6886910c601047759245003d010632a847c806300a409494f10082108c00e8ee11dd600c4137812705163b2a020c01d000e013c0538003037253c4018c01d0a323b82014c007000600a401880411ad6417c001800f1c8e39641ba8e50808300a40594031805204cc6b54029884604a4014800700060074027905f006100f6080800280530074003804f0006417c6c04003805200f400180510081000e03581330082000c0368f0a8083000c003803d046e010201ec02900de108c01e8065010e5604b01406f80521614032c03d00ca01b60148003203e080c6c64065800601ac0998f0a807b00a40328585007901ae0018d8c80cb000c003802b1ccd00f60018e57024a3632014c003003a3b9a00dd43308ba134a001c0030736000c00d8029000e108cad981db000a302401e402980fa006e00185850035007e08c8dfe8037006c14180028037000c043801d055100260d08f0c8007000c211801b000e0024002801f278e21a48058029259a00f6ae08eba803f001c00d802b0012037499a8e59000e006c01580c500de007a014c1432bc9000e001801b0012001c032803d266a3b0462c8c5500523c5201ec00305e9006e003801b0146002401e81c3000601ac036809301ba050c8e8813301a1024e00380a3007a070c09680052aca3bba036c007014600f40e182f480d7001c051803d038600741f4401b80d60024001801b071e024c2ed935f00da361a049c00707f64cd46c7406d823e04fa00dc009000600746da801d003635c428a800700da050c99a968d1b75006e00e8007009e0724599815b1b5d002600180090036076c13f8093024a04cc1f082551ca1024e04981311da5024e0928133019a3c1a00dc00918be000c211809300364ebc1d184591b0d024e0048c5f02520262035c0031b110026001800908ae019600e8ee28013000c00e80131d7200240328537000e028c63d8423003a0e345858ee1050a3b8c21f886b10f24ff413f40658012108c02b812b087221ac05c80c12615015e00e85190a1a3e2a004c07d082a001c096803d003a028c0918093071a05541298aaf050a149c556853b0902092c12d864f0f462a8c54f8c6d0b462aca001d49900d6019400480030192015c04f80db000e4cd41c78ec70532001c05d8dfa81b7001408d841c813f01946be40578b36001c02b849900b610c41e9809f079101ae03280090006001c01580dd00b610c499a83d3079215e400f806b0a320374218800707a6016c1e48579266a108c21f887111720cfc72c406b800e00ac0358ea28193032428c8c03000e146400e80051e52016c218933507a60f2479a8579280621c445c80de8193001c015801d1e5a3fc40028f7300b610c499a83d307923e442bc940329c60cfa062c007005602ca032c00700ca028c01e80030386002406480dd01a2046c06240d1800e028c01e81c30309032603280c9025609ec98540c9800e019401e80a30006070c0048184818b2a9c0c54003818a019400480c9000609fc066c11b0e0a599406681a31be5033629084c68007046cb328e511c0a42fc211813d10d621a44a787ed2016000400194688193049403240c580ca002405c827f0a3241f4060c2eb05ba00740b140b9803a3b8204fc579044257ea032c013013e00240328d87000e0fec6b5901f01763552032c013013e002462f80651b0e04449a2409f813e00242118031822600c204fc009024e00746d9801d04f63692040c0811d7500260998007001204a400983fb266a027a04ccd6b08460262004c133001102ce00e8e4a80fb007475c406f983a3064014406b843657ea004c0091b1e004c6be8be117ba00a2004c009026e363c0038423001204a4035806f03920fec02d843107a6319c054941b08d611d423b85790b16161c38e816b007e02ecb2480e51ad6176c990887110da21cc6c88d55117221d43ff8527027a189c24b876f02d901be21181290026317c4a79321000221a40378d6a801304cc00384230012016c09480131ad6027c1e981c9007e02ec03e80e5087a21cc6aa87ff0a4e57da04fcd6b0846317c04cc43d129e21a4000806fa0164bbc1844013803a3602004c0070012028c1fd40098252037400383fb007a048c20a809303ce004c00285e11c5a108c00482db1ed9004e091800500263802036c01d089101060158e56803f001c0158e46803b0074037801d0082149c0028c03003e3aea020c007003e00ac06e801d803a001c2198f570b1a4cd41e8801f0056003c020821f019a1044057401f8132027c00f801d001e01b421194c506220474705409f803a027c0368176803f007400f8099001e5314435912f0602023204cc06d003a003c0038099266a009c785406f80de007204fc007240e0266002801d00da003c77a4081a66a076a036c09f003f0074007806d000e007c03880811bb6026402d84331eae02cc6bb8aa7088a3592059c099240e001a04dc073064a0c52040c007003e01c40368081003a026402d84331eae361c9418007003e01c402080b91ad62a9c6aa4099800e007c03883fa8103001c05392050102) (ReplayFast.packedGroup 6 0x499c95a4049809204ac024801302ee057c075851d0f9a080a026c5f101c10126009804900ca05c428e81310302046c03380c4809300f4002851d01d604c40c0811b01b604f44409364806703ac01b906b2bed00c62f790e908d60bda011cbdf030d004e009839f004601340a040238062004c01d80070046161409f80bd24be49440404031802616140f99505023e04da011c0130b0a008a009c01302b5009e09e81090ff257da009c03100260144019803d023e009c0f9808d0fa2402c06d8cc7011500ce8a4800b007e1f4480380490302047401980db00f6022a019c19f00b63d5c2c69283213e0fdc01980b51c86036a024c51d019d00c60ad801300a2452488587d7205e00f41ea800b0b3600c40c0818900f60052018c51d1986025485a402380aa03ac4c04013800600dc92a87c9225e57840ad400b806a001e0c780310026008c00384590a3a01fc01881310302002c2178049017901fe08d8031800e00c405240498bce042a018c6810009004e0438012802b047406d4007814a00540188051010e001c01e813103020d6410d808f00fe4924011861f03b6013c024818c80ff01fc08d80ab018a147404b4031814a005405082f100610286011815d015e01fc30f80d7249208e405081da81af069c0b8401580a203fc04380a5000e00f403f802301ae005494f818d03b5005620893710a9a056c217801481af057c06b827e81ff0294011815d015e086c30f822f2b022f02052c023008501fe0ae8009032e001c075842f000a051401e402380fe029401180eb085e068a04ec0eb0a3a43ca012c5290a3a0462011c025000601fc0ed809d02b64924011409d80fe07cc04687d9101e07cc2ed8fe104424452034c15924be0372012c02500d201fc02890f9007901a6012805100fe029421782212b8e1f7c04e813d023e036a012c025014206a4001840f00b6535c2b181af01fe4a0c0cc82a700d106be03f80a5007a3e3c06d41a981424a0400140a19e3a022a012c07f0b0a014403f80a50142166c30f800325020f4402d819f004a03fc0ad85db007a462406d40a18b360284045419f87de0ffc62d40a5814a01fe217807f031e03ac0028013028b14740a28116831f05740044163833e03320b0c4b321c2523203fc07f000a004c00181a90262060482f842f02b6022c2ed805302c2045e08d80da80ff01fc001815d000a417c0988133030200f4004851d02b65994b15410b827a479ca9e407f8026000c028810b00fe0012085c15d085e187c002905f0262042c08d8181001214740d78053022e058c0c780f0835f056403380c0822f088408b40a18142056a052c087014905760ae81250149031e00780c68337066c8bc4059846e01620d6c237173106a605188fc805f109401741a785e201520d1c2210b1d068658c94811635063e2ed8160814b00240c780a5000906760938180832f00dc9098088814b049c01e842f0302029408980da832b1c148948062832700ac001418f82520022011c02300a1002e0f4842f0016036a0c6c0432056022a005c5e70015045e76a8117027a037208bc1172849028693f81da80030004050418b80020d0a0b4c00102d1062600095ba830b00046094183800232ba0c0c0011d9d05e60008bf682ef00046e84175800232ca0b9c001196105c60008cd682d700046af4165800237520b1c0011f9d057e0008d3a82b70004780415980023e9a0a8c0011f91052e0008fd6828300047a4413f80023d2a09bc0011e8504be0008c74825b00046e5412b80023f02091c001195504860008fbe823300047e2411580023ef2088c0011b99041e0008fcc8207000469b410180023e1207dc0011ee103e60008f7e81ef00047c440f580023d12078c0011c65037e0008e1e81bb000471a40db8002380a068c0011c6103360008e2e8193000471c40c5800233a2060c0011c5102f60008e14817700047a340b9800234e2059c0011f8d027e0008fd2813300047d24093800234c2045c0011dd901f60008dbe80df00047d1406d80023ce2035c0011f5501960008d3480af000469e405580023472028c0011dbd013e0008efc8087000475e404180023c1201ec0011df500d60008f02806300046d8401f8002365a00ec00117f1004e00080071df500260008e4e800f04cc002c0011b09000e68780018026000401e800700020014001800f02360022009c0130009001e00280070027108c02780010061001e0008003001e04cc6c740018116004c00380010562001485f804310e2116453495610805000600080051d7e35f4553830e8027001c0008005084600746c08ee11d722a9c9768dff10e2048453482fc800f001ca7881330069001e002801f217d000600093c100250006003800320be040400094f1002500060208013000e000c82f80050846361c976886920164cf400092a08083004c9e08040809f149c05e4041800e000c82f8035800a149c221886920165794014c13d0611004e001800f003a3ba40098005003a42fc014801f90d2402c00f402981ee3b8200fc005003a579409e811f1bfd004e001800720be004a002c0050052007c001800f29e2396200fc0b3000b00a400f801d000e013c2cd802300060074003804f1866029c0028423001e3ba476e81c3006a06ba00fc029003e4e24435912f267200c600e80550005)) (q (ReplayFast.packedGroup 6 0x124401e804f0a5e2b4a013c00103260096002858500a1006e01b9171036a035200cc85128da4f0c20280308017014c01740098866016c1e891d5078e043418c81c680030024005800f0002002a009d09707f9000600982370036006401380b1004a0604000811b2086079c014851d005a1fe43f6880d00660cac06e403390f21c1403c8602805b1474a1683b1018900a61ac812300ca033401680eb027a02dc0b381210ffa06d49674001802600940c08359004e006c0198001005205da000c025002608dc01380b103020d64000801b00661474382820b007500ce0968e7300c9009609880270036004c012851d023a02d4009801b004e009408e851d007200140198002807305ac0fc80c5084e05aa013c0190036004c01c8027030204e40418049005a147401f80dd02b204f425083b10852041201fc275030100b61ac80cd00de04f466387e10fc6215486090e725d2059a013c1310072006400d8013046e02bc016851d007e05dc06e802700f603948ea8158807f004c01c801b046e02bc00c802d043e147411b82090546036c569813d154213b45688005094214740138487254d00b6096812b019a07e4016935300de1f648c68a6902fd00e608d8019002608dc057811d03020d6400080390a3a00fc0bb808d0fae43040b780e523aa025201fc18100020d6411b80af0e0a00ec11b820a80772b34569954d15ad00e6009811d0302000400d812d025602343ec8a690426038a00cc01b003200f40338050805302740af4025825a04ac04080648033006c00c803d01b6407c02840198236006400d8013046e02bc014803b004a14f401c80a4807708dc0578029010a1064198811d030206b41058359072e2b34325809105c60e0ca4682950396425c0de4029810a10641988435046e4cd401d851d0052047429e81810e720e240b08b4701b100ee09680f9025652c40904029810a10641988237023a06040d6820b06b22b4c56680910f420b8c1c182c50321006608d801b0a6e004c11b80af0052009400c9335007e00e61b08af9023a0e2200cc237003100a600d8419002608dc05785370eca031c02c80a30a2200a41eb8b00805314dc2888143155a10cc0428029021e0a7a014c62f0155006e0098237007602c4099801b144e460401483df041256042df8ad4805312ec01d8013046e02c4099801b023e00a4023846322f600e4b2f80a906c201a40bb80dd027a084c0f5935480d308dc0a3808f16322c140fc86c7092625f405c4039826608dc03a4029802608dc05880a10a22040c0a880810221006e0098237007602c40998069023e006c1ec807701520d842948af70e8602d41ec8237016204cc03f80291555006e08f8069002600ec099801b015214a401c80b582ee0374019815e8073004c01d813300d2047c00d80a9016a00a609e80290102031200dc4a7086a0a9411b80b10a5a05f4422875108ee11d40a9829b0696006c01c8642816b02d40bb815f03d6109a05ac361102902a60a5805701020592034c013046e00ec05881330976047c05085110a5205441d080c7020d00ee009803b00d204cc08f9281046e02bc03b80a506c204d41c4820b035a2b32052c14b00d634cc0b24069a50212ec08f8133002608dc05780a10a2204440a880d1013207e4016403b826600ea01fc107255e01aa01dc03f023e02940bb8101007601a2052c013014a00fc08f807701520d8405a8029102902d61b0806103f202d497e88cd0fb229a441c94ed048a085c3dd81bb026a0c0c0c040b581be00b407d407f81520d8426a8237015e001c09d815300fe0ca41a58341068e1d6c07380ed15b62bb457f821704f21b8c35a882706d102a6064806b01ee4a240b2407f80fe0d840b687f90fee44bc80592b501f64bf403e407f80fe01aa03bc237015e01d64228135030223ec00090e2807f0294009815b046e02bc08f843500b602a499a803f0a5201dc0be847700e901de06b816480eb140c11b817d108a11d40a9829b0696006c14e8039878200e200dc4a7086a10241fa85f1003500fe02d9335046e02bc01f8075248e01dc08f80b5028e411404781f901ae0d8457d8157161a2b541c4831b09d606aa05ac17d08ee02d203ad33500b608dc05780f3023e01d48b780b5028e40f404781f901c20d8457d8b0d15aa0e2418d86e90355038607b88cd013d02d6296884502a60d2c055c21315bd01d611b80af00ea02ac0a3903d011e02d406b8ab1163204f436380f081af03dca58809e816b054c1a58341059d02ae29688451582054c1a5834115be08f457c40a5814a02ac0a892af02b102ae0098237015e12ec08f83f101421444088809903f24292052c013046e02bc25d9335023e028428880a387420542050c15507e2004c0038aad0a761d9402c876507e2055455687a30f3a1ea43c88ab3156a2aa455b868906b20d4c38540979a6601ba04ad20302b1023e11b814702d22c62040c1f9084d004e00981330101004e01e80130102407c08b40718dfe1b1c0d0406798c6000a009c01300850126208933518b5004e009804900ce04ac09680f90146410c038817b030201bc21480530236058a033c0490026019c0bb81010146410c038817b0302056408d820701b9019e024808100a201c408d81810a3a019c06d408787ea17c42f7919d07690206009800480ff) (q (ReplayFast.packedGroup 5 0x140158171003e012c014812d001601f42148113046a05aa005c0250012000c0008005005602b4014812d003e05e400e96150b1203f40b286ff0a36049c0c0873906b62bf2002c0030012009400a8005005e460c3e8801b0096008c0008bdf0c9a10d4016804d001600642508184805b00dc06080890faa1f5c3e5902f00c651e4894827d00d5006e014803700462f7c3268435030601bc026936f0033011c00c946d0ad2021a005c429072220ac2ec946c800700240018061001602b40028037005200b400d80bb0242027c0fc86ff29dd006e0a3801b026e01c4764402d806e012c000814d006602ec09080f1005a45c2019c0370096000400d8137017a0224016c7d50fae1f2c8178021832a0672008c6ff0a3659fa005c00300520014017800b006e036c01e80890fae40bca3c80408017000c0048001029a00a418a86f901b600f40f995e112fa1f5c817912880070004001800b005600c40b8800d9a66024a005c00300120004014800d0016024c03283910852044c06284a10022015c17f9478802310a41c8864f0a625744a15400b80120004005802f00220604010802d0a36033a016c06b01960322010c0cd02321c040fd85e105b62c9a008c127000100360148003000201f40968429022605ac0a7819c8017029c039809b0419000e01280010016000c0158031015a07e40e8818b1caa2ae2001c001004a481c001400b817e05c2004c15b0012002c00680210b3600440168007013203d40ba8173085207e48b8897d15221f643e880ef01d2086410b84ff10a220a49ac88a105cd00c60158054805b00040158102801b002c0048025000210cc0158021001a0f3c8e5805d078a1a0c8d5854d005a03d4081811503f245c43ec84ff239a0114083402d80ba46ac2a691cb0d0610cc1e783c52c2a11ac2c4800d000200ac216804303f2000c8b88a910fa20844431819b0c86192c39f92dd0a1e0c9a010c001001200ac005801101ea02cc00d8102802310b4004800b03be010a005c0090002044400f802b02e2012c00590350259002e0bc8111004a002c010807d05d20c22005c009000200ac05681710022007a004c005000208dc5ef80250012166c0c3822d001605d40b981f30132213c081400b97be061c0058015800208b400140098012013a005d5e10fa22144a4f808a801300b4282849d000a00240d28181009600dc0618014801300b40128009005e1784018814900160302018c505093a328c045402f82260002004c0010006029c004402d807a00a60948000804f1bfc28d91bc804b01440138005004a056c03080ad0002010c10481f31302077c9bf9505085a) (ReplayFast.packedGroup 3 0x1c01a800f000204940ad8009004a000c002800b0052003401b8013005e005400881f922e21f643e887d50fae13fc42887cb205e005c00c94790149006606080c90852451c0134017a2e21f5c81787d50f961f4442880370096000432580170042030200bc0010a6250aa008c43517be04bc03680110112192c3e8804d0031005604b81368027002c0128009000600140008029001a00dc02583cf0b12017c0898013007a00448b887d90faa1f5c27f87cb205e00840fc8014802302f40088ec8802b0d3406440138c961d4400991ae801b0004015803100ca00341e78897002e034c0ce400b8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35598 : (runProg 6 (evenMask 217) (s35598,get4 s35598 0) p35598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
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
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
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
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h56 h71 h74 h78 h82 h85 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s35598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3508,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1137,(R Z4498 u56 56),Z1137,Z1137⟩,⟨(R u101 Z1898 101),Z6080,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7311 u18 18) u82 82),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z193,Z3749,Z193,Z193⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4700,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,Z6496,Z2222,Z2222⟩,⟨(R u121 Z2943 121),Z7451,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z634,(R Z3994 u8 8),Z634,Z634⟩,⟨(R Z1524 u14 14),(R (R Z4861 u8 8) u36 36),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2434,Z6790,Z2434,Z2434⟩,⟨Z3173,(R (R (R Z7543 u18 18) u82 82) u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u78 Z816 78),Z4246,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1652,(R Z5648 u56 56),Z1652,Z1652⟩,⟨Z2616,(R (R Z6949 u18 18) u82 82),Z2616,Z2616⟩,⟨(R Z3290 u56 56),(R Z7743 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3568,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z4544,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u37 Z1961 37),Z6314,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2819,Z7356,Z2819,Z2819⟩⟩,⟨⟨Z390,Z3789,Z390,Z390⟩,⟨(R u91 Z1387 91),(R Z4769 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),Z6579,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),Z7476,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4023 u8 8),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1544,Z4957,Z1544,Z1544⟩,⟨Z2450,Z6826,Z2450,Z2450⟩,⟨Z3196,(R (R Z7565 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u27 Z954 27),Z4312,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1732,(R Z5828 u56 56),Z1732,Z1732⟩,⟨Z2656,Z6980,Z2656,Z2656⟩,⟨Z3306,Z7768,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4592,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6365 u18 18) u82 82),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2857,Z7386,Z2857,Z2857⟩⟩,⟨⟨(R u78 (R u74 Z496 74) 78),Z3839,(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨(R u27 Z1403 27),(R Z4792 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2351 u14 14) u38 38),Z6664,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7507 u18 18) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u7 Z729 7),Z4068,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u91 Z1585 91),(R Z5342 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2511,Z6870,Z2511,Z2511⟩,⟨Z3219,Z7658,Z3219,Z3219⟩⟩,⟨⟨Z1022,Z4368,Z1022,Z1022⟩,⟨Z1799,Z5966,Z1799,Z1799⟩,⟨Z2686,Z7003,Z2686,Z2686⟩,⟨Z3337,(R Z7805 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨Z1243,Z4656,Z1243,Z1243⟩,⟨Z2160,(R (R Z6388 u18 18) u82 82),Z2160,Z2160⟩,⟨(R Z2911 u104 104),(R Z7426 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u91 Z558 91),Z3882,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1494 u85 85),(R Z4820 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2401,Z6729,Z2401,Z2401⟩,⟨(R u57 Z3117 57),(R (R Z7525 u18 18) u82 82),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z784,Z4196,Z784,Z784⟩,⟨Z1626,(R Z5495 u56 56),Z1626,Z1626⟩,⟨Z2570,Z6926,Z2570,Z2570⟩,⟨Z3260,Z7688,Z3260,Z3260⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z4432 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6047 u18 18) u82 82),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7027,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3385,Z7838,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3515,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4508,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1903 101),(R (R Z6238 u18 18) u82 82),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2786,(R (R Z7316 u18 18) u82 82),Z2786,Z2786⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z3754,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R Z1330 u10 10),(R Z4712 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2229 44),(R Z6538 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2947 57),Z7456,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R Z4002 u8 8),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1530,(R (R Z4879 u8 8) u56 56),Z1530,Z1530⟩,⟨Z2438,(R (R Z6795 u18 18) u82 82),Z2438,Z2438⟩,⟨Z3180,(R (R Z7553 u18 18) u82 82),Z3180,Z3180⟩⟩,⟨⟨Z820,Z4260,Z820,Z820⟩,⟨Z1656,(R Z5734 u56 56),Z1656,Z1656⟩,⟨Z2626,(R (R Z6954 u18 18) u82 82),Z2626,Z2626⟩,⟨Z3294,(R Z7747 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1183,Z4552,Z1183,Z1183⟩,⟨(R u37 (R u7 Z1971 7) 37),Z6348,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R Z2829 u56 56),(R Z7362 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z400 u71 71),Z3811,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u91 Z1391 91),(R Z4773 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2307 101),(R Z6605 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2979 121),Z7481,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 (R u74 Z710 74) 78),(R (R Z4034 u8 8) u56 56),(R u78 (R u74 Z710 74) 78),(R u78 (R u74 Z710 74) 78)⟩,⟨Z1553,Z4964,Z1553,Z1553⟩,⟨(R u44 Z2454 44),(R Z6840 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3200,Z7643,Z3200,Z3200⟩⟩,⟨⟨(R u91 Z979 91),Z4324,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1737 u38 38),(R Z5848 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2674,Z6986,Z2674,Z2674⟩,⟨Z3310,(R Z7774 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z1230,(R Z4608 u56 56),Z1230,Z1230⟩,⟨(R u57 Z2076 57),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2889,(R (R Z7400 u18 18) u82 82),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z501 74),Z3859,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1423 91),(R Z4800 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u78 Z2362 78),Z6698,(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u44 Z3072 44),(R (R Z7511 u18 18) u82 82),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u7 Z739 7),(R Z4084 u36 36),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1592 91),(R Z5379 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),Z6876,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3236,(R Z7664 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z1034,Z4392,Z1034,Z1034⟩,⟨Z1814,(R (R Z5976 u18 18) u82 82),Z1814,Z1814⟩,⟨Z2690,Z7008,Z2690,Z2690⟩,⟨Z3352,(R Z7809 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3689,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1247,Z4662,Z1247,Z1247⟩,⟨(R Z2164 u108 108),(R (R Z6393 u18 18) u82 82),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2929 57),Z7432,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u44 Z574 44),Z3888,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1499 u85 85),(R Z4824 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2411,(R Z6771 u104 104),Z2411,Z2411⟩,⟨(R u121 Z3137 121),(R (R Z7529 u18 18) u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4210,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1631,(R Z5532 u36 36),Z1631,Z1631⟩,⟨Z2581,Z6931,Z2581,Z2581⟩,⟨Z3267,Z7696,Z3267,Z3267⟩⟩,⟨⟨(R u21 Z1097 21),Z4452,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1883 37),Z6058,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2729 101),Z7032,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3437,Z7842,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3525,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1148,Z4524,Z1148,Z1148⟩,⟨(R u101 Z1938 101),Z6258,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2797,Z7333,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z287 78),Z3767,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u91 Z1378 91),Z4722,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2236 44),Z6554,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2951 57),(R Z7462 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z670,(R Z4008 u8 8),Z670,Z670⟩,⟨(R u78 Z1536 78),(R Z4887 u8 8),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u44 Z2442 44),(R (R Z6800 u18 18) u82 82),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3184,(R (R Z7557 u18 18) u82 82),Z3184,Z3184⟩⟩,⟨⟨Z828,Z4280,Z828,Z828⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5770 u36 36) u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2641,(R (R Z6958 u18 18) u82 82),Z2641,Z2641⟩,⟨Z3298,Z7757,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4564 u36 36),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z1995 101),(R (R Z6356 u18 18) u82 82),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2837,(R Z7372 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3817,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u27 Z1395 27),(R (R Z4780 u8 8) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),(R Z6609 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2998,Z7486,Z2998,Z2998⟩⟩,⟨⟨(R u78 (R u74 Z714 74) 78),(R Z4040 u8 8),(R u78 (R u74 Z714 74) 78),(R u78 (R u74 Z714 74) 78)⟩,⟨(R u27 Z1560 27),(R Z5038 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2471,(R Z6848 u104 104),Z2471,Z2471⟩,⟨Z3204,Z7648,Z3204,Z3204⟩⟩,⟨⟨Z989,Z4340,Z989,Z989⟩,⟨Z1761,(R Z5863 u56 56),Z1761,Z1761⟩,⟨Z2678,(R Z6993 u104 104),Z2678,Z2678⟩,⟨Z3314,Z7785,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3642,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1234,Z4624,Z1234,Z1234⟩,⟨(R u121 Z2106 121),(R (R Z6379 u18 18) u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2896,(R (R Z7405 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u27 Z518 27),Z3866,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),(R Z4805 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u78 Z2374 78),(R (R Z6717 u18 18) u82 82),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R Z3099 u108 108),(R (R Z7516 u18 18) u82 82),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z766,Z4096,Z766,Z766⟩,⟨Z1606,(R Z5412 u56 56),Z1606,Z1606⟩,⟨Z2553,Z6882,Z2553,Z2553⟩,⟨Z3245,Z7674,Z3245,Z3245⟩⟩,⟨⟨(R Z1038 u82 82),(R Z4406 u56 56),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1848,Z6006,Z1848,Z1848⟩,⟨Z2695,(R Z7013 u104 104),Z2695,Z2695⟩,⟨Z3372,(R Z7813 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z185,Z3694,Z185,Z185⟩,⟨Z1251,Z4670,Z1251,Z1251⟩,⟨Z2185,Z6454,Z2185,Z2185⟩,⟨(R u121 Z2933 121),Z7438,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z586 u10 10),(R Z3976 u8 8),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1504,(R Z4842 u8 8),Z1504,Z1504⟩,⟨Z2418,Z6777,Z2418,Z2418⟩,⟨(R u121 Z3144 121),(R (R Z7534 u18 18) u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u78 Z804 78),Z4222,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1642,(R (R Z5547 u36 36) u56 56),Z1642,Z1642⟩,⟨(R Z2590 u82 82),Z6936,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3274,(R Z7733 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u21 Z1104 21),Z4468,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1890 101),Z6065,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2740 101),Z7036,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1156 7),Z4536,(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R Z1957 u104 104),(R (R Z6293 u18 18) u82 82),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2803,Z7340,Z2803,Z2803⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3780,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1382 91),Z4732,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6569 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2955 57),(R Z7466 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4016 u8 8),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u78 Z1540 78),(R (R Z4898 u8 8) u56 56),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u44 Z2446 44),(R (R Z6804 u18 18) u82 82),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3192,(R (R Z7561 u18 18) u82 82),Z3192,Z3192⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4296,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5780 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2646,Z6976,Z2646,Z2646⟩,⟨Z3302,Z7764,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3603,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1202,(R Z4580 u36 36),Z1202,Z1202⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6361 u18 18) u82 82),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2853,(R Z7376 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3824,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1399 27),(R Z4784 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2325,(R Z6628 u104 104),Z2325,Z2325⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7502 u18 18) u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4048 u8 8),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u27 Z1571 27),Z5261,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2485 u104 104),(R Z6859 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3208,(R Z7652 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z1012 u18 18),(R Z4354 u56 56),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R Z1786 u36 36),Z5953,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2682,Z6998,Z2682,Z2682⟩,⟨Z3321,Z7794,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1239,Z4640,Z1239,Z1239⟩,⟨(R u44 Z2128 44),(R (R Z6383 u18 18) u82 82),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2907,(R (R Z7409 u18 18) u82 82),Z2907,Z2907⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 Z1449 21),(R Z4813 u8 8),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2389,Z6725,Z2389,Z2389⟩,⟨(R Z3103 u108 108),(R (R Z7520 u18 18) u82 82),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z774 u71 71),Z4112,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1620,(R Z5477 u56 56),Z1620,Z1620⟩,⟨(R Z2564 u18 18),Z6921,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3253,Z7680,Z3253,Z3253⟩⟩,⟨⟨(R u21 Z1051 21),Z4420,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6028,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2700,Z7023,Z2700,Z2700⟩,⟨Z3378,(R Z7817 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z189,Z3743,Z189,Z189⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4684,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2217 u108 108),Z6489,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2939 121),Z7447,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z605 74),(R Z3988 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1511,(R Z4852 u8 8),Z1511,Z1511⟩,⟨Z2430,(R Z6785 u104 104),Z2430,Z2430⟩,⟨Z3158,(R (R Z7538 u18 18) u82 82),Z3158,Z3158⟩⟩,⟨⟨Z811,Z4236,Z811,Z811⟩,⟨Z1648,(R Z5582 u56 56),Z1648,Z1648⟩,⟨Z2594,Z6944,Z2594,Z2594⟩,⟨Z3283,Z7738,Z3283,Z3283⟩⟩,⟨⟨Z1111,Z4478,Z1111,Z1111⟩,⟨(R u101 Z1894 101),(R Z6072 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2762,Z7304,Z2762,Z2762⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3509,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1141,(R Z4500 u56 56),Z1141,Z1141⟩,⟨(R u101 Z1899 101),Z6082,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2778 u38 38),(R (R (R Z7312 u18 18) u82 82) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3750,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4704,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2224 44),Z6497,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2944 121),Z7452,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R Z3996 u8 8),(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R Z1526 u14 14),(R (R (R Z4864 u8 8) u36 36) u56 56),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2435,Z6791,Z2435,Z2435⟩,⟨Z3174,(R (R (R Z7544 u18 18) u82 82) u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u78 Z817 78),Z4250,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1653,(R Z5659 u56 56),Z1653,Z1653⟩,⟨Z2618,(R (R Z6950 u18 18) u82 82),Z2618,Z2618⟩,⟨Z3291,(R Z7744 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1167 7),Z4546,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6325,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2821,Z7357,Z2821,Z2821⟩⟩,⟨⟨Z391,Z3792,Z391,Z391⟩,⟨(R u91 Z1388 91),(R Z4770 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),Z6582,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2976 121),Z7477,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4024 u8 8),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u78 Z1545 78),Z4960,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2451,Z6833,Z2451,Z2451⟩,⟨Z3197,(R (R Z7566 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z967 91),Z4314,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5829,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2662,Z6981,Z2662,Z2662⟩,⟨Z3307,(R Z7770 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3619,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4596,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6366 u18 18) u82 82),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2858,Z7387,Z2858,Z2858⟩⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z3841,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨(R u27 Z1404 27),(R (R Z4795 u8 8) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2353 u14 14) u38 38),Z6670,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3052,(R (R Z7508 u18 18) u82 82),Z3052,Z3052⟩⟩,⟨⟨(R u7 Z733 7),Z4072,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u91 Z1586 91),(R Z5375 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),Z6871,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3232,(R Z7661 u104 104),Z3232,Z3232⟩⟩,⟨⟨Z1025,Z4376,Z1025,Z1025⟩,⟨Z1811,Z5968,Z1811,Z1811⟩,⟨Z2687,Z7004,Z2687,Z2687⟩,⟨Z3339,(R Z7806 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3666,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1244,(R Z4658 u56 56),Z1244,Z1244⟩,⟨(R u74 Z2161 74),(R (R Z6389 u18 18) u82 82),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2915 57),Z7428,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,⟨(R Z1495 u85 85),(R Z4821 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2403,Z6730,Z2403,Z2403⟩,⟨(R u57 Z3118 57),(R (R Z7526 u18 18) u82 82),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z787,Z4198,Z787,Z787⟩,⟨Z1627,(R Z5503 u56 56),Z1627,Z1627⟩,⟨Z2573,Z6927,Z2573,Z2573⟩,⟨Z3262,Z7691,Z3262,Z3262⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4442,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z6053,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2712 37),Z7028,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3386,Z7839,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3517,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1145 u85 85),Z4512,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1904 101),(R (R Z6240 u18 18) u82 82),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2790,(R (R Z7317 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3756,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4714 u56 56),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 Z2230 44),Z6546,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2948 57),Z7458,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4004 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u78 Z1532 78),(R Z4883 u8 8),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2439,(R (R Z6796 u18 18) u82 82),Z2439,Z2439⟩,⟨Z3181,(R (R Z7554 u18 18) u82 82),Z3181,Z3181⟩⟩,⟨⟨Z821,Z4268,Z821,Z821⟩,⟨Z1657,(R Z5747 u56 56),Z1657,Z1657⟩,⟨Z2630,(R (R Z6955 u18 18) u82 82),Z2630,Z2630⟩,⟨Z3295,Z7754,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4556 u36 36),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z1972 37),(R (R Z6353 u18 18) u82 82),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2830 u56 56),Z7367,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3813,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1392 91),(R (R Z4774 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),(R Z6606 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2980 121),Z7482,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z711 78),(R (R Z4035 u8 8) u56 56),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u27 Z1554 27),Z4988,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2455,Z6844,Z2455,Z2455⟩,⟨Z3201,(R Z7644 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z980 91),Z4328,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1752,(R Z5849 u56 56),Z1752,Z1752⟩,⟨Z2675,Z6989,Z2675,Z2675⟩,⟨Z3311,(R Z7775 u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1231,Z4612,Z1231,Z1231⟩,⟨(R u121 Z2093 121),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2890,(R (R Z7401 u18 18) u82 82),Z2890,Z2890⟩⟩,⟨⟨(R u78 (R u74 Z504 74) 78),Z3860,(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,⟨(R u91 Z1424 91),(R Z4801 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,Z6700,Z2367,Z2367⟩,⟨Z3074,(R (R Z7512 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨Z747,Z4088,Z747,Z747⟩,⟨(R u91 Z1596 91),(R Z5399 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,Z6877,Z2537,Z2537⟩,⟨Z3237,(R Z7665 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z1035,Z4396,Z1035,Z1035⟩,⟨Z1815,Z5986,Z1815,Z1815⟩,⟨Z2691,(R Z7010 u104 104),Z2691,Z2691⟩,⟨Z3353,(R Z7810 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z174,Z3690,Z174,Z174⟩,⟨Z1248,Z4664,Z1248,Z1248⟩,⟨Z2170,(R (R Z6394 u18 18) u82 82),Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z7433,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 Z583 44),Z3890,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1500,(R (R Z4828 u8 8) u36 36),Z1500,Z1500⟩,⟨Z2414,Z6773,Z2414,Z2414⟩,⟨(R u121 Z3138 121),(R (R Z7530 u18 18) u82 82),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z4214 u36 36),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1635,(R Z5538 u56 56),Z1635,Z1635⟩,⟨Z2584,(R (R Z6932 u18 18) u82 82),Z2584,Z2584⟩,⟨Z3268,Z7699,Z3268,Z3268⟩⟩,⟨⟨(R u21 Z1098 21),(R Z4456 u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1885 37),Z6061,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),Z7033,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3441,Z7846,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4526,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u101 Z1939 101),(R Z6264 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2800,Z7334,Z2800,Z2800⟩⟩,⟨⟨Z296,Z3775,Z296,Z296⟩,⟨(R u91 Z1379 91),Z4724,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2239 44),Z6556,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2952 57),(R Z7463 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 (R u74 Z698 74) 78),(R (R Z4010 u8 8) u36 36),(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨Z1537,(R Z4888 u8 8),Z1537,Z1537⟩,⟨Z2443,(R (R Z6801 u18 18) u82 82),Z2443,Z2443⟩,⟨Z3186,(R (R Z7558 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4284,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5772 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2642,Z6972,Z2642,Z2642⟩,⟨Z3299,Z7758,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1199 u71 71),(R Z4568 u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z1996 101),(R (R Z6357 u18 18) u82 82),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2839,(R Z7373 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R Z405 u104 104),Z3818,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u27 Z1396 27),(R Z4781 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),(R Z6611 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7487,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u78 (R u74 Z715 74) 78),(R Z4042 u8 8),(R u78 (R u74 Z715 74) 78),(R u78 (R u74 Z715 74) 78)⟩,⟨(R u27 Z1565 27),(R Z5212 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2477,Z6855,Z2477,Z2477⟩,⟨Z3205,Z7649,Z3205,Z3205⟩⟩,⟨⟨Z1007,Z4344,Z1007,Z1007⟩,⟨Z1762,(R Z5869 u56 56),Z1762,Z1762⟩,⟨Z2679,Z6995,Z2679,Z2679⟩,⟨Z3315,Z7786,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3644,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z4628,Z1235,Z1235⟩,⟨Z2112,(R (R Z6380 u18 18) u82 82),Z2112,Z2112⟩,⟨Z2898,(R (R Z7406 u18 18) u82 82),Z2898,Z2898⟩⟩,⟨⟨(R u27 Z522 27),Z3868,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),(R Z4806 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z6720,Z2376,Z2376⟩,⟨Z3100,(R (R Z7517 u18 18) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R Z771 u71 71),Z4100,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1614,(R Z5427 u56 56),Z1614,Z1614⟩,⟨Z2558,Z6883,Z2558,Z2558⟩,⟨Z3246,Z7675,Z3246,Z3246⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4408 u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1854,Z6007,Z1854,Z1854⟩,⟨Z2696,(R Z7014 u104 104),Z2696,Z2696⟩,⟨Z3373,(R Z7814 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z186,Z3696,Z186,Z186⟩,⟨Z1252,Z4672,Z1252,Z1252⟩,⟨Z2188,Z6456,Z2188,Z2188⟩,⟨(R u121 Z2934 121),Z7441,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z3982 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1505,(R (R Z4845 u8 8) u56 56),Z1505,Z1505⟩,⟨Z2420,Z6778,Z2420,Z2420⟩,⟨(R u121 Z3149 121),(R (R Z7535 u18 18) u82 82),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u78 Z805 78),Z4224,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1643,(R Z5562 u56 56),Z1643,Z1643⟩,⟨(R Z2591 u82 82),Z6940,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3276,Z7735,Z3276,Z3276⟩⟩,⟨⟨(R u21 Z1105 21),Z4470,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1891 101),Z6066,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2753,(R (R Z7293 u18 18) u82 82),Z2753,Z2753⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1158 7),(R Z4538 u56 56),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨Z1958,(R (R Z6294 u18 18) u82 82),Z1958,Z1958⟩,⟨Z2804,Z7341,Z2804,Z2804⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3783,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1383 91),(R Z4743 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,(R Z6571 u104 104),Z2276,Z2276⟩,⟨(R u57 Z2956 57),(R Z7467 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 (R u74 Z702 74) 78),(R Z4018 u8 8),(R u78 (R u74 Z702 74) 78),(R u78 (R u74 Z702 74) 78)⟩,⟨Z1541,(R (R Z4899 u8 8) u56 56),Z1541,Z1541⟩,⟨(R u44 Z2447 44),(R (R Z6805 u18 18) u82 82),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3193,(R (R Z7562 u18 18) u82 82),Z3193,Z3193⟩⟩,⟨⟨Z936,(R Z4300 u56 56),Z936,Z936⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5783 u36 36) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2647,Z6977,Z2647,Z2647⟩,⟨Z3303,Z7765,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,(R Z4582 u36 36),Z1203,Z1203⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6362 u18 18) u82 82),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2854,Z7383,Z2854,Z2854⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3830,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1400 27),(R Z4785 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,Z6654,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7503 u18 18) u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z724,Z4054,Z724,Z724⟩,⟨(R u27 Z1572 27),(R Z5294 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6860 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3209,Z7654,Z3209,Z3209⟩⟩,⟨⟨(R Z1013 u18 18),(R Z4356 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1787 u36 36),Z5954,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2683,Z6999,Z2683,Z2683⟩,⟨Z3322,Z7795,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1240,Z4644,Z1240,Z1240⟩,⟨Z2148,(R (R Z6385 u18 18) u82 82),Z2148,Z2148⟩,⟨(R Z2908 u104 104),(R (R Z7410 u18 18) u82 82),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u91 Z548 91),Z3879,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u21 Z1455 21),(R Z4815 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2392,Z6726,Z2392,Z2392⟩,⟨Z3105,(R (R Z7521 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R Z776 u71 71),Z4114,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1621,Z5478,Z1621,Z1621⟩,⟨(R Z2565 u18 18),Z6922,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3257,Z7681,Z3257,Z3257⟩⟩,⟨⟨(R u21 Z1057 21),Z4422,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z1867 u104 104),Z6038,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u37 Z2703 37),Z7024,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3380,Z7833,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z190,Z3745,Z190,Z190⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4688,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2219 u108 108),Z6491,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2940 121),Z7448,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z608,(R Z3990 u8 8),Z608,Z608⟩,⟨Z1513,(R (R Z4855 u8 8) u56 56),Z1513,Z1513⟩,⟨Z2431,Z6787,Z2431,Z2431⟩,⟨Z3160,(R (R (R Z7540 u18 18) u82 82) u104 104),Z3160,Z3160⟩⟩,⟨⟨Z813,(R Z4240 u56 56),Z813,Z813⟩,⟨Z1649,(R Z5583 u56 56),Z1649,Z1649⟩,⟨Z2600,Z6945,Z2600,Z2600⟩,⟨(R Z3285 u56 56),Z7739,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z1115,Z4486,Z1115,Z1115⟩,⟨(R u101 Z1895 101),Z6077,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2771,(R (R Z7308 u18 18) u82 82),Z2771,Z2771⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4504,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1901 101),Z6090,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7314 u18 18) u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3752,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4708,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2226 44),Z6510,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2945 121),(R Z7453 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R Z3998 u8 8),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨Z1527,(R (R Z4872 u8 8) u56 56),Z1527,Z1527⟩,⟨(R u44 Z2436 44),Z6792,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3178,(R (R (R Z7545 u18 18) u82 82) u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u78 Z818 78),Z4252,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1654,(R Z5703 u56 56),Z1654,Z1654⟩,⟨Z2621,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2621,Z2621⟩,⟨Z3292,(R Z7745 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1168 7),Z4548,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u37 Z1969 37),Z6327,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,Z7360,Z2824,Z2824⟩⟩,⟨⟨Z393,Z3799,Z393,Z393⟩,⟨(R u91 Z1389 91),(R Z4771 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2296 37),Z6598,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2977 121),Z7478,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 (R u74 Z708 74) 78),(R Z4028 u8 8),(R u78 (R u74 Z708 74) 78),(R u78 (R u74 Z708 74) 78)⟩,⟨(R u78 Z1546 78),(R Z4962 u56 56),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u44 Z2452 44),Z6836,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3198,Z7633,Z3198,Z3198⟩⟩,⟨⟨(R u91 Z971 91),Z4316,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5839 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6982,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3308,(R Z7771 u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4600,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2886,Z7389,Z2886,Z2886⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z3854,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨(R u91 Z1421 91),(R Z4796 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2354 u14 14) u38 38),Z6677,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u44 Z3066 44),(R (R Z7509 u18 18) u82 82),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u7 Z735 7),Z4078,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u91 Z1590 91),(R Z5376 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2519 121),Z6872,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3233,(R Z7662 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z1032,Z4380,Z1032,Z1032⟩,⟨Z1812,Z5972,Z1812,Z1812⟩,⟨Z2688,Z7006,Z2688,Z2688⟩,⟨Z3341,(R Z7807 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3668,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1245,(R Z4659 u56 56),Z1245,Z1245⟩,⟨(R u74 Z2162 74),(R (R Z6390 u18 18) u82 82),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2916 57),Z7429,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z565,Z3884,Z565,Z565⟩,⟨Z1496,(R (R Z4822 u8 8) u56 56),Z1496,Z1496⟩,⟨Z2404,(R (R Z6765 u18 18) u82 82),Z2404,Z2404⟩,⟨(R u121 Z3132 121),(R (R Z7527 u18 18) u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z796,Z4206,Z796,Z796⟩,⟨Z1628,(R Z5504 u56 56),Z1628,Z1628⟩,⟨Z2578,Z6929,Z2578,Z2578⟩,⟨Z3264,Z7693,Z3264,Z3264⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4444,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1880 37),Z6055,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2714 37),Z7029,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3388,Z7840,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3519,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z4516 u36 36),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1936 101),Z6250,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2792,(R (R Z7318 u18 18) u82 82),Z2792,Z2792⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z3757,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R Z1355 u82 82),(R Z4716 u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 Z2233 44),Z6550,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2949 57),Z7459,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z647 78),(R Z4006 u8 8),(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u78 Z1534 78),(R (R Z4885 u8 8) u56 56),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u44 Z2440 44),(R (R Z6797 u18 18) u82 82),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3182,(R (R Z7555 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z822,Z4272,Z822,Z822⟩,⟨Z1658,(R Z5748 u56 56),Z1658,Z1658⟩,⟨Z2632,(R (R Z6956 u18 18) u82 82),Z2632,Z2632⟩,⟨Z3296,Z7755,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1196 u85 85),(R Z4560 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R (R Z6354 u18 18) u82 82),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R Z2831 u56 56),Z7368,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3814,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1393 91),(R Z4777 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),(R Z6607 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2981 121),Z7483,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4036 u8 8) u56 56),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u27 Z1558 27),(R Z5019 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2464,Z6846,Z2464,Z2464⟩,⟨Z3202,Z7646,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z982 91),(R Z4332 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1759,(R Z5853 u56 56),Z1759,Z1759⟩,⟨Z2676,Z6990,Z2676,Z2676⟩,⟨Z3312,Z7783,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1232,Z4616,Z1232,Z1232⟩,⟨(R u121 Z2096 121),(R (R Z6377 u18 18) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2892,(R (R Z7402 u18 18) u82 82),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z509 74),Z3861,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1425 91),(R Z4802 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u78 Z2368 78),Z6715,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨Z3089,(R (R Z7513 u18 18) u82 82),Z3089,Z3089⟩⟩,⟨⟨Z754,Z4092,Z754,Z754⟩,⟨(R u91 Z1597 91),(R Z5404 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,Z6880,Z2541,Z2541⟩,⟨Z3239,(R Z7666 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R Z1036 u82 82),Z4400,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1817,Z5990,Z1817,Z1817⟩,⟨Z2692,(R Z7011 u104 104),Z2692,Z2692⟩,⟨Z3355,(R Z7811 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z177,Z3691,Z177,Z177⟩,⟨Z1249,Z4666,Z1249,Z1249⟩,⟨(R u44 Z2175 44),(R (R Z6398 u18 18) u82 82),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2931 121),Z7434,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u44 Z584 44),Z3891,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1501,(R Z4838 u8 8),Z1501,Z1501⟩,⟨Z2415,Z6774,Z2415,Z2415⟩,⟨(R u121 Z3142 121),(R (R (R Z7531 u18 18) u82 82) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4216 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1640,Z5540,Z1640,Z1640⟩,⟨Z2588,Z6934,Z2588,Z2588⟩,⟨Z3270,Z7703,Z3270,Z3270⟩⟩,⟨⟨(R u21 Z1099 21),Z4460,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6062,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2734 101),Z7034,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3443,Z7850,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3546,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1152 21),Z4528,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1940 101),Z6270,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2801,(R Z7335 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u7 Z317 7),Z3776,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1380 91),Z4726,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2242 44),Z6562,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2953 57),(R Z7464 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4012 u8 8) u36 36),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1538 78),(R (R Z4890 u8 8) u56 56),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2444,(R (R Z6802 u18 18) u82 82),Z2444,Z2444⟩,⟨Z3187,(R (R Z7559 u18 18) u82 82),Z3187,Z3187⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4288,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5774 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2644,Z6973,Z2644,Z2644⟩,⟨Z3300,Z7760,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z35,Z35⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4572 u36 36),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z1998 101),(R (R Z6358 u18 18) u82 82),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2841,(R Z7374 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z406,Z3820,Z406,Z406⟩,⟨(R u27 Z1397 27),(R Z4782 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),(R Z6618 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7488,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u78 (R u74 Z716 74) 78),(R Z4044 u8 8),(R u78 (R u74 Z716 74) 78),(R u78 (R u74 Z716 74) 78)⟩,⟨(R u27 Z1566 27),(R Z5218 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6857 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3206,Z7650,Z3206,Z3206⟩⟩,⟨⟨Z1008,Z4348,Z1008,Z1008⟩,⟨Z1763,(R Z5870 u56 56),Z1763,Z1763⟩,⟨Z2680,Z6996,Z2680,Z2680⟩,⟨Z3316,Z7788,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1236,Z4632,Z1236,Z1236⟩,⟨Z2117,(R (R Z6381 u18 18) u82 82),Z2117,Z2117⟩,⟨Z2900,(R (R Z7407 u18 18) u82 82),Z2900,Z2900⟩⟩,⟨⟨(R u27 Z531 27),Z3874,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z6721,Z2382,Z2382⟩,⟨(R Z3101 u108 108),(R (R Z7518 u18 18) u82 82),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z772 u71 71),Z4104,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1615,(R Z5450 u56 56),Z1615,Z1615⟩,⟨Z2562,(R (R Z6918 u18 18) u82 82),Z2562,Z2562⟩,⟨Z3247,Z7676,Z3247,Z3247⟩⟩,⟨⟨(R u21 Z1044 21),Z4412,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1860,Z6010,Z1860,Z1860⟩,⟨Z2698,(R Z7015 u104 104),Z2698,Z2698⟩,⟨Z3375,(R Z7815 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z187,Z3727,Z187,Z187⟩,⟨Z1253,Z4676,Z1253,Z1253⟩,⟨Z2207,(R Z6464 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2936 121),Z7444,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z596,(R Z3984 u8 8),Z596,Z596⟩,⟨Z1507,(R Z4846 u8 8),Z1507,Z1507⟩,⟨Z2427,(R (R Z6779 u18 18) u82 82),Z2427,Z2427⟩,⟨(R u121 Z3150 121),(R (R Z7536 u18 18) u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u78 Z807 78),Z4226,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1646,(R Z5568 u56 56),Z1646,Z1646⟩,⟨(R Z2592 u82 82),Z6941,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3277,Z7736,Z3277,Z3277⟩⟩,⟨⟨Z1109,Z4472,Z1109,Z1109⟩,⟨(R u101 Z1892 101),Z6068,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2758,Z7298,Z2758,Z2758⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4540 u56 56),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u37 Z1959 37),(R (R Z6295 u18 18) u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2805,Z7342,Z2805,Z2805⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3784,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1384 91),(R (R Z4747 u8 8) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),Z6577,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),Z7474,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 (R u74 Z703 74) 78),(R Z4020 u8 8),(R u78 (R u74 Z703 74) 78),(R u78 (R u74 Z703 74) 78)⟩,⟨(R u78 Z1542 78),(R (R Z4900 u8 8) u56 56),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u44 Z2448 44),(R Z6821 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3194,(R (R Z7563 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u27 Z941 27),Z4304,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5784 u36 36) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2649,Z6978,Z2649,Z2649⟩,⟨Z3304,Z7766,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1206,(R Z4584 u36 36),Z1206,Z1206⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6363 u18 18) u82 82),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2855,Z7384,Z2855,Z2855⟩⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z3833,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R u27 Z1401 27),(R Z4787 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,Z6660,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7504 u18 18) u82 82) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u7 Z726 7),Z4060,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u91 Z1580 91),Z5315,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6862 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3210,Z7655,Z3210,Z3210⟩⟩,⟨⟨Z1014,Z4360,Z1014,Z1014⟩,⟨(R Z1788 u36 36),Z5955,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,Z7000,Z2684,Z2684⟩,⟨Z3326,(R Z7803 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1241,Z4648,Z1241,Z1241⟩,⟨(R u74 Z2150 74),(R (R Z6386 u18 18) u82 82),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R Z2909 u104 104),Z7424,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u91 Z554 91),Z3880,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1467 21),(R (R Z4816 u8 8) u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2395,Z6727,Z2395,Z2395⟩,⟨(R u57 Z3106 57),(R (R Z7522 u18 18) u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z777,Z4116,Z777,Z777⟩,⟨Z1622,(R Z5484 u56 56),Z1622,Z1622⟩,⟨(R Z2567 u18 18),Z6923,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3258,Z7685,Z3258,Z3258⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4424,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1868 u108 108),(R (R Z6045 u18 18) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u37 Z2706 37),Z7025,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3382,Z7835,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z191,Z3746,Z191,Z191⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4692,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2220 u108 108),Z6492,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2941 121),Z7449,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z3991 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1515,(R Z4857 u8 8),Z1515,Z1515⟩,⟨Z2432,Z6788,Z2432,Z2432⟩,⟨Z3167,(R (R (R Z7541 u18 18) u82 82) u104 104),Z3167,Z3167⟩⟩,⟨⟨(R u78 Z814 78),Z4242,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1650,(R Z5594 u56 56),Z1650,Z1650⟩,⟨Z2606,(R (R Z6947 u18 18) u82 82),Z2606,Z2606⟩,⟨(R Z3288 u56 56),Z7740,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z1135,Z4488,Z1135,Z1135⟩,⟨(R u101 Z1896 101),Z6078,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7309 u18 18) u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3512,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4506,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1902 101),(R (R Z6237 u18 18) u82 82),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2781,(R (R Z7315 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨Z247,Z3753,Z247,Z247⟩,⟨Z1307,(R Z4710 u56 56),Z1307,Z1307⟩,⟨(R u44 Z2227 44),Z6536,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2946,Z7455,Z2946,Z2946⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),(R Z4000 u8 8),(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u78 Z1529 78),(R Z4876 u8 8),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2437,(R (R Z6794 u18 18) u82 82),Z2437,Z2437⟩,⟨Z3179,(R (R Z7552 u18 18) u82 82),Z3179,Z3179⟩⟩,⟨⟨(R u78 Z819 78),Z4256,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1655,Z5725,Z1655,Z1655⟩,⟨Z2623,(R (R Z6953 u18 18) u82 82),Z2623,Z2623⟩,⟨Z3293,(R Z7746 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,Z4550,Z1181,Z1181⟩,⟨(R u37 Z1970 37),Z6344,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2827 u56 56),Z7361,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z396,Z3810,Z396,Z396⟩,⟨(R u91 Z1390 91),(R Z4772 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),Z6600,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2978 121),Z7480,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 (R u74 Z709 74) 78),(R Z4032 u8 8),(R u78 (R u74 Z709 74) 78),(R u78 (R u74 Z709 74) 78)⟩,⟨Z1548,Z4963,Z1548,Z1548⟩,⟨(R u44 Z2453 44),Z6837,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3199,Z7642,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z977 91),Z4320,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5847 u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6983,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3309,(R Z7773 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3632,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1228,Z4604,Z1228,Z1228⟩,⟨(R u57 Z2070 57),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2887,(R (R Z7399 u18 18) u82 82),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z500 74),Z3858,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1422 91),(R Z4799 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2355 u14 14) u38 38),Z6678,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u44 Z3069 44),(R (R Z7510 u18 18) u82 82),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u7 Z738 7),Z4080,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u91 Z1591 91),(R Z5377 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2523 121),Z6873,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3234,(R Z7663 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z1033,(R Z4384 u36 36),Z1033,Z1033⟩,⟨Z1813,(R (R Z5974 u18 18) u82 82),Z1813,Z1813⟩,⟨Z2689,Z7007,Z2689,Z2689⟩,⟨Z3351,(R Z7808 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3670,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1246,(R Z4660 u56 56),Z1246,Z1246⟩,⟨(R u74 Z2163 74),(R (R Z6391 u18 18) u82 82),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2923 57),Z7431,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u44 Z572 44),Z3886,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1498 u85 85),(R Z4823 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2406,Z6768,Z2406,Z2406⟩,⟨(R u121 Z3136 121),(R (R Z7528 u18 18) u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4208,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1629,Z5529,Z1629,Z1629⟩,⟨Z2579,Z6930,Z2579,Z2579⟩,⟨Z3265,Z7694,Z3265,Z3265⟩⟩,⟨⟨Z1095,Z4448,Z1095,Z1095⟩,⟨(R u37 Z1882 37),Z6056,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7030,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3390,Z7841,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1147 u82 82),Z4520,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1937 101),Z6254,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2794,(R (R Z7319 u18 18) u82 82),Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z3763,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨(R u27 Z1377 27),(R Z4720 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2235 44),Z6552,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2950 57),Z7460,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z648 78),(R Z4007 u8 8),(R u78 Z648 78),(R u78 Z648 78)⟩,⟨Z1535,(R Z4886 u8 8),Z1535,Z1535⟩,⟨(R u44 Z2441 44),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3183,(R (R Z7556 u18 18) u82 82),Z3183,Z3183⟩⟩,⟨⟨Z823,(R Z4276 u36 36),Z823,Z823⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5749 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2639,(R (R Z6957 u18 18) u82 82),Z2639,Z2639⟩,⟨Z3297,Z7756,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4562 u36 36),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R (R Z6355 u18 18) u82 82),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2836,(R Z7371 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3816,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1394,(R Z4778 u8 8),Z1394,Z1394⟩,⟨(R u101 Z2313 101),(R Z6608 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2982 121),Z7485,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4038 u8 8),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u27 Z1559 27),Z5029,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2465,Z6847,Z2465,Z2465⟩,⟨Z3203,Z7647,Z3203,Z3203⟩⟩,⟨⟨Z985,Z4336,Z985,Z985⟩,⟨Z1760,(R Z5857 u56 56),Z1760,Z1760⟩,⟨Z2677,Z6992,Z2677,Z2677⟩,⟨Z3313,Z7784,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3641,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1233,Z4620,Z1233,Z1233⟩,⟨(R u121 Z2102 121),(R (R Z6378 u18 18) u82 82),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2894,(R (R (R Z7403 u18 18) u82 82) u104 104),Z2894,Z2894⟩⟩,⟨⟨Z512,Z3862,Z512,Z512⟩,⟨(R u91 Z1426 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u78 Z2371 78),Z6716,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨Z3096,(R (R (R Z7514 u18 18) u82 82) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z760,Z4094,Z760,Z760⟩,⟨(R u91 Z1598 91),(R Z5408 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2547,Z6881,Z2547,Z2547⟩,⟨Z3240,Z7673,Z3240,Z3240⟩⟩,⟨⟨(R Z1037 u82 82),Z4404,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1847,Z6005,Z1847,Z1847⟩,⟨Z2693,(R Z7012 u104 104),Z2693,Z2693⟩,⟨Z3359,(R Z7812 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z180,Z3692,Z180,Z180⟩,⟨Z1250,Z4668,Z1250,Z1250⟩,⟨(R u44 Z2177 44),(R (R Z6400 u18 18) u82 82),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2932 121),Z7435,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z3974 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1502,(R (R Z4839 u8 8) u36 36),Z1502,Z1502⟩,⟨Z2416,Z6776,Z2416,Z2416⟩,⟨(R u121 Z3143 121),(R (R Z7533 u18 18) u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4218,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1641,Z5541,Z1641,Z1641⟩,⟨(R Z2589 u82 82),Z6935,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3271,Z7720,Z3271,Z3271⟩⟩,⟨⟨(R u21 Z1103 21),Z4464,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1889 101),Z6063,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2738 101),Z7035,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1154 7),Z4532,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u101 Z1941 101),Z6282,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2802,Z7338,Z2802,Z2802⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3778,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1381 91),Z4728,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6564,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2954 57),(R Z7465 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4014 u8 8),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1539,(R Z4892 u8 8),Z1539,Z1539⟩,⟨Z2445,(R (R Z6803 u18 18) u82 82),Z2445,Z2445⟩,⟨Z3188,(R (R Z7560 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z872 65),Z4292,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5776 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2645,(R Z6974 u104 104),Z2645,Z2645⟩,⟨Z3301,Z7761,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,(R (R Z4576 u36 36) u56 56),Z1201,Z1201⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z6359 u18 18) u82 82),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2850,(R Z7375 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3823,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1398 27),(R Z4783 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),(R Z6622 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7501 u18 18) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4046 u8 8),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u27 Z1570 27),(R Z5248 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6858 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3207,Z7651,Z3207,Z3207⟩⟩,⟨⟨(R Z1011 u18 18),Z4352,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1765,(R Z5871 u56 56),Z1765,Z1765⟩,⟨Z2681,Z6997,Z2681,Z2681⟩,⟨Z3317,Z7789,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1237,(R Z4636 u56 56),Z1237,Z1237⟩,⟨Z2122,(R (R Z6382 u18 18) u82 82),Z2122,Z2122⟩,⟨Z2903,(R (R Z7408 u18 18) u82 82),Z2903,Z2903⟩⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1430 91),(R Z4811 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2388,(R Z6723 u104 104),Z2388,Z2388⟩,⟨(R Z3102 u108 108),(R (R Z7519 u18 18) u82 82),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z773,(R Z4108 u56 56),Z773,Z773⟩,⟨Z1618,(R (R Z5469 u36 36) u56 56),Z1618,Z1618⟩,⟨(R Z2563 u18 18),Z6920,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3251,Z7677,Z3251,Z3251⟩⟩,⟨⟨(R u21 Z1046 21),Z4416,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6026,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2699,Z7022,Z2699,Z2699⟩,⟨Z3376,(R Z7816 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z188,Z3742,Z188,Z188⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4680 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,Z6484,Z2214,Z2214⟩,⟨(R u121 Z2938 121),(R Z7445 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z602 74),(R Z3986 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1509,(R (R Z4849 u8 8) u36 36),Z1509,Z1509⟩,⟨Z2429,Z6782,Z2429,Z2429⟩,⟨Z3155,(R (R Z7537 u18 18) u82 82),Z3155,Z3155⟩⟩,⟨⟨Z809,Z4228,Z809,Z809⟩,⟨Z1647,Z5569,Z1647,Z1647⟩,⟨(R Z2593 u82 82),Z6943,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3280,Z7737,Z3280,Z3280⟩⟩,⟨⟨Z1110,(R Z4476 u36 36),Z1110,Z1110⟩,⟨(R u101 Z1893 101),(R Z6070 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2760,(R Z7299 u104 104),Z2760,Z2760⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z4542,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u37 Z1960 37),(R (R Z6296 u18 18) u82 82),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,(R Z7354 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3786,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u91 Z1385 91),(R Z4768 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2284 37),Z6578,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2974 121),Z7475,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 (R u74 Z704 74) 78),(R Z4022 u8 8),(R u78 (R u74 Z704 74) 78),(R u78 (R u74 Z704 74) 78)⟩,⟨(R u78 Z1543 78),Z4925,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2449,Z6823,Z2449,Z2449⟩,⟨Z3195,(R (R Z7564 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u27 Z945 27),Z4308,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,(R Z5819 u56 56),Z1712,Z1712⟩,⟨Z2651,Z6979,Z2651,Z2651⟩,⟨Z3305,Z7767,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3615,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1212,(R Z4588 u36 36),Z1212,Z1212⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6364 u18 18) u82 82),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2856,Z7385,Z2856,Z2856⟩⟩,⟨⟨(R u74 Z489 74),Z3835,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1402 27),(R (R Z4789 u8 8) u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2350 u38 38),Z6662,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7506 u18 18) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z728,Z4064,Z728,Z728⟩,⟨(R u91 Z1584 91),(R Z5323 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),Z6869,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3211,Z7657,Z3211,Z3211⟩⟩,⟨⟨Z1021,Z4364,Z1021,Z1021⟩,⟨Z1791,Z5956,Z1791,Z1791⟩,⟨Z2685,(R Z7001 u104 104),Z2685,Z2685⟩,⟨Z3327,(R Z7804 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1242,Z4652,Z1242,Z1242⟩,⟨(R u74 Z2152 74),(R (R Z6387 u18 18) u82 82),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R Z2910 u104 104),Z7425,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u91 Z557 91),Z3881,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1470,(R Z4819 u8 8),Z1470,Z1470⟩,⟨Z2398,Z6728,Z2398,Z2398⟩,⟨(R u57 Z3112 57),(R (R (R Z7523 u18 18) u82 82) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z783,Z4194,Z783,Z783⟩,⟨Z1624,(R Z5490 u56 56),Z1624,Z1624⟩,⟨Z2568,(R Z6924 u104 104),Z2568,Z2568⟩,⟨Z3259,Z7687,Z3259,Z3259⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4428,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6046 u18 18) u82 82),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u37 Z2708 37),Z7026,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3384,Z7836,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z192,Z3747,Z192,Z192⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4696 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2221 u108 108),Z6494,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2942 121),Z7450,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z618,(R Z3992 u8 8),Z618,Z618⟩,⟨Z1518,(R Z4858 u8 8),Z1518,Z1518⟩,⟨Z2433,Z6789,Z2433,Z2433⟩,⟨Z3172,(R (R (R Z7542 u18 18) u82 82) u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u78 Z815 78),Z4244,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1651,(R Z5604 u56 56),Z1651,Z1651⟩,⟨Z2613,(R (R Z6948 u18 18) u82 82),Z2613,Z2613⟩,⟨(R Z3289 u56 56),(R Z7742 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z1136,Z4496,Z1136,Z1136⟩,⟨(R u101 Z1897 101),Z6079,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7310 u18 18) u82 82),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3475⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35598 ok35598)
