import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s36044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 8781695117560772362300) (lf 57349)) (node (lf 106113677893785) (lf 138550545711156) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691323553) (lf 12616958003) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835915945) (lf 127552879132686) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 900803497552822404) (lf 3514795) (lf 15972810832) (lf 900803497552822404)) (node (lf 1342130966965370924) (lf 900815593455075356) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679555) (lf 15839158380) (lf 1679555) (lf 1679555)) (node (lf 958547) (lf 1062930883168305172) (lf 958547) (lf 958547))) (node (node (lf 10671546515) (lf 711652313336627224) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 1117015860944044076) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241869907) (lf 9445426594857286320136) (lf 6241869907) (lf 6241869907)) (node (lf 17114816731) (lf 1071941381092147226) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521223397525) (lf 1144037459983581280) (lf 88521223397525) (lf 88521223397525)) (node (lf 33539064504365) (lf 12013649934) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329693) (lf 8707908112678497615880) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808577) (lf 8707908125872637149216) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1138823) (lf 3522869) (lf 120959433146436) (lf 1138823)) (node (lf 1384581) (lf 15436677222) (lf 1384581) (lf 1384581)) (node (lf 9445602264933595480224) (lf 135802840023108) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040943843) (lf 7231817312605183361044) (lf 16040943843) (lf 16040943843))) (node (node (lf 1216014783430770703) (lf 3473785) (lf 127558113624156) (lf 1216014783430770703)) (node (lf 4228243471) (lf 1008916278163537948) (lf 4228243471) (lf 4228243471)) (node (lf 7449747535) (lf 1112519964743286878) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 8707908119275567382548) (lf 1859763) (lf 1859763))) (node (node (lf 88520954912905) (lf 1116978478823964700) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564851) (lf 9150593972437638709312) (lf 1564851) (lf 1564851)) (node (lf 51133398294557) (lf 8191147077034557440008) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 8781695098869074690074) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 18144022454287) (lf 95667980976156) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 98416223453204) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709958095008) (lf 6493947546356924235790) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304359002305) (lf 8707746005082144538672) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 565253) (lf 3342661) (lf 8781695121958818873412) (lf 565253)) (node (lf 8486285992611741450374) (lf 900815593186639896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295834821) (lf 1153057307447263300) (lf 14295834821) (lf 14295834821)) (node (lf 7449927727) (lf 8781370836397368541204) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 10470121500) (lf 8781650099156684619868) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 1008893184392396830) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 7231763262812585050120) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 792718202181648410) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404369013426501156891) (lf 1135014319756378152) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120705081) (lf 9298276029010826690656) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 8560172030501967134728) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104127525053) (lf 8707709967489032486944) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122606218076311) (lf 116558836432926) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564735) (lf 990890334647713818) (lf 1564735) (lf 1564735)) (node (lf 16443580613) (lf 7231916388498450808846) (lf 16443580613) (lf 16443580613)) (node (lf 3252619) (lf 129754184122416) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 130855172161606) (lf 10134610055)) (node (lf 12416524425) (lf 6862945485923151052828) (lf 12416524425) (lf 12416524425)) (node (lf 128106595147973) (lf 2023504) (lf 128106595147973) (lf 128106595147973)) (node (lf 8657952849) (lf 882786896194338836) (lf 8657952849) (lf 8657952849))) (node (node (lf 99516071190661) (lf 1638539) (lf 9445804952201567518828) (lf 99516071190661)) (node (lf 12886352046) (lf 837768490630152236) (lf 12886352046) (lf 12886352046)) (node (lf 9003002017000365523092) (lf 81372987424776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466164280) (lf 8117450182627737239578) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537319477275) (lf 1116999922454822970) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124059) (lf 1044933528968298504) (lf 4094124059) (lf 4094124059)) (node (lf 52232909938719) (lf 1152996279988125704) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358756543) (lf 1062937480238071840) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 35736342749209) (lf 11677319212) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 1062937480237834272) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 8117450176030667472910) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211535) (lf 8781532987974186729532) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155655) (lf 3277089) (lf 8191246189211708604484) (lf 155655)) (node (lf 864779649745649816) (lf 123157785346106) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557171361) (lf 1112510066856788028) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638012073) (lf 8560280120191559106574) (lf 15638012073) (lf 15638012073))) (node (node (lf 900812294652502148) (lf 3285391) (lf 1062970465587003472) (lf 900812294652502148)) (node (lf 7315267629) (lf 900818891990007836) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 16577839214) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 122055723565076) (lf 2023669) (lf 2023669))) (node (node (lf 14429642887) (lf 756690508633669660) (lf 14429642887) (lf 14429642887)) (node (lf 134702859460757) (lf 7084387492795500675124) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853203) (lf 720650712538939400) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034554964132026) (lf 127553684439066) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506572230805) (lf 1135033563021803622) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860077) (lf 999897533097164814) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329633) (lf 9445795890026731372552) (lf 70925010329633) (lf 70925010329633)) (node (lf 8658067577) (lf 9445795903220870905888) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1204363) (lf 3391803) (lf 130855037943876) (lf 1204363)) (node (lf 3154452519) (lf 123159530176596) (lf 3154452519) (lf 3154452519)) (node (lf 581699) (lf 16577495108) (lf 581699) (lf 581699)) (node (lf 8389501035) (lf 8117261028144852451348) (lf 8389501035) (lf 8389501035))) (node (node (lf 95667109314694) (lf 3219847) (lf 127558247841886) (lf 95667109314694)) (node (lf 91277957943850287122137102) (lf 8265096193911231774748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302181903) (lf 1112518865902731368) (lf 5302181903) (lf 5302181903)) (node (lf 8389599349) (lf 6493974574551758274586) (lf 8389599349) (lf 8389599349))) (node (node (lf 720660063086346376) (lf 86870747086878) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564823) (lf 9372062987713613070400) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 7231970428395444469768) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 7305703374689027883040) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52231030431759) (lf 13423050780) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100906021045) (lf 1062930883168067604) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892579) (lf 8559982882616152113166) (lf 1892579) (lf 1892579)) (node (lf 141304224751809) (lf 8117459201921619902512) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 9445804930211334963268) (lf 13221568645)) (node (lf 10920940896786848227366) (lf 9150395792063801491480) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12027736550504854511682) (lf 16577511494) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139654017663206) (lf 96766955749396) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46731190542357) (lf 11275427880) (lf 9445777921807710224476) (lf 46731190542357)) (node (lf 35737416622125) (lf 9371954882630858309662) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308434414017740820) (lf 8190993954647226564616) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991351) (lf 8560081968405024210970) (lf 991351) (lf 991351))) (node (node (lf 120407194837147) (lf 123154631229484) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 806225706286743560) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344076) (lf 108860778528776) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872513899808129212) (lf 107762877497376) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122606218043535) (lf 138549069316126) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 1044933530176258074) (lf 8523358271) (lf 8523358271)) (node (lf 1941701) (lf 8560081961807954444302) (lf 1941701) (lf 1941701)) (node (lf 3383707) (lf 8560280138883256778800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3178845) (lf 8781641079862801956934) (lf 13356032135)) (node (lf 128104984289417) (lf 9150341751067296202780) (lf 128104984289417) (lf 128104984289417)) (node (lf 127556839325892) (lf 135805256138832) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315726417) (lf 8560172037099036901396) (lf 7315726417) (lf 7315726417))) (node (node (lf 7822122132367603810436) (lf 14362894422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 483379) (lf 1135006070465789996) (lf 483379) (lf 483379)) (node (lf 12618104419007622332438) (lf 8707529810309797806088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153058410315284664) (lf 8781532969282489057306) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069845) (lf 1008911876090257472) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001394393243) (lf 1112519958971924488) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862871) (lf 129751499767816) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106334) (lf 127554087092256) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53328528777241) (lf 1638444) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 1112496871911751728) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 8781532962685419290638) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391763) (lf 8560181066288524214332) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 548883) (lf 3506473) (lf 9445624786226239815748) (lf 548883)) (node (lf 1008911880453079192) (lf 139650460008506) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728417) (lf 1112516663926652988) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449976939) (lf 8560289127390813863950) (lf 7449976939) (lf 7449976939))) (node (node (lf 17985404932) (lf 3539313) (lf 1071978764487606352) (lf 17985404932)) (node (lf 4094042157) (lf 7822257242551085383708) (lf 4094042157) (lf 4094042157)) (node (lf 1925259) (lf 1044956071842349148) (lf 1925259) (lf 1925259)) (node (lf 2007219) (lf 140747421515796) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768329) (lf 878297595318222876) (lf 18143619768329) (lf 18143619768329)) (node (lf 466983) (lf 954873084245606452) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 8560009900915381501960) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492541) (lf 8191345245313766752282) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719763613) (lf 1144050654123114616) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 1112518859862933518) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010214945) (lf 6936642382528994508814) (lf 70925010214945) (lf 70925010214945)) (node (lf 8658067521) (lf 8191201142220318539824) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3408193) (lf 8707854102468317904964) (lf 1597587)) (node (lf 11745435815) (lf 136354475212896) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 1112511166905303108) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 6936696429023057936404) (lf 16980484331) (lf 16980484331))) (node (node (lf 1812111379) (lf 3441021) (lf 129757942218856) (lf 1812111379)) (node (lf 131404458762415) (lf 9150593952646429409308) (lf 131404458762415) (lf 131404458762415)) (node (lf 184724396580942) (lf 1153057309863182440) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566517) (lf 87971265249306) (lf 8389566517) (lf 8389566517))) (node (node (lf 828750302635262088) (lf 1008893187278503966) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2023575) (lf 1035951073020133472) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 8560136001704948105224) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 8191147090228696973344) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014166282395) (lf 136349911810076) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472861) (lf 1112492472388780058) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906709731) (lf 7231844330904412749838) (lf 15906709731) (lf 15906709731)) (node (lf 1157564759124410560) (lf 11811815472) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1105927) (lf 3260747) (lf 1044943972181082182) (lf 1105927)) (node (lf 11342766217) (lf 1008916277895102488) (lf 11342766217) (lf 11342766217)) (node (lf 127008023060679) (lf 1044943977214443590) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144045712696983726) (lf 8707655917696434176020) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980732527781374738436) (lf 11678081070) (lf 8707908159957497610334) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 1008916278968844328) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206597) (lf 9445372551661757775880) (lf 134705007206597) (lf 134705007206597)) (node (lf 2040055) (lf 103364428267546) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 1116999921649516590) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526425) (lf 1112496869227397128) (lf 12953526425) (lf 12953526425)) (node (lf 9298154428528259072156) (lf 8707754990291166740488) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023726687) (lf 8707745996286051516448) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8191210140627843104918) (lf 102265856147496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 1112492472791433248) (lf 8523341871) (lf 8523341871)) (node (lf 57731273482311) (lf 103363622961166) (lf 57731273482311) (lf 57731273482311)) (node (lf 3326217) (lf 8781650074967428808752) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972292462395396) (lf 3162463) (lf 8781650087062056714310) (lf 1188972292462395396)) (node (lf 3959808045) (lf 837755296490553372) (lf 3959808045) (lf 3959808045)) (node (lf 127556839325832) (lf 140754065293392) (lf 127556839325832) (lf 127556839325832)) (node (lf 7315529777) (lf 108861583835156) (lf 7315529777) (lf 7315529777))) (node (node (lf 7822230220957885309060) (lf 16644137080) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1532083) (lf 109964048203820) (lf 1532083) (lf 1532083)) (node (lf 122609976533143) (lf 7305604282303086018568) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523849851) (lf 8191246166121964421146) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214830101) (lf 1135012668542779456) (lf 2214830101) (lf 2214830101)) (node (lf 9224227824150620029082) (lf 846775145766289422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579551) (lf 8560280116893024223240) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 8191345248612301635616) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756967207516225564) (lf 17046683692) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288241712) (lf 990888683031461936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121032807) (lf 9530114062) (lf 8121032807) (lf 8121032807)) (node (lf 3375385) (lf 127555966140476) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1044942872669454404) (lf 1138821)) (node (lf 1859747) (lf 138551351017536) (lf 1859747) (lf 1859747)) (node (lf 141300197630113) (lf 1071960077420576828) (lf 141300197630113) (lf 141300197630113)) (node (lf 909419) (lf 9445777878926756741134) (lf 909419) (lf 909419))) (node (node (lf 1171471) (lf 3375481) (lf 1071986461069115472) (lf 1171471)) (node (lf 3288719375) (lf 900825489059872796) (lf 3288719375) (lf 3288719375)) (node (lf 15906611405) (lf 1153042462899437660) (lf 15906611405) (lf 15906611405)) (node (lf 2056419) (lf 8781641052375011262484) (lf 2056419) (lf 2056419))) (node (node (lf 10330428896601853558792) (lf 109964250284060) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564857) (lf 9298167918430513791028) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 7305703361494888349704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 9445723842328297963546) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990895282853224602) (lf 13423018008) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33538661785629) (lf 846775146168942612) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025212065) (lf 8117234003248553295886) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926620958785) (lf 107763951239216) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 73733) (lf 3178821) (lf 8707863109667572662340) (lf 73733)) (node (lf 15503515811) (lf 138555109113976) (lf 15503515811) (lf 15503515811)) (node (lf 178126521409602) (lf 1071964475467087940) (lf 178126521409602) (lf 178126521409602)) (node (lf 7449960551) (lf 87970862596116) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161191059) (lf 3408255) (lf 140753327095916) (lf 14161191059)) (node (lf 855780697969049742) (lf 9298275991627431346204) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698586323) (lf 5460875831733246869512) (lf 14698586323) (lf 14698586323)) (node (lf 16712114389) (lf 8707583863400931000346) (lf 16712114389) (lf 16712114389))) (node (node (lf 50031738724379) (lf 109962438205480) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639449) (lf 1117019164847833190) (lf 3825639449) (lf 3825639449)) (node (lf 121510733455517) (lf 882780299124572168) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224522429) (lf 103364830920736) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 105014166282383) (lf 10603560990) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697948) (lf 1112497969947000858) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1859781) (lf 8560009904213916385294) (lf 1859781) (lf 1859781)) (node (lf 1157563659344150720) (lf 1071953475720052784) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 120959567364166) (lf 9597689991)) (node (lf 128104447402121) (lf 7895918118056491204636) (lf 128104447402121) (lf 128104447402121)) (node (lf 963880284776317062) (lf 1153030368271532102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976881) (lf 8117414150532183326740) (lf 7449976881) (lf 7449976881))) (node (node (lf 99516071190675) (lf 12483387450) (lf 9445804944504986124382) (lf 99516071190675)) (node (lf 106114751783081) (lf 9298167911833444024360) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653364932) (lf 6936642379230459625480) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 8781496940485470027802) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 109963646165050) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 16577003528) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034719) (lf 999873890375827464) (lf 53332690034719) (lf 53332690034719)) (node (lf 115457138711701987074490430) (lf 10738073632) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1318945) (lf 126455112319016) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 16577200160) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643271) (lf 8781496933888400261134) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260685) (lf 107764756545596) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110511187370117) (lf 3342687) (lf 14764703824) (lf 110511187370117)) (node (lf 3959808035) (lf 1008892084880769052) (lf 3959808035) (lf 3959808035)) (node (lf 745539) (lf 15570722920) (lf 745539) (lf 745539)) (node (lf 8657707057) (lf 9932767252) (lf 8657707057) (lf 8657707057))) (node (node (lf 10268893331) (lf 17046790270) (lf 10268893331) (lf 10268893331)) (node (lf 11363716799950966136882) (lf 123158724870188) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553853078) (lf 8191047997842755108872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 990876586591518746) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384602653) (lf 136352864755832) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026805) (lf 891811142040076302) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621446814) (lf 8560289124092278980616) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023841377) (lf 9445723845626832846880) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123705863954589) (lf 102266661453876) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228420168508112928) (lf 882808885621522483) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16712016103) (lf 1071934784022380558) (lf 16712016103) (lf 16712016103)) (node (lf 3162395) (lf 8560280145480326545468) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 891820483728162884) (lf 155653)) (node (lf 123705863938201) (lf 105565599039546) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744817) (lf 12617932860) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608430249) (lf 129751902421006) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900812293645844612) (lf 3359079) (lf 17180917840) (lf 900812293645844612)) (node (lf 1342130966965354530) (lf 9297942725255005323292) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794253) (lf 15838666860) (lf 1794253) (lf 1794253)) (node (lf 1007715) (lf 1071938082557263892) (lf 1007715) (lf 1007715))) (node (node (lf 14429642899) (lf 864774700667502616) (lf 14429642899) (lf 14429642899)) (node (lf 12416622741) (lf 1135030259721961516) (lf 12416622741) (lf 12416622741)) (node (lf 6241869851) (lf 6936696422425988169736) (lf 6241869851) (lf 6241869851)) (node (lf 17114816699) (lf 1153006175592775706) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914654638235) (lf 1144037459110920259) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504349) (lf 16577052686) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051105) (lf 8781695088973470040072) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658083937) (lf 8781695102167609573408) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1204359) (lf 3359031) (lf 122058944790596) (lf 1204359)) (node (lf 1482885) (lf 16644636792) (lf 1482885) (lf 1482885)) (node (lf 9445602264933327044768) (lf 13153894451) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846282987) (lf 7305604288900155785236) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593105864873598982) (lf 3506553) (lf 129757136912476) (lf 9961593105864873598982)) (node (lf 7449600047) (lf 1035937875927810076) (lf 7449600047) (lf 7449600047)) (node (lf 5436465167) (lf 1153057309192093790) (lf 5436465167) (lf 5436465167)) (node (lf 1728691) (lf 9445777882225291624468) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349909) (lf 1116999920441557020) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466535) (lf 9298167925027583557696) (lf 1466535) (lf 1466535)) (node (lf 68725987057749) (lf 8560081958509419560968) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768237) (lf 9445777885523826507802) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 52229017165851) (lf 98966515908636) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187741) (lf 135799618797588) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564941984) (lf 7231817309306648477710) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358969569) (lf 8781532981377116962864) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 9445777908613570691140) (lf 4630683653)) (node (lf 1384489) (lf 8264925054926368129048) (lf 1384489) (lf 1384489)) (node (lf 14295867589) (lf 108863664291910) (lf 14295867589) (lf 14295867589)) (node (lf 8523735087) (lf 6936768486617095995412) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 13087506460) (lf 9445732885811436437596) (lf 1220629)) (node (lf 1071961176664227982) (lf 900818892124225566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 639585919246123016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007253) (lf 96767358402586) (lf 2007253) (lf 2007253))) (node (node (lf 10404369013426366930962) (lf 1144021519011135528) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3825541145) (lf 9372063005305799114848) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218701) (lf 8707745983091911983112) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513900345131228) (lf 8781496943784004911136) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014032031887) (lf 117658348077086) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592315) (lf 1112510064575086618) (lf 4362592315) (lf 4362592315)) (node (lf 2007273) (lf 96766553096206) (lf 2007273) (lf 2007273)) (node (lf 3318163) (lf 130853695766576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 140750776959046) (lf 11208351879)) (node (lf 15637749897) (lf 900812294920142876) (lf 15637749897) (lf 15637749897)) (node (lf 110514274869385) (lf 120958292295760) (lf 110514274869385) (lf 110514274869385)) (node (lf 8657952817) (lf 107762072190996) (lf 8657952817) (lf 8657952817))) (node (node (lf 117110136316053) (lf 1638595) (lf 117110136316053) (lf 117110136316053)) (node (lf 105564995961000) (lf 864790088797028396) (lf 105564995961000) (lf 105564995961000)) (node (lf 1098999269653250196) (lf 8117233999950018412552) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956185273) (lf 8191237158922709663770) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129505521691) (lf 1135009370007896122) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 1112516660436992008) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 120955406614536) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 1153009474127659040) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53328528793625) (lf 12080021548) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 1062937480976498720) (lf 12819226783) (lf 12819226783)) (node (lf 131407143297191) (lf 8191237152325639897102) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244303) (lf 9445615774628938547260) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286727) (lf 3326241) (lf 8560181070686570725444) (lf 286727)) (node (lf 1008894837821505688) (lf 126456320278586) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197728441) (lf 1044938474622779443) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835670185) (lf 8707854072781503954958) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171595) (lf 3375473) (lf 1071977664975962192) (lf 1171595)) (node (lf 499757) (lf 9297969746852769595420) (lf 499757) (lf 499757)) (node (lf 1925315) (lf 17181335680) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 127553281785876) (lf 2056437) (lf 2056437))) (node (node (lf 7895918115861830975622) (lf 878294296783290396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443154581) (lf 9297996781644673400884) (lf 16443154581) (lf 16443154581)) (node (lf 16846135515) (lf 87970057289736) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 129752707727386) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 1144040762276560998) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 1044933529370951694) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 9445804897225986129928) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590881) (lf 9445804910420125663264) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1335435) (lf 3522875) (lf 140750642741316) (lf 1335435)) (node (lf 6912548903) (lf 138552693194836) (lf 6912548903) (lf 6912548903)) (node (lf 680003) (lf 990899682174271556) (lf 680003) (lf 680003)) (node (lf 7315742765) (lf 8559982885914686996500) (lf 7315742765) (lf 7315742765))) (node (node (lf 95668115988618) (lf 3375485) (lf 129757271130206) (lf 95668115988618)) (node (lf 97318524477583) (lf 9298113862040845713436) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449862223) (lf 1071984266676387944) (lf 7449862223) (lf 7449862223)) (node (lf 8121131093) (lf 6936696432321592819738) (lf 8121131093) (lf 8121131093))) (node (node (lf 828750302635278484) (lf 783713205909569566) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023615) (lf 1008922878186094676) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 7305757404690416893960) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 792721500716531744) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86441664369572614550798358) (lf 116558702215196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021021) (lf 1062930883906732052) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772475619) (lf 8707556835206096961550) (lf 15772475619) (lf 15772475619)) (node (lf 141304224555201) (lf 8191246178216592326704) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1220741) (lf 3162443) (lf 13288210502) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 900822190256504856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12027664488512300269574) (lf 1112510067527876678) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407344877742) (lf 8117360107336654782484) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801155093) (lf 13087604776) (lf 8781713149551467921500) (lf 46732801155093)) (node (lf 3288719405) (lf 109962437427240) (lf 3288719405) (lf 3288719405)) (node (lf 121510330785989) (lf 8559928836122088685576) (lf 121510330785989) (lf 121510330785989)) (node (lf 1040503) (lf 8707655920994969059354) (lf 1040503) (lf 1040503))) (node (node (lf 102814874558611) (lf 136348770959404) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622745) (lf 1112470480947937288) (lf 12416622745) (lf 12416622745)) (node (lf 8265136760400524181660) (lf 8117459179931387346952) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9335178535360133824700) (lf 8117450185926272122912) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122608365592719) (lf 139648580960286) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 1112516661644951578) (lf 4228341791) (lf 4228341791)) (node (lf 2007237) (lf 8707655914397899292686) (lf 2007237) (lf 2007237)) (node (lf 3178761) (lf 8707854091473201627184) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3195229) (lf 9445723866517553774662) (lf 1122313)) (node (lf 128105521160329) (lf 9297915703657241051164) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514207752328) (lf 129754385449040) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315726385) (lf 8707745989688981749780) (lf 7315726385) (lf 7315726385))) (node (node (lf 7822230220957885309074) (lf 15033524320) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 417827) (lf 864793387331960876) (lf 417827) (lf 417827)) (node (lf 122609976631495) (lf 8781316786604770230280) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521933496) (lf 9445615755937240875034) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093878299) (lf 1035935129564659776) (lf 4093878299) (lf 4093878299)) (node (lf 138001528610971) (lf 1153019920025387016) (lf 138001528610971) (lf 138001528610971)) (node (lf 123710025162911) (lf 130851011411976) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106302) (lf 129753110380576) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53330676293661) (lf 15033172012) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221944865) (lf 135801497845808) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076870068535266164902) (lf 9445615749340171108366) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227925) (lf 12617121852) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 13153992772) (lf 548899)) (node (lf 1008911880453062808) (lf 13423345728) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115288670369) (lf 1062952873400696883) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315742819) (lf 8781650056275731136526) (lf 7315742819) (lf 7315742819))) (node (node (lf 17985536004) (lf 3359091) (lf 1153043558988234832) (lf 17985536004)) (node (lf 7315267629) (lf 8264979100320919928860) (lf 7315267629) (lf 7315267629)) (node (lf 1053962173263921290) (lf 1112516666074136668) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 2056439) (lf 8191345242015231868948) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 837755301926486044) (lf 18143619751945) (lf 18143619751945)) (node (lf 516135) (lf 1008916279774150708) (lf 516135) (lf 516135)) (node (lf 14967070875) (lf 8707583853505326350344) (lf 14967070875) (lf 14967070875)) (node (lf 70926889361469) (lf 8560280126788628873242) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730837) (lf 1144050657881211000) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221912093) (lf 1071955127135223822) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450695200) (lf 7231790287708884205582) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889394241) (lf 8707709976285125509168) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597603) (lf 3440961) (lf 8781641078763290329156) (lf 1597603)) (node (lf 11342766215) (lf 138553498501216) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 1044942877702815812) (lf 1728707) (lf 1728707)) (node (lf 16980484301) (lf 7231844334202947633172) (lf 16980484301) (lf 16980484301))) (node (node (lf 82814444134824463330082835) (lf 3539325) (lf 130857453863016) (lf 82814444134824463330082835)) (node (lf 131403519221903) (lf 9298167905236374257692) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 1153057310131617900) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 8117288053041151606810) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 1116979578335592478) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 1117015866312949856) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 8707709954294892953608) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719037) (lf 8560081971703559094304) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606352326811) (lf 138548935098396) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971869) (lf 882803943590625306) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638225093) (lf 720654011073822734) (lf 15638225093) (lf 15638225093)) (node (lf 9482770506747171569856) (lf 990888681219424304) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1006706695) (lf 3293515) (lf 1062958370958999622) (lf 1006706695)) (node (lf 15637749927) (lf 1135017067461705752) (lf 15637749927) (lf 15637749927)) (node (lf 127007083520135) (lf 1112516664597741638) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449976937) (lf 8781442893991406600212) (lf 7449976937) (lf 7449976937))) (node (node (lf 83418980840614172431630340) (lf 13087653934) (lf 8781695136252470034526) (lf 83418980840614172431630340)) (node (lf 3288703017) (lf 1035937876733116456) (lf 3288703017) (lf 3288703017)) (node (lf 121510330671253) (lf 5682263782215928414216) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089207) (lf 8117414153830718210074) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 1144021519413788718) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 891811141637423112) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976408625308) (lf 8781541966586139164680) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634747998) (lf 8781532972581023940640) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8191210140627843104910) (lf 105564391079976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 98417028759584) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 8117414147233648443406) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178765) (lf 8707908134668730171440) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001325703) (lf 3211615) (lf 9445732873716808532038) (lf 92919001325703)) (node (lf 7181033517) (lf 864776894657429532) (lf 7181033517) (lf 7181033517)) (node (lf 127556839309448) (lf 14765416540) (lf 127556839309448) (lf 127556839309448)) (node (lf 8657903697) (lf 8117459186528457113620) (lf 8657903697) (lf 8657903697))) (node (node (lf 2080579607) (lf 16644595832) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 1008911876090232876) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951430) (lf 693629114774667272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 8560181047596826542106) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521685) (lf 1144019867797536832) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126003273486450842) (lf 1112492471583473678) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144037465621479638) (lf 8707854069482969071624) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2105473) (lf 8560280130087163756576) (lf 2105473) (lf 2105473))) (node (node (lf 10625756967207516209176) (lf 102266258800686) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268288241696) (lf 1112516663121346608) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274537) (lf 990869989521752078) (lf 7047274537) (lf 7047274537)) (node (lf 3408153) (lf 129754989428796) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 1062957271447371844) (lf 1204357)) (node (lf 1384611) (lf 139650862661696) (lf 1384611) (lf 1384611)) (node (lf 7121298999747529801888) (lf 891820490371940420) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040960235) (lf 9445804900524521013262) (lf 16040960235) (lf 16040960235))) (node (node (lf 1215997190170861574) (lf 3408249) (lf 1153051255569743952) (lf 1215997190170861574)) (node (lf 7449485359) (lf 8265006121918684200988) (lf 7449485359) (lf 7449485359)) (node (lf 129757137707204) (lf 1044957171353976926) (lf 129757137707204) (lf 129757137707204)) (node (lf 2056403) (lf 9445723839029763080212) (lf 2056403) (lf 2056403))) (node (node (lf 88520954929301) (lf 954848892238331932) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515687) (lf 8486457139288823463994) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 792708306576998408) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 8707863086577828479002) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282651873428) (lf 86871887822876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570810925) (lf 882786895388893204) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490593) (lf 8559955861018387841038) (lf 141302345490593) (lf 141302345490593)) (node (lf 8657838145) (lf 8117450194722365145136) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 8781650085962545086532) (lf 1409359877)) (node (lf 11745419399) (lf 139654620758136) (lf 11745419399) (lf 11745419399)) (node (lf 1459212463387459588) (lf 1071964471440556100) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8523735147) (lf 8117288049742616723476) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403111059) (lf 3506559) (lf 140753461313646) (lf 10403111059)) (node (lf 1071961176731410598) (lf 9372062967922403770396) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916691) (lf 5682236760618164142088) (lf 14295916691) (lf 14295916691)) (node (lf 16712114357) (lf 8781370839695903424538) (lf 16712114357) (lf 16712114357))) (node (node (lf 50029859659795) (lf 954870334661230632) (lf 50029859659795) (lf 50029859659795)) (node (lf 8120639541) (lf 1135043458961997944) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 107761266884616) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 8117414157129253093408) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606352326799) (lf 95668115193886) (lf 122606352326799) (lf 122606352326799)) (node (lf 1135012671898730652) (lf 98416626106394) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613417) (lf 8707583856803861233678) (lf 16443613417) (lf 16443613417)) (node (lf 3162371) (lf 120958090969136) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 122059079008326) (lf 10134560903)) (node (lf 12416589993) (lf 8264852999531353325596) (lf 12416589993) (lf 12416589993)) (node (lf 1035937878814244998) (lf 655411) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8657952873) (lf 8560136008302017871892) (lf 8657952873) (lf 8657952873))) (node (node (lf 99516339626131) (lf 13087752250) (lf 8781713156148537688168) (lf 99516339626131)) (node (lf 105564995961000) (lf 9371954888128416448552) (lf 105564995961000) (lf 105564995961000)) (node (lf 990909030104334484) (lf 7231790284410349322248) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13872528070710259515496) (lf 7305793443383040573466) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1286173) (lf 954865384912748602) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 990890333439754248) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701911) (lf 1044909887320621064) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985967) (lf 990879885126402080) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 18144022470681) (lf 136350717116456) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 1112510064977739808) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777095) (lf 7305793436785970806798) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293453) (lf 8117450201319434911804) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261111941) (lf 3375457) (lf 14898937936) (lf 110512261111941)) (node (lf 7181033507) (lf 1116978477548273692) (lf 7181033507) (lf 7181033507)) (node (lf 876611) (lf 15570231400) (lf 876611) (lf 876611)) (node (lf 13577380159482921549872) (lf 990873288056635412) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 10671562903) (lf 17047249022) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337364) (lf 126457259802668) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 8559982879317617229832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 999883785980477466) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093878293) (lf 1117009268907638868) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026797) (lf 1112497969141694478) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144036915530088606) (lf 8707863076682223829000) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023841345) (lf 8560289137286418513952) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 106113677910169) (lf 105565196386356) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421873) (lf 882808893070671932) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257865) (lf 1152999578523009038) (lf 15638257865) (lf 15638257865)) (node (lf 3195163) (lf 8707854098070271393852) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 108864805060676) (lf 286725)) (node (lf 123708011454621) (lf 13423296570) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 12617441340) (lf 141300197744801) (lf 141300197744801)) (node (lf 16712016073) (lf 130851414065166) (lf 16712016073) (lf 16712016073))) (node (node (lf 7379454317793297612932) (lf 3424615) (lf 999920069864292432) (lf 7379454317793297612932)) (node (lf 1342130966965370914) (lf 6862999529118679597084) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925325) (lf 16577822828) (lf 1925325) (lf 1925325)) (node (lf 811091) (lf 1153002877057892372) (lf 811091) (lf 811091))) (node (node (lf 10671546503) (lf 1008889888743620632) (lf 10671546503) (lf 10671546503)) (node (lf 12685058197) (lf 1144037459110920236) (lf 12685058197) (lf 12685058197)) (node (lf 6376087579) (lf 7231844327605877866504) (lf 6376087579) (lf 6376087579)) (node (lf 16846250171) (lf 120956614574106) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682651) (lf 1144037463741677664) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 990890333842407438) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 9445777875628221857800) (lf 70925010329681) (lf 70925010329681)) (node (lf 8658083905) (lf 9445777888822361391136) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1335431) (lf 3408183) (lf 127556503011396) (lf 1335431)) (node (lf 98967322116228) (lf 16913072252) (lf 98967322116228) (lf 98967322116228)) (node (lf 9445602263833815416992) (lf 13154803780) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1126030764565946594) (lf 693635711844433940) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 783713206178758790) (lf 3539321) (lf 130856648556636) (lf 783713206178758790)) (node (lf 7449468943) (lf 1117002669220626460) (lf 7449468943) (lf 7449468943)) (node (lf 6375989319) (lf 1062977062656868403) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 8781713109969049321492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715094446217) (lf 1135014318951071772) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466519) (lf 9371954901322555981888) (lf 1466519) (lf 1466519)) (node (lf 53332555767837) (lf 8707655911099364409352) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768221) (lf 8781713113267584204826) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52229017165839) (lf 102265050841116) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472891) (lf 12013699092) (lf 139101174472891) (lf 139101174472891)) (node (lf 140752589668512) (lf 693632413309550606) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358969537) (lf 891809488611885104) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 8781713136357328388164) (lf 10000343173)) (node (lf 31339370061833) (lf 900818891721572376) (lf 31339370061833) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 135802974240838) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407411994799) (lf 7231916391796985692180) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 15944596496403) (lf 10604339230) (lf 8707908158857985982556) (lf 15944596496403)) (node (lf 1450033) (lf 8265006123018195828766) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 78074452492296) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 8117360110635189665818) (lf 2007221) (lf 2007221))) (node (node (lf 87421711769747) (lf 105562444922924) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639529) (lf 9372081019704308629600) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 8781532959386884407304) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131196) (lf 7305793446681575456800) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122606218076303) (lf 123155906297886) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592303) (lf 999897533902471194) (lf 4362592303) (lf 4362592303)) (node (lf 1908933) (lf 8117360104038119899150) (lf 1908933) (lf 1908933)) (node (lf 3514795) (lf 140749300564016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 8560280150977884684358) (lf 13355835527)) (node (lf 101716705222793) (lf 8264898035527627112476) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147913) (lf 122057803939920) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449747505) (lf 8117450179329202356244) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136348821) (lf 14228217940) (lf 117110136348821) (lf 117110136348821)) (node (lf 12886352040) (lf 109963242799148) (lf 12886352040) (lf 12886352040)) (node (lf 1761367) (lf 8191020976244990836744) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284712) (lf 8560172040397571784730) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946378261) (lf 1144021520219095098) (lf 1946378261) (lf 1946378261)) (node (lf 105016045559963) (lf 1062947927477813256) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664186958) (lf 122054918258696) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140204578824383) (lf 120957017227296) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 53330676293663) (lf 12482723884) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325167) (lf 1112492473865175088) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 8560172033800502018062) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260687) (lf 108864268189756) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548871) (lf 3375401) (lf 8707755023276515573828) (lf 548871)) (node (lf 8265006124671624773784) (lf 136351925076026) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557105825) (lf 1044938479656304700) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117020816129196200) (lf 8781641049076476379150) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1269899) (lf 3441009) (lf 1153042459476590672) (lf 1269899)) (node (lf 7315365933) (lf 7084387479601361141788) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 17181892736) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 129752305074196) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 85771235459100) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 8265006135112823734324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853147) (lf 8117288043145546956808) (lf 14832853147) (lf 14832853147)) (node (lf 68727732019293) (lf 130852219371546) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914654638229) (lf 1135043454868357240) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977645) (lf 1112516660839645198) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555735073) (lf 5903624714399380570126) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590849) (lf 103365904662576) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597579) (lf 3350935) (lf 8191345268403510935620) (lf 1597579)) (node (lf 6912598055) (lf 123159664394326) (lf 6912598055) (lf 6912598055)) (node (lf 811075) (lf 1112510067393658948) (lf 811075) (lf 811075)) (node (lf 8389500973) (lf 8707556838504631844884) (lf 8389500973) (lf 8389500973))) (node (node (lf 783713206178758790) (lf 3391869) (lf 130856782774366) (lf 783713206178758790)) (node (lf 131403519221927) (lf 8265105201110486532124) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989263) (lf 1112519965414375528) (lf 6375989263) (lf 6375989263)) (node (lf 8121131061) (lf 7305631313796454940698) (lf 8121131061) (lf 8121131061))) (node (node (lf 828746454143238280) (lf 837756401438113822) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1368215) (lf 1117009269243183188) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 103363220307976) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 96767761055776) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88521357615255) (lf 117658213859356) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138589) (lf 1112518860265586708) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504007331) (lf 6493974567954688507918) (lf 15504007331) (lf 15504007331)) (node (lf 141303956119745) (lf 8560181059691454447664) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 990900775847329862) (lf 13221666949)) (node (lf 10920940896786848227336) (lf 900825488791437336) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 12027736546106338197510) (lf 999907980940656710) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139654017663150) (lf 8191147083631627206676) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801187861) (lf 1138732) (lf 9445795936206219739228) (lf 46732801187861)) (node (lf 3288719401) (lf 7822257249148155150376) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785941) (lf 8707502788712033533960) (lf 121510330785941) (lf 121510330785941)) (node (lf 974951) (lf 8781442897289941483546) (lf 974951) (lf 974951))) (node (node (lf 102815008776339) (lf 136352529055788) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 846775145363636232) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344028) (lf 8191246156226359771144) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872510601273245884) (lf 8191237162221244547104) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7010483411371519295630) (lf 11274649640) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 1062947928685772826) (lf 8523341883) (lf 8523341883)) (node (lf 1099008067021586628) (lf 8781442890692871716878) (lf 1099008067021586628) (lf 1099008067021586628)) (node (lf 3211529) (lf 8781641067768174051376) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098481635332) (lf 3277149) (lf 8560289158177139441734) (lf 9740061028098481635332)) (node (lf 8560118009301034123400) (lf 783712100156801052) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1044945627757707400) (lf 135805524607056) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8657936465) (lf 8781532965983954173972) (lf 8657936465) (lf 8657936465))) (node (node (lf 7822230218758660702340) (lf 15033983072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417811) (lf 109963645501484) (lf 417811) (lf 417811)) (node (lf 122609976631447) (lf 6936669400828223897608) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153058410315186360) (lf 891797393983979546) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6241361947) (lf 1116998270033264704) (lf 6241361947) (lf 6241361947)) (node (lf 855787295844221082) (lf 806225706689396750) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 140746616209416) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099733975230) (lf 130852622024736) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53330676293657) (lf 16643981356) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567457) (lf 12013928496) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870067985174806694) (lf 108861181181966) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277077) (lf 120958896275516) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 990899676335702084) (lf 9518817198302440767492)) (node (lf 1335331) (lf 123158187999296) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 1062952874139287612) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255283307) (lf 8707908115977032499214) (lf 8255283307) (lf 8255283307))) (node (node (lf 17985536028) (lf 3539315) (lf 1062977062656868432) (lf 17985536028)) (node (lf 7315365933) (lf 9150422815860589019164) (lf 7315365933) (lf 7315365933)) (node (lf 14832738501) (lf 1112518865097424988) (lf 14832738501) (lf 14832738501)) (node (lf 2023635) (lf 8560280123490093989908) (lf 2023635) (lf 2023635))) (node (node (lf 31337759285257) (lf 864776899690758172) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123072213014) (lf 1135017069340753972) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 8781370829800298774536) (lf 14698569883) (lf 14698569883)) (node (lf 68727329366109) (lf 8707854079378573721626) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 846764701413228692) (lf 1144052853146370172) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723839311917) (lf 1153019920428040206) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976316379168) (lf 666610815545278478) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 8658034785) (lf 7305793455477668479024) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 9445723865418042146884) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 139653010145376) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 1112516664463523908) (lf 1859779) (lf 1859779)) (node (lf 138554371817676) (lf 7305631310497920057364) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 10134659219) (lf 3359103) (lf 140753058660456) (lf 10134659219)) (node (lf 131403384938639) (lf 9371954881531346681884) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107619411) (lf 1153052358504087662) (lf 6107619411) (lf 6107619411)) (node (lf 16980582645) (lf 8191075029336124031002) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437673631771) (lf 1134993976845107230) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 1135030264822464608) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 8781496930589865377800) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224653533) (lf 8781442900588476366880) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521357582479) (lf 139648446742556) (lf 88521357582479) (lf 88521357582479)) (node (lf 864795044787683484) (lf 1112496870435356698) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1908963) (lf 87970459942926) (lf 1908963) (lf 1908963)) (node (lf 1157564759124213952) (lf 999895880608383024) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 1071965570347958342) (lf 4764803079)) (node (lf 97318121824393) (lf 1144024266716463128) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044231) (lf 1062958375723958342) (lf 127008023044231) (lf 127008023044231)) (node (lf 8657952877) (lf 7231970434992514236436) (lf 8657952877) (lf 8657952877))) (node (node (lf 83418980840616371454885892) (lf 12080734260) (lf 9445777922907221852254) (lf 83418980840616371454885892)) (node (lf 4362477613) (lf 1117002670025932840) (lf 4362477613) (lf 4362477613)) (node (lf 134705007206549) (lf 5903624711100845686792) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023655) (lf 8560136011600552755226) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 1144021519816441908) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416524441) (lf 1112497968739041288) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 9127460872) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 9445615759235775758368) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8191210140627843072142) (lf 13423149096) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 135800424103968) (lf 12953575611) (lf 12953575611)) (node (lf 61029808136231) (lf 8560136005003482988558) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195149) (lf 8781695110963702595632) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110511187370119) (lf 3277151) (lf 8707908146763358076998) (lf 110511187370119)) (node (lf 7181017123) (lf 109961632120860) (lf 7181017123) (lf 7181017123)) (node (lf 745551) (lf 16577708126) (lf 745551) (lf 745551)) (node (lf 8657903665) (lf 8560181044298291658772) (lf 8657903665) (lf 8657903665))) (node (node (lf 5838675991) (lf 16912572540) (lf 5838675991) (lf 5838675991)) (node (lf 1466515) (lf 1135012667535654956) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 84671522357256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523833403) (lf 8707755000186771390490) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093911069) (lf 1144021520621748288) (lf 4093911069) (lf 4093911069)) (node (lf 1126004372998078618) (lf 882803942785318926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926708973726) (lf 8781641045777941495816) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023841401) (lf 8707854082677108604960) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357631641) (lf 123156980039726) (lf 88521357631641) (lf 88521357631641)) (node (lf 96718788228421268288176160) (lf 1112518862144634928) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66527500754985) (lf 1044913185855504398) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490073) (lf 130854501072956) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1071964470836330564) (lf 1335429)) (node (lf 1482915) (lf 14228717652) (lf 1482915) (lf 1482915)) (node (lf 9445602264933595545776) (lf 1112497972765573188) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906726115) (lf 5903651739295679725588) (lf 15906726115) (lf 15906726115))) (node (node (lf 1216014782356905990) (lf 3424633) (lf 1153052355081388112) (lf 1216014782356905990)) (node (lf 61026184060943) (lf 9298023790048298139676) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465223) (lf 1062971569863491678) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 8560289130689348747284) (lf 2056371) (lf 2056371))) (node (node (lf 84122774184073) (lf 954870333855924252) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515671) (lf 9150539925943575281722) (lf 1515671) (lf 1515671)) (node (lf 53332555817045) (lf 96766150443016) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 9445732849527552720922) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990895282853224596) (lf 92369446043676) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723570810909) (lf 882786898811584532) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474209) (lf 8707529813608332689422) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002361) (lf 8191237171017337569328) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 9445732872617296904260) (lf 4630585349)) (node (lf 15503581351) (lf 139654889193596) (lf 15503581351) (lf 15503581351)) (node (lf 178125514752004) (lf 1112519962998456388) (lf 178125514752004) (lf 178125514752004)) (node (lf 7449960495) (lf 8560009907512451268628) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161207443) (lf 10201686040) (lf 8560289170271767347292) (lf 14161207443)) (node (lf 1071953480082833550) (lf 9372080982320913285148) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698602707) (lf 5903597689503081414664) (lf 14698602707) (lf 14698602707)) (node (lf 2072821) (lf 6936768489915630878746) (lf 2072821) (lf 2072821))) (node (node (lf 10404224882845128286226) (lf 1035935127954047016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543145) (lf 9150593983432754987092) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928845) (lf 8117450172732132589576) (lf 123709890928845) (lf 123709890928845)) (node (lf 139104664527037) (lf 8191201133424225517600) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122608365609119) (lf 102265185058846) (lf 122608365609119) (lf 122608365609119)) (node (lf 1135011022429913244) (lf 12013748250) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906709701) (lf 8781370833098833657870) (lf 15906709701) (lf 15906709701)) (node (lf 3195139) (lf 122057602613296) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3260753) (lf 127556637229126) (lf 11208302727)) (node (lf 11879653513) (lf 9371657643955939688476) (lf 11879653513) (lf 11879653513)) (node (lf 8486466154191170060422) (lf 1466448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944145) (lf 8707709960891962720276) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516339658901) (lf 12886040640) (lf 9445795942803289505896) (lf 99516339658901)) (node (lf 105564995961000) (lf 9298275998224501112872) (lf 105564995961000) (lf 105564995961000)) (node (lf 1098999269653364884) (lf 7305577260705321746440) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950943288) (lf 882790194729222170) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143888236565) (lf 954870335869190202) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 1112510063367127048) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 1062924286098538504) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887647) (lf 999887084515360800) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 35736342749213) (lf 138549740404776) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 1044923081459916832) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 882783597659455502) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326221) (lf 8560172059089269456956) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261243017) (lf 3440993) (lf 15570108496) (lf 110512261243017)) (node (lf 1342104577880981538) (lf 1134992876326191132) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 876635) (lf 16577790056) (lf 876635) (lf 876635)) (node (lf 13577380159482652917808) (lf 999880487445594132) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10268893319) (lf 702645114081869848) (lf 10268893319) (lf 10268893319)) (node (lf 11363716797751741530132) (lf 136352864600108) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1794139) (lf 8707556831907562078216) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 1044919782925271066) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361941) (lf 1135023667417153620) (lf 6241361941) (lf 6241361941)) (node (lf 35738222026781) (lf 98415820800014) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 8781650052977196253192) (lf 1843297) (lf 1843297)) (node (lf 8658083961) (lf 8781650066171335786528) (lf 8658083961) (lf 8658083961))) (node (node (lf 123705863954585) (lf 13423247412) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421857) (lf 882808889044140092) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257833) (lf 120955809267726) (lf 15638257833) (lf 15638257833)) (node (lf 3277083) (lf 8781641074365243818044) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 548869) (lf 3211553) (lf 8117459212916736180292) (lf 548869)) (node (lf 123708011454617) (lf 116560715481146) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171377) (lf 16577429564) (lf 106115557171377) (lf 106115557171377)) (node (lf 16712016041) (lf 140747018862606) (lf 16712016041) (lf 16712016041))) (node (node (lf 900812294652502150) (lf 3309933) (lf 1044956066809086032) (lf 900812294652502150)) (node (lf 401453) (lf 7084360458003596869660) (lf 401453) (lf 401453)) (node (lf 1679499) (lf 15973376110) (lf 1679499) (lf 1679499)) (node (lf 111830139851395718072385586) (lf 120956211920916) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 711654512359882780) (lf 14429708439) (lf 14429708439)) (node (lf 16443220149) (lf 1144050653250650156) (lf 16443220149) (lf 16443220149)) (node (lf 14967087323) (lf 7305631303900850290696) (lf 14967087323) (lf 14967087323)) (node (lf 16846119099) (lf 122056126218266) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186389) (lf 1117019164512288870) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064438813) (lf 1112510063769780238) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332689952801) (lf 8781713103371979554824) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023611969) (lf 8781713116566119088160) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597575) (lf 3359035) (lf 129755526299716) (lf 1597575)) (node (lf 1368103) (lf 17047289982) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 13154312260) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 84672327663636) (lf 1941613) (lf 1941613))) (node (node (lf 86871016292486) (lf 3187075) (lf 140752253354076) (lf 86871016292486)) (node (lf 61026049777679) (lf 1135017067730141212) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 1062977063395098728) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 9445795896623801139220) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349897) (lf 1144021518205829148) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564839) (lf 9298276011418640646208) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 8781442887394336833544) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768189) (lf 6936768493214165762080) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 52228882915343) (lf 105563585773596) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665309) (lf 1044933529773604884) (lf 103916399665309) (lf 103916399665309)) (node (lf 140752589652128) (lf 84671925010446) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224751841) (lf 108863462883376) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1122437) (lf 3227975) (lf 9445795923012080205892) (lf 1122437)) (node (lf 57727649128457) (lf 8264952076524132401176) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 13289021510) (lf 1630279) (lf 1630279)) (node (lf 140203773452463) (lf 792714903646765076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 13087522846) (lf 8781695135152958406748) (lf 46731190509587)) (node (lf 26941189365801) (lf 9150539910550412492830) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995510293) (lf 8117206978352254140424) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443416757) (lf 8191147086930162090010) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008792731) (lf 13422911532) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639513) (lf 806222407751811080) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 9445615746041636225032) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345000124) (lf 882793493264105504) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122608365592731) (lf 136350046027806) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592287) (lf 1112511164086730778) (lf 4362592287) (lf 4362592287)) (node (lf 2007277) (lf 8191147080333092323342) (lf 2007277) (lf 2007277)) (node (lf 3547567) (lf 8191345257408394657840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 8707854103567829532742) (lf 13355901063)) (node (lf 128105521225897) (lf 8486258964412544385052) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595131529) (lf 127555362160720) (lf 128106595131529) (lf 128106595131529)) (node (lf 8657936489) (lf 8191237155624174780436) (lf 8657936489) (lf 8657936489))) (node (node (lf 6641530511650192507012) (lf 14228676692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 434227) (lf 1008905279020367916) (lf 434227) (lf 434227)) (node (lf 12618104422856248672278) (lf 8559955857719852957704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812360888) (lf 8707745992987516633114) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025429) (lf 1008911878976176192) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001528627387) (lf 1071955126732570632) (lf 138001528627387) (lf 138001528627387)) (node (lf 105785658228184424664121374) (lf 127552476479496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140203773386943) (lf 122056528871456) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 35736342732825) (lf 12885426220) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 882803945067020336) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394278) (lf 8707745986390446866446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326223) (lf 8117459208518689669180) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3457321) (lf 8781541999571487998020) (lf 286739)) (node (lf 1008911880453079196) (lf 138550948364346) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197728433) (lf 1044938475629772860) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925227) (lf 9445723835731228196878) (lf 1925227) (lf 1925227))) (node (node (lf 3020136453) (lf 3482023) (lf 1044957166320730192) (lf 3020136453)) (node (lf 892973) (lf 900822190524940316) (lf 892973) (lf 892973)) (node (lf 1794187) (lf 999920075568562268) (lf 1794187) (lf 1794187)) (node (lf 2007251) (lf 130851816718356) (lf 2007251) (lf 2007251))) (node (node (lf 13745439023113) (lf 85766403620892) (lf 13745439023113) (lf 13745439023113)) (node (lf 516153) (lf 9298023803242437673012) (lf 516153) (lf 516153)) (node (lf 14967070931) (lf 8191075019440519381000) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492573) (lf 140747824168986) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682645) (lf 1135043458626453624) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221977629) (lf 1062947927880466446) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313249) (lf 6493920524759159963662) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658067553) (lf 8117414165925346115632) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3375425) (lf 8560280149878373056580) (lf 1335443)) (node (lf 11342766243) (lf 139652339056726) (lf 11342766243) (lf 11342766243)) (node (lf 1614019) (lf 999906881429028932) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517228) (lf 9445426601454356086804) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1204243) (lf 3416479) (lf 140752387571806) (lf 1204243)) (node (lf 105015240155279) (lf 9371909845535072895004) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731087) (lf 1153049059969204328) (lf 7449731087) (lf 7449731087)) (node (lf 8389566549) (lf 720660608143589402) (lf 8389566549) (lf 8389566549))) (node (node (lf 828750302635278472) (lf 864777999202385950) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023591) (lf 1144030867007455316) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 8117414143935113560072) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 8117360113933724549152) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357615247) (lf 123155772080156) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472885) (lf 1071955127537877012) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772442787) (lf 6936696425724523053070) (lf 15772442787) (lf 15772442787)) (node (lf 1157564759124410592) (lf 8781541988576371720240) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1613957) (lf 3244363) (lf 999907975236288582) (lf 1613957)) (node (lf 11879653543) (lf 8265006119719660945432) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768159698950) (lf 1112511167039520838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139654017630382) (lf 8560081965106489327636) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 83417800140907063963435012) (lf 1597484) (lf 9445804943405474496604) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 954873083440300072) (lf 4362477615) (lf 4362477615)) (node (lf 117112149942421) (lf 8781289765007005958152) (lf 117112149942421) (lf 117112149942421)) (node (lf 974935) (lf 7231970438291049119770) (lf 974935) (lf 974935))) (node (node (lf 120409073901723) (lf 139651063988268) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526441) (lf 882803942382665736) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811278492) (lf 8560181037701221892104) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2089087) (lf 8560172043696106668064) (lf 2089087) (lf 2089087))) (node (node (lf 8191075032088930599054) (lf 95668786282536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228243487) (lf 1112485875721568288) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 7231970431693979353102) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 8560289146082511536176) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188963496369373188) (lf 3342685) (lf 8707863110767084290118) (lf 1188963496369373188)) (node (lf 3154485283) (lf 810733698323677212) (lf 3154485283) (lf 3154485283)) (node (lf 1044945627757707400) (lf 135805658841168) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8657936433) (lf 9445615752638705991700) (lf 8657936433) (lf 8657936433))) (node (node (lf 7822230220957683957892) (lf 15436636262) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482931) (lf 1135009369000722476) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 7231817306008113594376) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 108861986488346) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569883) (lf 1116999922857476160) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004373065261234) (lf 806229005224329230) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245099679) (lf 8191345235418162102280) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881518900173848766) (lf 140748226822176) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10625756950164884652056) (lf 16912449580) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862469153) (lf 990888681219186736) (lf 70922862469153) (lf 70922862469153)) (node (lf 1908841) (lf 8191246159524894654478) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 122058407919676) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 999906875724660804) (lf 1106053)) (node (lf 1368227) (lf 136352327729216) (lf 1368227) (lf 1368227)) (node (lf 141300197695649) (lf 1112518862949941308) (lf 141300197695649) (lf 141300197695649)) (node (lf 893035) (lf 8781695092272004923406) (lf 893035) (lf 893035))) (node (node (lf 147337511141380) (lf 3252619) (lf 1071984262045827152) (lf 147337511141380)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 1112519964609069148) (lf 15906480325) (lf 15906480325)) (node (lf 2023603) (lf 8707854076080038838292) (lf 2023603) (lf 2023603))) (node (node (lf 10330428900450345598996) (lf 109961632899100) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515699) (lf 1144024268595511348) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 9445453616455050592264) (lf 16846119067) (lf 16846119067)) (node (lf 68726792364093) (lf 8781641055673546145818) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084564) (lf 85772107743256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723839311901) (lf 806229005626982420) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490653) (lf 81373390077966) (lf 141302345490653) (lf 141302345490653)) (node (lf 8658034753) (lf 882802289357127728) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8560289157077627813956) (lf 1089541)) (node (lf 11745419427) (lf 136354877866086) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 1071964470836232243) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 720657309608706068) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3383707) (lf 130857722298476) (lf 10403094675)) (node (lf 131404458745999) (lf 9150620974244193681436) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 1153057310265835630) (lf 14430150867) (lf 14430150867)) (node (lf 2040053) (lf 8560009910810986151962) (lf 2040053) (lf 2040053))) (node (node (lf 50029859676187) (lf 1144001176099864606) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362543157) (lf 1144037464077221984) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218715) (lf 7305793433487435923464) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653501) (lf 7231970441589584003104) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122606352326807) (lf 92369580261406) (lf 122606352326807) (lf 122606352326807)) (node (lf 1135012671898730676) (lf 891811142845382682) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1941731) (lf 8117288046444081840142) (lf 1941731) (lf 1941731)) (node (lf 1157564758855778496) (lf 1044931877553176624) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 1153030364848586822) (lf 4764852231)) (node (lf 128104984289447) (lf 9298167903037351002136) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575462789314) (lf 1112518863621029958) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976913) (lf 103364025614356) (lf 7449976913) (lf 7449976913))) (node (node (lf 83418980840616371656237060) (lf 13087703092) (lf 8781713150650979549278) (lf 83418980840616371656237060)) (node (lf 4362477609) (lf 9150593959243499175976) (lf 4362477609) (lf 4362477609)) (node (lf 134704470204565) (lf 6493920521460625080328) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023639) (lf 8707709964190497603610) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 864793392365174842) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 12013600776) (lf 16711622825) (lf 16711622825)) (node (lf 53332690034775) (lf 990866690986868744) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457138711704186634616894) (lf 108862389141536) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140077751713934) (lf 123156577386536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 12013797408) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 8707709957593427836942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244301) (lf 7305793462074738245692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001325701) (lf 3318163) (lf 9445777909713082318918) (lf 92919001325701)) (node (lf 7181131821) (lf 954848888547016732) (lf 7181131821) (lf 7181131821)) (node (lf 876623) (lf 15570108467) (lf 876623) (lf 876623)) (node (lf 7047094321) (lf 9445624759837960749076) (lf 7047094321) (lf 7047094321))) (node (node (lf 5838725143) (lf 16913031292) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 116561655005228) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 8117261021547782684680) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114833147) (lf 10335420442) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241394717) (lf 126457260105830) (lf 6241394717) (lf 6241394717)) (node (lf 1548349) (lf 1112496869630050318) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479582) (lf 9445723832432693313544) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 8658083965) (lf 8781641058972081029152) (lf 8658083965) (lf 8658083965))) (node (node (lf 106113677910173) (lf 136351119769646) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268019740704) (lf 1112519961656279088) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121032745) (lf 1062927584633421838) (lf 8121032745) (lf 8121032745)) (node (lf 3522841) (lf 140750105870396) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1153029265336959044) (lf 1597573)) (node (lf 1482921) (lf 15034024032) (lf 1482921) (lf 1482921)) (node (lf 9445602264933595545760) (lf 107764152664132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846266603) (lf 6936669407425293664276) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014783430647814) (lf 3449251) (lf 122060555403356) (lf 1216014783430647814)) (node (lf 3154436111) (lf 954873082634993692) (lf 3154436111) (lf 3154436111)) (node (lf 6376005711) (lf 1112518865231642718) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 9445732846229017837588) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 1035935127148740636) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023609) (lf 954873085050912832) (lf 2023609) (lf 2023609)) (node (lf 53332555816989) (lf 8117360100739585015816) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 8707908122574102265882) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1302559) (lf 10469343260) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 891811142442729492) (lf 68723570745373) (lf 68723570745373)) (node (lf 140752589668572) (lf 5903651735997144842254) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002337) (lf 8560172052492199690288) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 172037) (lf 3260741) (lf 8707908145663846449220) (lf 172037)) (node (lf 15503515783) (lf 900805697581842456) (lf 15503515783) (lf 15503515783)) (node (lf 1459212463387459588) (lf 1153029268759904324) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8523735143) (lf 8707583860102396117012) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161240211) (lf 13087473688) (lf 8707863122861712195676) (lf 14161240211)) (node (lf 1071961176731410574) (lf 7822176178857304195102) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430134419) (lf 6936615357632695353352) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 7231916395095520575514) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404368998033204142098) (lf 1116999921246863400) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543129) (lf 9298167936022699835476) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 8191237149027105013768) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 8560136014899087638560) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87421577519247) (lf 13423067166) (lf 87421577519247) (lf 87421577519247)) (node (lf 1135012671898681500) (lf 16577151002) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1941737) (lf 6936768483318561112078) (lf 1941737) (lf 1941737)) (node (lf 3227907) (lf 127555160834096) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3342673) (lf 129755660517446) (lf 13355786375)) (node (lf 15637815465) (lf 756690502258327580) (lf 15637815465) (lf 15637815465)) (node (lf 1035945575395639430) (lf 974928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944113) (lf 7305793440084505690132) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108525703317) (lf 13087801408) (lf 9445804950002544263272) (lf 117108525703317)) (node (lf 11879694504) (lf 9372080988917983051816) (lf 11879694504) (lf 11879694504)) (node (lf 1098995421161226388) (lf 666607517010395144) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259515448) (lf 107762474844186) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2214830107) (lf 1116994971498381370) (lf 2214830107) (lf 2214830107)) (node (lf 4228358203) (lf 999897532694511624) (lf 4228358203) (lf 4228358203)) (node (lf 69825498701855) (lf 1071931485487497224) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887615) (lf 1044923081460154400) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 53328528793629) (lf 139649252048936) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 1044923082466983968) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 107761669537806) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162383) (lf 8707746011679214305340) (lf 3162383) (lf 3162383)))) (node (node (node (lf 756688309476966532) (lf 3490145) (lf 15838576720) (lf 756688309476966532)) (node (lf 1342130966160048162) (lf 6862972507520915324956) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1486246157188972610) (lf 15838576691) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1007733) (lf 1044916484390387732) (lf 1007733) (lf 1007733))) (node (node (lf 14429659287) (lf 878287699444989976) (lf 14429659287) (lf 14429659287)) (node (lf 12685090997) (lf 139651399532588) (lf 12685090997) (lf 12685090997)) (node (lf 6376104027) (lf 8781343808202534502408) (lf 6376104027) (lf 6376104027)) (node (lf 17114816747) (lf 1062934181703188506) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241624093) (lf 1117015862219309152) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311931) (lf 135799216144398) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051153) (lf 9445732839631948070920) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023808609) (lf 9445732852826087604256) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744829) (lf 1112496872717058108) (lf 141300197744829) (lf 141300197744829)) (node (lf 136904835915977) (lf 122055320911886) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293467) (lf 8707908141265799938108) (lf 3293467) (lf 3293467)))))))
set_option maxRecDepth 524288 in
private def p36044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23042a791e2a3cf00b40158019004203fc8a151cd83ce23ac385848f090e152447285231f7507ae0f381d911d623743c991cf239a07b40f58929117a230407d91e70255079e0f391f1811a022c6e181a11d85079e0f388c4a3c702340af81771d890d8e174813506c524b6174836283cf079c0ec8491011a022c8d388f911ba0f640e6832d0572234432686431f8524a6046808b106b0c7418c81cc8d67023404591e283cf07640f38fc50ef61acc8d388f88d671acc462482987821dcc41087a3125a24cc379837f06821aa41f88835106e22cc38d862d12510f061e183c9125a208449b41e78ee61acc8f881d9011a022c46291a7039e155447c86cb0de20f041e48757117a22d40f3833f116e2304417819906ee0fc21e0c8f90de21b2c04681d90116073c2aa80fb039a0c641e083df025623648f3875705d20dfc46088b9115e20a40af8362a3cf023404580fb039a0f040e7855511f2479c36586f10eae47d641791f3916e22d2359d1f107d20764046819f078e47cc3b991cb03ba06640cb83770186037406f88d511ca0cdc35982fb23060fc28f9d1f103b2169a8f8d1f10b2e1e447e251f1a3e2371e4628da1811a022c6d08ec70342371a6d0c08d0116068c0d28da0a3e30764046808b234e073c2cb8fc50ef623e28f7c6d106ae1b9a8f6c505034e04fa8f5c329084547a6058813ea3cf023404580fb01ba073446a83df07b2236487188dc907722a441d51e58e82153a8f1c3d908460c740e651e1827e477e87e87d2887710ec04851dd896e13da21dc43b23b71f744168840a3b300640148213075e039a8ebc3e305720cb40e651d5908e225c3f151d390e2229c42b51d1906a20dc45951cf83b20234016802b0032008404591cd039e15c41f381cd228623ac0f688bca39b23140f288eaa39723140f088bc903f227c40f51c981960bea413c8b7104d24060f28900a38f07840f68930a38b0f8c15c51c38a8a07728e0c21f0769077646081dd118946fe0b68e20a37b02348ddc3a922c10b2616488d0a3732374478878111f146de11a85e8a36b0f5c8da517d8da20d5c8be51b584620b6415c51b38da2181c37349918da245f24bfc9910f0625fa8d8c23105712076364833b103926061f2864a92db25b43cb879512cd138e4c084e2a33f1e548cf518981c6152a431d1ab10c5208e1248315104620324c0d189130146960bf8e5a90430f848d247c78f8e208217dc2e705f546be36986f70ed107760ee88dca35b0bbc1d783490d820c328d5c8b71131223e1a286c9111d46a647a878d11b9469e046808b0ada073a8d2c08d05e21c0c1ba498192e61e644c051a39066227644f889ca3431af43a3519f8efa26028cec1e3125d466e3e288a2a3131dfc3c08966914302341789188911f092c370880f901e223c450519985de0d241864945875e25143cc8948903b1b8417c81d3903a226a0e7c1cf0652074a8cbc1ef232b1f544548806a327387c0b68e589d6b0d8475a51918d821d1a8c7c7c710694636789815f1ee5462e2d485cca3130f541b648938da21aec1a686e68f931f244498686a30f45bc3f847f3903a1fca8c2c5a90bd1460e418881d915e20728c0c7030ed9220e45b8882a2ff045c18a88230fe145f635a86e69c3b05dc70e517b8d3a0cca8bcc5dd066545de36983e50eda1dbc34e82ad066525b64b6879b12fd45d60858332a2e705b40af8e3a8f8b1f143fa50f185e243c28b8c2f10da61c0c352498d931a26443bd896ca1e31c0c878516f916e218a15fc6f70ed50af615e8327057d45a68b480d0a2db03fc096516b842e09028b4c83f0fdb22243f65167896e137a8b2c50d02a5458e0d881ad02ae1d36178836f0d260cca3a4c74d0d161d228b0c2f10dfa0dca8afc6d701fe12dc27a515d8da21adc8a2513d85e20db2212c6d1227904c636a82390b5a179a094c131063a04a2210c425063210828adc18f09a6152a8acc6c30b99455e1aa826ca2ab04bc0de8332a2a70d440fd812ea2a310542018332907b225c41e514f869e09b48a6c32708391bb61a986ec88b710c422d44e3932225fc3c3896c89b7136c34784e2a2971a2c34d84d8a29303fc097514785ea0404879514586ae1baa8a1c0fb01f215d42478034a283038c26f513f86b21bb289ec3590dd544ee04580a8a27308f42d485e6a26f1adc3725135820e15c41f384f50d361db2899c08b014e02a40418081020e0f8c1aa90f29027229c4095131884e00f421e512f8692107a896c17f0e2e0254297912b8fb244a6444886ca24f068440bc057095202723e1c7c3102d449630d8492a24710f43e0c7c11079448628786a4a23f43e413f48159152205288ec29d013d43e687c8814a237144c24951198c320a6c13f51178d6a1ba288ac2690105444e1a884228f831f043eb80929087229c4215111804a00740414823916e208a887c25d0105443608981eea217015c04f510984c6020a883c041012544162e98afaa1eb0f9c37b90f4a2071f4c880c8a70fbd43fe08f8332a1fb229c3fc50fb8ff643e645487e090ff220443f50f78966139a87ac6d30ada1e7c3b650f38daa08d419950f187c20dd2877c3e10e060dc2876c21b044200d2875c6d30c8e43a611e85eca1cf08d42f350e581fe13d212bc26704ae0cca871c33706f20fc236dc6c90db5292619b833f1491) (ReplayFast.packedGroup 6 0x5b4755523b8f9a1f5645487d4a44710cc2494fe387de3fda387cfdb0e1e3f8a8cec08d233943be17890ee90db21b4444883ea387488c0a94f1182d605fc7884be5835e470a56fc70107812b7601c8be495b32b7456c877f15bd48e6076819aa46f016491ac04500fd48ce3af82b70c9948c61f589e686e30bc41ef8370a45f05d40bf816b1d6548b634c86230bd21942915ca1b142a1dfc50b489f85e20dc2442c89f110948a60a1800f0505489e25b86a4a44b009411252238046029a910c297033e02aa891c0412245486e24a842f2436152290fc4d1099648428a9c0fb22a548763ec880903e5486e26884cb24251fae44b87eaa43302c40a1487d913a21f23fcc7f9114e20e2432c89f10c9485e11882ba86df0bc41b7521586b20cca8c1c5072305202e416880aa427484424951dd8dae4772908c6230c421a92055c08b0155413e83890550956413a838c4a1093e41c2907c18f0a95483601884928e67166c399520b8ece15da904c75d0c99481e35a874aa2b712548ad52058dfa0dba901c4350d4948061a8841aa3ff049419951fd88ea47a28fdc121010147e602c913aa3ef131407647dd905a1f72404c889101147c6454886aa3c7128483051d78aee15e48e7c50f09ef1b5c27b51cd8a0e15da8e5c5070eba165c2bb51c7811a470e05b9164a357022c02c80a6a33b02dc2898152a30300e404951178dae1b4c2bd50e389063cc636b86d30ae53cbe19186a10bcd36b62ed864a97cb02443e987d5114e22a43fc87cd027e00240384bcf807201c24cac15f116a02c48f047fd91121ff2399c75d0aed1c9e39387330d49263602f846308b525ce15c865092e3011c03f4417880a105c19949638902121c4afc2f505e600d24abd09f0b1a3d9a49bc5db08c2116a49ac58b205524ce3ae87ae926306ec2ba492f90be21bc25884750a5910ee020843a920b013424a84d3088922d601f81710121221e0da81b9066521de43b888690530d540974821891a15d23b6c10309e90fd636983e123010f06369876c86db0d5c136430985de03741a5830c83cf0bc41b641dd83ce07742478487003200a40ad8be521c6467418483010772039c410812306b23cbc49486e90a9e3f1449988c486132f941bb81e703ba022c5e783090ee6255c497893507820fd441788b7116a24c441489370d961bc43aa86370c862412498cbcf12ae24d40ad848f090e153c88b893092af0c245e790e302b6079c0ee848f090e24cc2a7820f1e5d24ce0ee808b126636b479781a70b2e3cc2499c08b0b3616740b68dc5034e3f1a184cbcf21c6079c7e28309126604d4374882112ae258c3c6895e8dd326344ca89710eea25ca184d19d17ca056c00c80290da21ba418486b901dd26563c0878d13292f3e8718bcf02da3eea88bc5271f751f7e03787df114e1f2a797c16d1e5d2f3e8ce815b03ce077424784870a9e154426a91ab0b32165c2b68bcf222e3f128d5c487091e056c2a8919d09aa153c0f3808d0116073c2ce8fc52356075c19583e7222d46ae7e281e706621ba48d351a9863a0c640eb51a7a35223c2499c92f126a1e34499519da1c6059472451838b32153a88bc6e92371215642a847ea1c702347614f91907621625f2c08d17ca3b0a7c7c0411e4f024c721c4b11b7f1f74416885e97cb07745f2816b1e4d2f96243848f02b63e3c2a8854f02ca079c00c8029011616642ce8fc502d636fc5f28f911c86069c26a91a9118a23c40fe86e9069a039a1b6c3df06d93e3e0b6816b1f1d23461ed841c8feb1b4437441e783ce02343fa8fc511ea438c10281ff11a22304462840907fa445c46c82f110420dd447c86930d161dd437488f0a22f023409a8ec2a1c723d43fa8fc50f1e23aa75ec0930fae01c43e7c8970f9d371e478878b11d5241615e892a8feb079c20888a111ea2364468890503ee1fd41c488cc8feb231420888d1091e02340458ebd1b7e1fd40d388f11f221e942bb490591d623d424784870a9e2304293838b1f1d1fd635486c90822228446c86f30ee6077404681351182080445e80f3068e1b7c44d88a3115e220445687f5022e030c0cd851b06c21c72468c8a111b2023410281ff118223141c581351d791ace15c823d0c91079e79681dd83ce23d435981dd03b20ec446884208d6747c40ee81d9120a1acc468c8d103ba07643d083c71b8d24168f188d183ce23d48f881dd03b21eac359c6b311890f1e2478577120615ca0f5d1ab116907760ee81d9078e07ac248864d120a23426d0c6d1222d0f1e046808b23ad07760f581dd11ba3f140f3848f078e36842bd88f90f021b5c8e588f1238e23d21e3c937126a1e0449986d1238e472a0eec1eb091e467446e91cb0ee6079c0ec808d1b8e23140ee88f50b2e0f1c0cb819907561e9c06180df01ba0ddc46c88f111ca23541a086ab21c6460c17d41eb83ce07640f591a711ea1e7c0ec91c30b4d471e1ac9116920b022c482519d8aee371a482cdc3054a3f0a481c08d01160f6408381cc920324044b391c7120924068ce8901120546760f6919c83d7473c46e41e783ce23ac0f591f7239a47ec45e51cd9b8e47dc0f581e703b247e48e64dc783b2023404581cf1b8d47ee04581d9011a078c462892907b2106c0e683a3065a233446c82b904e223428fcc35123ce037c09551f783ce1c2c8f1c48f090e)) (q (ReplayFast.packedGroup 6 0x3a407780fb26630d2c097532f80a601ba996d2f501214cae089806ea653476c944532781221fb43ec53018d764c02992c1a711014b0e02392c2a6470094989532181ce1b1c07451ab837646aa98fc0a9110e46aa98ec59d0a9d4c6e97a8092a6331f5404953178c3e187435253158366054a8f6c0b102ca47b2989c2250b8e0c32069c02f015e089417b80d2a623113414b85cf0c954c3e1439180a61b4244352861f09254c2e30c87bca61318644125307885e125c24953058bce1a7c27a5303a2ca192a980c34d0fe94bfe05c84c281e311348ea910a81d703c400d80eaa5fb460491d8bcea5f706bc05652f98a2a1a9297bd22d056602a40dc81b5110e095c20982e2a5eb1f5c41e843ca4471cec394909124461a92979c1af253d47a60b291e8a5e34bb404852efa4760242976c7d70f9e01ba96cc7d322024b62975d10322154ba639786a497cb1f6c3e987c322022f92973d2d925cb1f84971c7d501294b863e98096a5bf1ee43db86f70ee14b761f087030ee14b6e2d485e6a5b30a6488552d7895e0a9490252d5814e018419952d3896e13d2953c4af254d4b463fe847ea59f140c0a1526d808e097416f925305ca0ab487f926ca59b13fc29650ff824e43fa965c4f102154b263ee8090a58f022442252c590861f2a961c26300fd4a96399875d25494b063ae857286e31c1c1b852bf8202041401a52bda20202723f2c7fd0fca027295dc1b102ae0dbc41b869b25731a2c26f8550a56f1c2c31752b58bb6115a051d0fb01454ace02f8034a563123439952afa4ce10f2956d25100fd4aae40c8854a553097c17252a780a64472952c48d0c914a8e01192510606110407652a18832084294fc18124f14a7613482e2a53719442bc85cf089f13942275299855e0dba94bc21700694a562818140a527133c352529188320b8a947c17d007e025a8b9c18122e54a362dc85cb0d494a2e2898732a513131c21f52878eba1ed2942c11f04a949a60259268a4ff43f4281927f027d4a0e27f87bca50343f4281814324ff00443de52198a06486293ec5d3089949ee023825d00fd49e605b8152a4b3100492c52778072024291ac121246949d6159913aa4e7095c17152718a0a2202937c053013949b692c807ea49f046c0918332a45b0acc055520580a6027a8f0c5610f79476603280aca2e702dc07451638aee455638183e106dd450e0d391ed2283002404e5133805e039a891c599239943de2ed845aa0e3019449b425584aa0994199504f80ca029a5f2c09f001609fa45bc039249d22be0469162915b03ec8aa48a980b244ca453c0fd2285225e349922c912b06348ec4881807e4782438c42722452076356881c90cf05948b947578d8e45022ebc6cd0bad10fe213843e8873109c21c443d884e10f2273c6cf09cd1b7e36790f68d931b2436f46dd8d921b72370c6c90dc113a636784e88d971b2c3ab47598d961d623a9c6cb0ea51d563658754889f10a4227444988521122226c42908990be617382f885fb0b9c17e444b8852112a429c18117c920de1789204905b413c24e9070905720dc41547f7906e1fda40cc82d1031200641688008fdf20b43f747e7905a1f9a412c8a910490056454801490a3220443340b3915e02ca427c8af1159206e45b881a8f7f225c3df4847912e211a3dec8a70f791eee45387ba909b229c4384687912a1a1a23fc85108fd212e427847e904b213423f47e990a611fa3dec84b08fd0c56412831481671fa405940158f7a00523dfc7bf00291eee3dd8014a36f023404581cea21712a488551b38daa46da3b6c4bf0ed90afe36982bea30b0d5c8d951658daa46128a2c08d22c944d63699134a27f1b4489f51378da244da376c6d10dd944e63689144a1d31b5489c4155811a05520a8c08d02a1055e046815682b302340ac445f8862117a22bc43108ad02b604580ac8ed31b4c3b44a49868229221bac2f106e90dce17883728ee31b4c3b8476b8da61daa0a9c08d02a5130e21984c28dd71b4437546e78da21b9a372c6d10dc9111621784448edf1b4c3b740c185ea0302186c2ef061917a636a85e8a1cf1b5487445ed8daa17b22f2c6d50bc9439636a90e68bcf1b542f345eb8daa17aa22ec43108b911662188458814f022c0534f2f8dae4392279c6d709e513ee36b84fa89eb1b5c27a44f98dae13e234bc6971e5d24162178904a2bb181c8ae4889898a152a43ac88910e947860b280b123c2025a935c5e3048149a619981230606039a933c83b0f994246285909097cb022c5f25265855645aa052c08b035e459410780230176100420980a524c70aac19952618b661704352525f8a0e1664498525d8566192a92dc25d05b5492e090924aa4b3104c928525780ae10a43e687e1108a01bc038809d013e112c07a83cf0452493a92ac7cd0fc201bc04e810d033e082a928c05b24a1494e20082b105c5494602e8332a497492c074524f979e01bc1a18822a49b141c2cc8574a497008c03f47d1905a1f42924c85901131f540484087810e005c044524788ea491638b852ea48701545e740a98116018c15a80a8a48306fc19950918a121a92827d04f094a129c848523f8332267a435c86b1152201c0f8426b84d60cca757c17502d63aba903c7b5240e1eda3fdc8a90ff5470e0458513038a470a91ed23d02be05dc769523d9e76) (q (ReplayFast.packedGroup 6 0x13aca5bc0bf098552d60dd904ea967477c04854b1880e52be12d82e4a7a3141c2cb93d08dbf03dc36f54ad86761b2218ac03906294d1e0339346a957450c3e954a981f615d2a53c17b02e23d02a52c16b22850c5602984a3062a01baa51c49d28695286017801d01d9527e12486e1901e1b82a4ec36f02ad526e42e84b09c87390c04854998862124aa4bc15f286152560328458a9270d4420f549181fe13da906d20d02ad0bf60e982fca683055c9a08152a91f161c258548d86f627eaa45c4a92885522625184b0a90f069c937548582f6024259cc6ab0d912c261c98399070e2c22570cae115aa29bc1bc8a7295ab2b841be838315c52b4e59c8ad50be22b4a7ffc28f05163ffa575c5db0c960ae403284f508bd2b865388ae1071e2baaa37c2f105de51baa41c19107752bbea418af515d20de45775483a9062bac1c28ae2a9070dfc1c88ae0a90303ec0eb547f807a4abca3c40fd81fa03e401a547d831e134c02680eea8f73e442585479807a01baa3bc4a3013d51d625187df80a61f7c04f5473832251c639c854ca8df064420887390771450e87e9101095a450aa36c5b121214cb6020932ca8d7040c01a54698bc2117aa33c101006921ee8f9887aa8cb128c050539d8d5a4e723e3c7c71165518e41388aa967317dc2f98b388f8301043e0843ea8c31b543698648a8bf014c038545d80ce116aa2dc04b01cd5166213817b0875515e2ff86eaa773012c07580e905de4ee2a2ad25101094af602992bd0fa5514e0cf8574a8a305b4281813ea25705f4a1b912b0a59513e9ee885910764a222a9c057089915362a684830aa551361f182baa89715f40f7544980824fda299d1290a65511e20682e0a88b06148a2544380ae112aa20c513036615d2298c04908c622a206ad21901aa0e14298543f887e21b6436852ca5774aec0a9543d8072014c902809d179e01bc1e780f3058e08a445b543b824a0c0618080e6a873185c1415437807e05f4048543580aa112aa19c16d28630104048542f847a179aa16c51302a908de01a895f046e0cca37cc6f90df6124aa15c359025d50a61e88754a84f0adc0dc80aaa84b119402f90f6a84710bc24a8492a2731edc3da86b52271508610283ad083d507e032913aa83b1bc43aa519b8d56045c8cd86c8a8371dec1e483f2a8331a2434a84dea82f0ecc18454158d820c22a09c0f30196045aa08c61b0c69503e37b83c0a81b141c24953db80020242924c42927b522363ae864e910b05dc92493dc8cf719ec4468865910a2194a05c5d70d0a139a9cad39524f1502602a803d0f9a216403784b103d24cb2a03c1bb042102960c280a4a80b0614286854aa8070a5c8855401891a152a9ffc06122a14cae36e91a307e14a4e2cb92c0807700ec99544d789ae4a4a9fecdbf27b94fee9ee88590faa4fe601c93f782ee024218ac31509614fd695e87caa74720543ea8617051e209404984fd000a4e8c0ab4139902a1f5430b828f104a02540498139000a0a0a9f9c181036649e298ac51326294fc60dd80a6a7df06ec10753ed8d3e18929f5c61f0c3a134426586a4a7d3440c96b53e78b7e3fca9f2c41905c94f7e25193df09614f8e3f3885ea7c3140c3de8856a7bf215c880926ea7bb163425853dba4fa184442543158fa2217a059c0b306294f663ae8578a7a712749e953d780aa4bbe01c92eea7a31cd42a45319893a00e498c93d0a7ab211c42d53d180aa1f3442293d0a7a7015404887d30fae210c3e793d1889a17cc92153cf8a0620929e6c1bb24594f2e0dd8576a79348b415988870826096c16d53c7807e024a9e2c5a908b54f0e2189212a7830d2c09553bfa202205a9dec51303a94eee30d864ca33b07148ce53b9816a0cca44fc6fd113d4ede12182dea76b129c98453b38392029a9d8c83b08794ebe2d486a4a75b185c3de484b908e212a9d5c61710494ea63ae8648a74f11c448253a58c2e09fa9d1c35d05054e860ab933702a522a602f845b1152116288ec4af22394e7e263928910da4b329cec33b0db94e66152910a81a34e64068539b8a9e152c35f86f90d494e66004806ea72f02c49b0476b8e060f843b5539587be055a944c04325114e4e427871aa58b015401d927d258a4caa9c8c1a124dd4e3e2318904a71b01649318255024a48da135c25904d54e2e42287d511694e26282938789561ef29bbc05926ee4dea931c0a724c644ea9c2c34b06194e0e97a8096a703145c1ee836ea6ff0ad415b8332a6fb133498b537b80b249ea9bcc1c903960cca9bbc0a72276049408e926387c6498a9bac04700b2443a9b9c4bf09ed4b362c192cca6e3062405b8156a6df124c0ab870506dd4db63e6936b8faa49da9b4c19f01594d9e05c936589d6130a9b1c21d00691a1e4158686a6c3068c282813ea5df05c4977932aa6bf01840318332a6bb145c28a928ca4fb129c93e52418386490299cc0b724f2055c0e19338a6b745542bd53598b4e28ca9abc4cf25194d5628181a10fca04fa9a9c12524a14d46908911aa69f13bc261534d886244929a5c19f01394d260238080a68f01a41995343895a4d0a9a2c129132d47f68fe809ca687069404e4acb959617dc57e534187be0dba99fc057095206840af933d813a440c048533b8c36446e046911aa67320dc2a8533787be20da99ac28f10e14cce231804d09a6) (ReplayFast.packedGroup 6 0x1b2a976c3dd06e90fe63c883f8a57b0f74326525ba65a40a28f3c4a3257a49da495c1a7125509f640990fd050209f423e800f0285479628194d323be02528dec9090bee2482481c08d0116073c24789030f561e842b9519f8e72153a37ac6f50d9543d60d28f0692ff467c4bf4f678072014c9b680709c730a1c6dac28b1f19225635d88949b2f0f6420f490183b246dc4804945869a0c3244ac34d0dd51fa625487e8906312442438634811f023c4664307852e0b8a047c28b050e0a3c44a88c1011e22f41838f8d05160a3c04788bd112a230414383071fe616fc7f88487092216fc31a833f0d82087c1a486eb119217dc47843b3a7d249da19fc21f05c90c1e17f830507660eb41d3830711ea237446c86f3067e0f0c4a283f11062213c38f871b0a361aa435788f111ca1bac2e284da928b1dcc4a24895811a22546cb8f0502fa38e47134d97912a05b46da816b1ecd22560468d97112a057c71cd1e51199225604688951c724c9c6cb4e3982d605d47584895a1ea365c26986c7098a056c047808d0116225410982090a7e16642ce8e3923521fd40b591a7060a3fda44ad0f51b2e13340ad808f05de123c24391bd23ce153c44a88cd11b20e1c603828f1fe61ca4a6651e7a37a43d46cb84d3098a07fca878e38a37b0e844504e39811a47943e08ede9b2f43d4363808f011a38e48de91ad233210346cb81dca37b023471c815b0116084c104853f0b3216748d487f5237a05948d38f0ea37b469c74850f582b6023c2478487011a006401480e90aa21b048d690f51c7346f40af81651c7146f671381711d6143d60ad8487091e15442a58029003203a4046808b041216642ce90f523521fd48de816523723c3a8ded1b91d21023e04780dd23ce46f446051e7a3ce023c086808d0116369c758812119ea00e402992ed23cb0a2c92d51bda3ce023c0b5816d282a46f49938f67091e023c06e80e3090e152c04581fd0b32479446251bd82da05ac8f3808f01ba038c24784872a1a152c2a891bd060a3ce40fe950f91b204d4462550d821a3d940908d630072512e02992eda5da024aa0ac08f011650528f3c08f23ce02340af817524b550561828dd0a64f0c1479c525b860a3b428f3c08f01ba23028f2c28b060a37440d38fee9ecf0c147f64db582ca05b47434d97850e233209dc08d0275252e4a58db5034637fa4a5c1a703423d9a09dc195040650540cd408f85ee04346cb834b0922123c243808d011e389c77b803f094604ec04887d30fae1f6488087eb1012033c06b800929a2027404f8ec3033e0a5c1528f0d129604ac75880ff26863c1c8f3857b0afa1d740f985a71e1e0fb43368ed1114e3c2a4a5c4c5011a2efc713834b05de123c243894b061a1a3c34586c1251a3b7c2638f050aa2080c2a4494b881a087c16e413b869602340ad817102fa05ec7588f051da204ec103859d119a0234787828f1e160c1c3a089458fea469a09dc08d091e121c2a786c10e821ce47858f0f0fea0a3c4a2894a811f0bdc0868d97264e39e4251813b02b6057c0b5816d1c72395c743808f0fb61f4c3e1910123ca3924206944b013a014c67080a1052e496aa25c19f034e3a242cc820ea3cb0a1c14c94d10142002c09a827c811f05b4743816b1cae1244243808f01260a3c74688a78e8218d2047c08f119904ee17b810d264e04eca1880951cc60a3c2e48e8c82770bdc0868d97264e39e4251834b0fa6440445391e50012004404e809f02761ef413988cc914f1f4c8a18e890fb22024086802d005600640958e3901fe229c0d0944aa3cb0bdc08693270fa64794746828f1199479617b810d1b2e4c9c73c84a3119a450c74490fd22020a2c72b91e51d0e140c0a1827704e21ef4006809ea3cb123c2438599032247926cbc08d0116365c6d39327807e02c40b29327019d542e1478096a5cf0a1c973541581ba123c243834b03220c34a0a86c70a91524621884332921542647688eb0069541e3ce8da091a30d4c3d288d0aa0b008c05355038d721092a80c761037a15da43cc7e710f153fe0bb8094a9fb011c17f826104491cfe39f86a4a9f7019401a54f98a9e152c249873f0e5a13349015487895a521aa7bc50306c204fc0079220a9eb070c05b936e9537164454d510d82e64432a79c3e9077d53c61b08619250153be806904529db0acca0f53f5a7ea01baa75c19f021a08327efc28b1fbd53a605b929f0a2a4514a73d32109b203a2a72c19f07d207c29e4c0a92791538e012813108b5538602f845a88f716a42f2447988f2004423d813f06c21ffc402c7c3050504fe1b0816f0285026e0d081f1100e20143fd91010142026c23a8009027d537e05d81ad02a553761828224a9b7061c8ce54d9831a10441df54d784a2085c11254d5816a047407654d382da04faa68c299013d533e12e82e4a99b171c2db86a4a99707e482754c98942127c81d5409893a5022a63c34b01c604b2a62c03d29874ec442c520d811a145c1b4920ca88712a4a215311850e024a3f4c0572202210c988809e88ff185c146836108fe1fa43fe87c30286003ca1c54c18a06058c09f524582f2160c27f9244a97f05d404b5221a1fa204c0a0922104f9514e01e843ea887210c8808057288602742729452a97b0154226488982b62222a5dc10709e94b260bb886f8a5e4b2443754b98a26)))) (q (q (ReplayFast.packedGroup 6 0x579e14b941eabcb0c141db452d82c614b2af1c0fb01764512af0c2b7039602b2aefc3ef0b1207c2aeec0bb02b1576e2868550abb317748b555d786060892aeac0b7030e516aae9c50d02a955f6289957caba30c14095539ba736124aa26d04f289a507aae7c18b0a9957360ba81f0a9eb1434a7a53718a1a4dc2ae5c3ed03e13ace0458059008e257a70ec2af01560f64170486790ce38740b8817d1d6538764338e1d1c514d8e1119362ab930674abe8198a76701849d955c78a0605b429755c5815a008c0ac55c38da61b5c0dd857aab830c140c695bcab7f10c423688e2ab7b10341df55bb8906123431a55b980c6498aadbc065209e06d49314f3b8daa1b5c032845e9e2f06bc0aa4e3b9c7605ac0bf8f169c773b640b68ffc9c6338ec0bf817d1c6138ee79d817b1c7556d67a1817f1eed21b6263886d251156ce25b84d8ab6305ac0bd8cd2a57306bc429850d030a45140aa8023017e56241b788372571476e04b91db087d2016020816b06c2201404b5589855e06e40564cf98a0613fc67c50c18942127c860555d8cba19848644d53894212746a9553f8afe162c6bf42678826099c1725237824248da6a6c49d093e3532082c2b32b02509c30d864d020a0b8434e84190781519ea9f9288a71b345c2c58d0c9eff12643a09589114d22a62bf858b1efd1a5e7b9817d1c7901ee03d941f055e0aac827843100b2022c022955d246e257c092938d2ae2099636a845e80f7507c157904f2a4601641348265115201ec22d84590d2e041c87948a984ca09a4a0f82af0556413c218952300b2022c4af88a92ae2117c36a813128cd56be2348082a61b126498655ad894e50d2ad5c2b32b53186c90455a7851634c2ad2d4c3291d568e24f95a18a0a1ef29c3c4ff0c324e1aacfc05524f9567628281a302811fbe3f7852eab370bbc17883bcab330bd41788156ab2f040407d945aa187161c2c890c2ab2b07140535593830a06bca829144ab23098403f558f8d86137aac5c0b7030e562aac6c0b72b17012c18280eea5f3145c97c55878082561aac4c48d0a9d561e97a8041262153d604591c7031253d2ac2c1b1252e49a2ac1c47308b556060dd80aaaaff007c0198224aafb02dc0ac557b876e55e60c18374a5ab221c96a41058566186c92e92750c9a0b7c17080ab020a0f9c1a790f2aaef117c23755758b4a153aab9c197076955c636b8107066555be1db8147077d55b639b940eaad71f4c87e9369027955a624c87410322460aa33c0590116095403d9466aacf104c172555d823a48daa90c17526595456a968856a9e310f4a73cf912a653cf608194e68ef71dec79e54e9830253a29aac16f29e14cce0b19354a47b4ccc48251e5a35e48f219ec2d706792c260b691e487e71e341f94ad596122b52a09c49d27b94c962829324a7a700e49e9519b868e466a19cc3392825544619d9510827f140c09f55018b365402a5fc7892a2911e60098478a90b010ca42543b807252faa10c04528754b2e1a49420903b019c96542e785ce20722d7c5af2ab9535e1ec9520a9ab0114a6a5473808e535a2a9c4a90aa51bd61e686f4a8af1ae4a2b542b8b3a51ca945c0ff285548660d9928a82d305a490c54178d82505a3b6c6d70ed9461635b9184aacb126431a55639476286c3c68a3c914f12644535561881a0b92884c047221120163ed861910090ba617482eb05160a0aaafc50d030a153a160c3d7058155763828624aab71f4c4268566a3a7474c2b354e781fe13bca735559808a04848b9555785da0ba4967498193021922aaac5a90bfa4392aa9c5072aa316642a554dd80965372994c041265250daaa7d24f28b5222621c888928615536213843aa38f06248e3547980aa51e2aa5c49d29795526286818b0aa14e7e0b9939eaa8f060c1b281b102a14a16aa38081250a020aaa3c05d00b643fc12a8086aa8b06cc289818302a5550e30d864aa3f701148fd5541824249ea887c047221d54fe8ed928ea22b01242339114aa7b0114925553b852e481292ac05324a954e607988b6aa6f036401a45378a6e124aa9ac10308bd54ce24f857f0961523e24f948eaa63014c9a1539789fe14ba901c433240505760ae9396819b033452247ef88ea12c2068c58d007a131c0898173125e1f443f780d0aa5f1ae437252138fd21f2a29ac42f099614d490953b7852e4edaa96c42909fe12943de52998a2e02ac94c9512a7e7144c9f9549b8a5a127c894949aaa570124231844486e320e442091010fa2027c1668070829f053c1b8552982aa056405b819caa4f128c9ee5525895a0272a91c05924e954860fd9492aa2354440e9939caa2702dc0a85297886201a494b541b82fa05ec69744438886173424c84e0a47b1dbc1fa83db07753cf6378951328353ad60468eb49d573aac0d38f3c8e3b1bcc38e522f811a1b1e917923c81c71b1c07193848277037409d43c7891e0f1c0fd8576aa3f0d1436e46b38922022c35982bca3eb47d43ac551d81ea045aa8dc8b1113a1b22995c7971f890cf619e85f70d5a1e5c995551986ea0f7416e551787ba0ae2a8ac6a90bee1b721f9c3410d520dfc37983f32a27474438d55118d5a0be2a87c7a906a63682a86c92901f604baa69c0dd025552b606e81949b3f02340458daf06c2367aa0ac6ad29594fa6379892ca6db0f943b753278de2) (ReplayFast.packedGroup 6 0x4cd4020818d2b8210341da96bf2e761cdc3a097350dfa2e34a6682e505c202e4127954eae6b5cd46ad90872e065cf412187cd1ece20ec0b6843f1dfa1314ac65735831a010421e8841107a1f4442d94892e6a5cf602097030486517ab9dc0411b02329465390951c2a5cde2518be3a7625b025f0d335008216fc21e8839108244043e897372e722f8c6898f6117c2128ca1e573984be5582b9bc25f266a55846dd568da65e128ca44809d021a15f4b4657359ae2162c6c253b7a8be4edc902573380a6517c25193b7013d5cc634a84d8ae5f13342a8572d84860b72b95c7cb24855ca60d28816ae234404b885353808a020c9a98086ae4f5c5416f82e507ae4544a4957258d6e1fd2b91c3db0c995c36156970cacbf0bd4b2f572182e2025ab8fc18724f15c7636a86d10c195a7e020969eae37103c1725719aade5c5e1ba83b6ae2b0bbc1798224ae27103c9545711a38e067c40b570f86660d949b8570d85620ccab85d5272e1336fca245707ab2e04bab82d10b0c82154a6d0cda10fea1ae42a855db880e0b8a99bd1c726e24cdcaed565b85de596ab81c041060a5374017843d28b6210408687d1265d5c06032824f0bc649923f7c7170fdd456604987d510b21f4c88084a3289649bc0f194888433012c18294dd005e08648ac80eeadff05c499656fda6e2133426a85b506d21a92b7dc8430fa55be6056805125de39c2aecc0632bb15bde0b596f586c250e4007813cade7103c16e41db8946216442b885b0faa44043e7927724de076c99756f1881e0b82b77c7e10faa5a1a915c10d2ba91e1e3a7922b0f021e1c51856ed84ba011cad756eb88324a72b08c6890d261b4cb0856e983060822b73c84328693be60bf816b1df15b96a338ba6adc7195cb70c65320f94b869c3817f25c15b7e82781b52c715826b048469023e58e2a4fc345293d5b7620682da95fb2bfc3c08afcadb7176c95a945d0c92260427a869b07815b6625687bcadaf0a5c5f256d5833e50b206bc83f0fda035ab69c6c527094b4628292d123d95b461219560ad9f1034a674b6196c62d8419956cda68e13c422f56cb8096048412e922524f55b26b5e8ff6ad8f05ec7fc51a5a34a3a529fac05327e95b16369864ead87017c03f452b89fe14aa00ec02f003a03bab60c7cd0fc250f2b5fc2ef05e20ed2b5ec17b02fe3a6ab5dc18f24955ae61819346ad6f4964a6756b5a4d206c48e3554f87ba553ab59c17b012d561628694df031e012c046850d253e02dcac256b180be443ab57c65721655ab636886d30f6d5aae4af90fead53017c23456a7851e4602153c4af00a61f4c3eb91010f9e027404f82a700dd5a9610980fb041d5a8e1c889e2aa73481404e806f053e0a84a9c56a1998e05fc65f50f7a0f2131c73c42578bb643dca2e968f04ad5a7e257969d854a2f965f28092ad374be40ac5283895a4a0ab4cc0930fb61f4c3e191012caa027ab4bc6571ad55a5618d82c2ad2743fc95656918cae333a87bc5db21ee1834a2e80690dc60cccb47c2b10ebe193ab46c19f04190a9e07983cf054e22dab45c6571c0909f61b0816b04fa4b82b44c7d510762222183c243060d5a1e1478092ad0b08ec11b55df82be068caef51db808215242a784c502b6476ab41c50d0316153ab40cceb098e35d2aeac3052ba9576e0c495daacff0594048567dab0e4cd47e05623a84a588ab3dc7d7107a59da069c01b01a558e602c9635008e46ac2188f3b1d6658e29cbc583272d573e39c95ceacf306ec952531f80b258d498f5677808210f2b3ac189233959ce39c85a4ace305ac0af8f40a8e3064ca38566f830a574ab36c41103060832b0dc0b52c3559ae1ea9669874a20dab33c18f0a99598eb318e7eaccb06142868f16ab431294ad05663a0a23d7c9eb8d5aa96749048ec536182be52cc9b05661886a086401a565f85de03b29b0c15f26c121ee365887b0b2559760c8854cacb70d241995659893e435ab2bc15f02ca38faa26c06508b6507c11e944cacab002c9d2565381721362b28c5c30d49593ea5a8d48ac9b452c1ba519b81e6466a9f0c61927c1592e18180eaac9313dc2bd426ba1fe09ac03f56478dae1b4c2bc564590b254ca0dcc45b209e177c0dc81b52c8709ac87f8086ac831c5c0b7852eac7f1e8415f563d835e5112b1dc0e3061a1b042a65639811610c4a0f904f0372221c11b823d2c6f1db422f560980b258d4023960900fe10c479d904f04a23acc4435635808e049cac8563387ae1072b18c4b71e5e039a2fdc5fb08bd58be0898e78ac5b00ec73c562b860a5374017945aac53184425387bcac4f0f6c3b7562589423f0ab11c6571f8553de0b794f68a6714cc41f56218e0a0dcab0fc5e308bd58760b083612b39586e05b81d0a2931db407780e906964522b0cd3650d49585e2ed845eac2b1d8c38456138c8e117ab08c74b0f61583ea12960d8cd641f2afdc1252bf5582e40a93a4ac1302049618468ac0f02ec01a5605901e1b72b01d3dd21455806022811d016a03a28fbc26104a20cca057c0af23ed57fe0c38156abfb03ec19955fb8606516aafcc11d016a042a0e9c1d3282911fe281816f08fd57de3348fbeabeb199433b90daabe719dc85855f18b0e255aaf7c3dd0575575e02382612bad57b60178224abd70adc8ec5505838a54140ac55e98eda00d2296c5030a59)) (q (ReplayFast.packedGroup 6 0x57527fdc499241d11f6ad88ced02ca336209ec13d0282003c23e82829daf3b5c0b5817f1e293b5e76b816d1ff54c6eb388ed702ea3ae272ec473135130560c79584818f031c4384baba77a055a21dce8d28ce428a063c43b018e5b2c9964b8fa94e38fc0ba8e5c971b4cd47b540c7818e4cd4b678ce8818f10ec0449335171e031c60a8d68818f4cb46c48b8d018e5c0c0bd8fea818f4cd4b7e815b008205ec063968d08322ea63398ff6818f109c063843e971b5b04206815b03b24cd4020842709465a3421f80c717522eac98d8e97171a1494a44831510b636e43e7945e818f014c063531b80821034b46843f098a50ac99a86731d4d3d0618d812c9827096c127833296e70a2c7a0443b811217bc99a8b73265a10dc0ad843b19d12dce5b98b8f011217bc609514183424504a604c13a636304ab83d70702ea05fc7ba57079e8205dc7fd531ba6364cb499a804102b65c1c957973cae0f344c0bb8d72a6370c1499a8041086e064c21e82191082090c12d87dd0fa2517c0488d1302be33f48e397072ba92dce0448b8f18264cd483f84370bde063421d840d266a01046b4968d087910ee12e821881132dcc21d80891d164ca48504c6d87ba520a5b9cb73087602246369745265a39fc0b88f6898db010498d8b732e76022421d8c6d2e8a5d0c996817102f63cfaba2c8712e820a2c7f85001a00219847fb57438516396aba0c191081a1d041df821f2ac15cfe0bd8dd4ae7710ec7004b7388762dca59ec78916795cde39a96be887716fc21d5735893a12c2b87c23704760cca063c0c9018e4cbcb879474ae5f0b74aa8c31b2aa131b667d8c6cad7f1264add8cfb0a9d573e1458ff69a671274a6284b0887721c499a907f01125afc99a9329182610ec8514c13a66a33a221dc08918262e3c2518d3304d24cd402084272d9610ec04884c50fa61f548808859291215f47b5859121725bccae782971e16068405056cbad7e4cd40b88f6a9a67304c6998870ad834cd483f4d3384d24cd4ab08ce985163fca609d3351ad202246098b8f182b014c99a96bf25de3daa609c87101122e3c99a96cb18263a047f5817b2659304e9969335182634cc0bd8ce89827128c99a8041084e014cb81817b18263054b60843f0192031c99787df2e1f1f341378014ad8320ecb605703a66a5bf61458e5cad974cb499a96cb20fd5a360298839108220f488087d110b65a32b65d3351ad2128c206933500825afc6418c7f2d82097c41d82dd087e0a5c0649474ad7f4cd474656bb819210fab54c16d22855a7e1b08476ac07526423755e38b22418aac6c16b19e9554618c82c29b730d0c0299205013a08a46dc553faa7e35bc2c28d76915f22bc0a9554f8932064c3a088a72b76187cb9794cc88ef11d423b9228a8430cbc16153e78a0e063caa8524b82ee05fc6d74b7b83820cca5bccb7916f61a928bfc48d0aa13e462508e12811302244384f7f8c325a7a6ebc0452d7536ee02092f5230136e607983cf22fd362699a8d6881130a2c0444cfb82b64cb2653d153077d31ae0af8f14971f4cd47014b73a66a42c2414cf7502da3ae2044c08910522dcc5c78ff118d641f4b858ca703264282653cc6d2e164282636c041087a20f442d94890afa3dfa635d335212a097499a970b218a064c21b8218971f4cd49f385bf171d0ea61d480ee971f4cd40208b8f02b6064c04887d510b241fc2519602971f09a40229335171e31ac636830529ba51cc017932d2842039c0af8177023a3bfcb879088971f128c5c79335008210f47c89602971f2e3c652c15f26592e3e1348045266a303ca4783052e2a5374a39802f1e1642ac6429421238e07045c74c0f8082530a605c46508b12dce4148089086e2dcc6058f3f04ba048402280872d5201fa605d6cf1ed12dce1348b731fd6128c79c80450082048416f807f052e014404f87e10faa20ec048843f02b613149254bdda66a3fca5b9c5bf16e52e363f091011076215c21f852529112dce13493352ac23daa414c089008220a45b98df51baa2e2c5c6825d060a5374a39802f2b4a4cb4708815b02be05dca10945b1b52382408e91c7171f071c1994b739ba216fc99a932d17222e3c0ad815f02ee36ac70596fd2b1920a604488291b72375418296ca9053011413488291b5e2dcc5b8812100fe49641724829a66a09a4a6e85bf004a55046dd408980822f746c488291fd634c46ea8c0b181e128c04448299b122f74aa78ca5265a356c0ec815b02be05dcb818efd210e5754af18828994b3294996815f02ee4fd467d8d71060a375a652c4a3266a01046c08ca5194e0222aa7cd8917ba4cd470a932d060a057c0bb8da91c12375eaea91c70e82454cab74d8997ba4cd46c48feb1bae16fc2518041182a34cc6098089a7ea0224b604dd78b7e375a9fac4a30082076c9db84b09b134cd4020825f2e2616fc21e883d10b64fd4996815b2e0635746c4859129114fd6020825f087a21043ee85bf00960c14112802b004a00bcabf9335199a2e449fc92771c16056c0af94b105ca0b7c0738dab07f6578c11b53b783be2f7e0f493f497bb01045ee8feb17be34c46ea8c0b181e5cda5efcbdd1ba23fac2df8bde97c71f4c3eb91010f9e4eda5f0c51f0f792f7e2519335008230546998c1317c52f760208be12a9e36e47af8d1117be2f74b9b554f860a) (q (ReplayFast.packedGroup 6 0xefc207865d0cc23612698c65d1a6135e61bb865d2b4d1cfe25396ab1f1e16442c3865d2d96361439f8d78994f04441af85bf194d35762dd946c994f01ec932435f82222d64223863700f634e41af846d1ab64cd42e98d5d08f62bec1458feb0326329c551435f80f64cd42df8d5c82232d642538111212a4fec32e93a706be4282a1dc0b703314e9e2e2909582225b0484a91338cba409284ac1112d82406e2df8657204d0d7e223807b274d0446b608b5906be0b140888feb0b7e172480c959f108a21243ea87d127f222dc0c9901486bf5b045ac835f00f644cca1d901b211217149fc90950fa6210cacf543b8072186425384292d0e1f4c42187bd2b3e50ec2e2907ca87740549c38503202e536c76e51338072111c899968705d2406a899c1930fae1f3c45bc039060a012c02a924300de090c08685d5a26653721afcfeb058a0442174c9050547171423841118c3201542538039051650ec3ed87d30fae1f0c42187cf05d2567ca5e806f0d9a175408888b705460d7c14056c1ac125b02ba9c5bf210d5b06b6085bf007a10f441c88432b3e41f2b1dc6612199582601e92c5a762502291dc57f2c1134261a5963a96b32d6403d923b258a342466f81712ea64cb469c575380f6356c2e486531ab9598e0e280aca58b48ec5ac844700f64b14b31959f2c5b5cec42252c580aa48ec5ac9753258a39fcacf88490fa258b2ba9cf472ea33d7c2e486531ec14b16962907cae8f20f4898523b96b247e491d803900aa2d64ba385bf1d020a3c04987d70f9e58b2ba3d3d724772d647ac4e3d807201bc91d93c696b32d6403d97471c7a5d32ba7c65d19cd5d3632e8d66ae975bf432e8d709c7b4cd432e8e3d2a474f5c7454e3d8cba129c7c08e3d2a464ca425886611ee615f4b9b8f84ae8f2d64ba3807b266a16fc6b45747a66a0154b1c92ef0b7e3a32b1cd3350b7e3daaa91c85910b61f5441d87cf24ee514c064947896b3548cb1c8b58ad97195c32e8d80ad5719746a04b5980f63384253807b116a1f5442c866116b2499632b8d6896b301ec9328b591a7558e69eb865d1d164f5c2df86571d19548ea9186571ed5548e32e85bf0b923d3a8edc49923b54dd612196f2a4cb4f746b152498b0e00425acc497085e01ec04584b1291e15f46b28b5916ae35b42838735260e152430e84d109964c328fcc07b1aa944560e2957ca0070154253924899130d14124484da70e21a49cb407baa46400c644807b109a400ca9190758b9242da03dd0032a4601ec83a884d23f2411283ad00300f6548c9328c3920e921364268059222a4dd4801952326f5529e3348f82a6f719a48595375a006548c840484da00621329b0c3752905400e9b090030b923214b559002a6c34d84801d003294e49969bd811f2c720164ac4825d26ea548c045842f222a01e423d9264a94f400c03d8c2520eb4dec08f80592c6a498a801d37520ea01642319115294e400cad1c65d20b941d6a5390030cae568c32e825d008e5c5403d91f920e9568e03d95a2a94f400ca5396cb00b24454ba1c65d2e43172485856cba94e111c9ba807b08d2568e2df9026a94f195c8015377816e4e8a801d37526ee400c231904aa0074ddc9ba807b200611948fc90190ca6406a9bbcf592e424ddc14785c920fd4dde04580592e4218ecba1937704ba4dec73c95a32d960a5ca535743ae42016488a907cae4301ec80955a3807e5c829b0c07b1851213603d9523205118ee217804912bd004628281a302be12ac9b0809100221f4c42695a30c76159ab9ec1651ded41d683a8531207d5c261db83b50e82065ab65c6190fb61f4c3e1884304fe002c93e44f981fe13e2b55c65718c159c614696f4ac1313fca1f5237808e5c528fcc5bf26ea11a4a0f82ab055e5cf4b844c6b82ca3b4a60bc17718d509ae1df956f032d01ee8fc826b246e01ec21b96cb26e909ae8fc9375086e58248fc826b081a5aac99a826905b60aac64280592b124dec023971521fd10ee33090b884d74cd4b55826b19d210ea135d6ab00b247e4ac49375266a10dc9bd804704ba047cb1c84692e865c54b3882ab04d60a2c60b5743a3f2564cb5593352a4642dc99a96ab008201647858ff302d60d84402827d012e55ae00782972ad55ba60d796e8ad5747e49ba84370b7e582203cc0792d555c9e20c859d0425464e8c9816b02fe38a28fcd33523f20aac157972726f6011c12e9743023a0494b8a8c8506655d0eb93933520fe5d1c438937b2e4e4cd4674974b27665d0aba5ce8d116a1f54855974990b2523aba3d72717195d160af81711c595cf62df825d008e5c54b9e937aae1309742df804726f60aacb84573b80824ec2b93c25d008e47e49bd93750b7e5c5415782ab086e11a4b9d9726ae8752c4095573d88d25cee79d904f01f652c41995727886e5c262348f3b209e03ecb935703a92215ca39fc5070932165c39f56fdae12504ab65c26908d159c602c80ad03f60b6aad8c15902a6060c1b751db8e825a0a39fc73523b51cb6396873ea187163486150858b1e421271ace3502e2057c7114ead82ee39ea71acead02ca38d28bdc69322f556161c88a7ca94f0164a5354c1a8ce2e82a53c0ad05c603ec1a8812aa857063418283b4a497492c6db81751ba5483e26680b901d1329e0ad817102ee057c66f8d5719e60c143a091c7194e) (ReplayFast.packedGroup 6 0x4ce4fd8a03070a286204dcbed0c1e2f5c04d8b81159205240af80951692128c0d087d3220202740288321064a04cc0e68047118e23144af4b49829206840af91e716ad2b26564828f11122d92564c4a30072076c5a784b1276e49da0a4cbbd11122b240ad8b490fa644040a4828f16ae2d4e01c915882932d9402991e72686067c0a44b4982b622d493b809516922d940c382951699052617882f5179a5d6464e409b97ae183c5f681491702222404d46a183265d2a04dc15f0342479c3508321064a04cc0e682f105de266c4de8361169a064cb8489b907d2103c1388b6b0b22026a350cb8109461a84000800300824ccc2e48c2a8d43128c0af80910fa6440487e914118e505265f68bd70c1e1a845a98149177a22d43ec912902e2067c17882f502b2144c5b78b8517122db49cb4b6f89fa05c40d28c8f0b1a14bc5b6c70b2b7505263508149177a2b26190832505e20bd40a893bd2b31052645a87d9225220240b880c306460c8417882f5032e06740a48159090613f42898ac9058656ec1d882e095930c84a08870b0e6e55b486185a303e214bc5648785193105260468171116a1f6440487d3220205245b6861b260e31cc9948c2496db2db417882ef170a2e4c2c6866103e22e541f48737076d2d4e5f6860f17ae1a8417882f5177a14340ac819f16a622d43e9910117022db625180a1054a321a5afc28b1efd2d4e17a82f10a1a05640cf975102b6023430d959d28464cb45ba8c1b168e22d2350c2f10d422d4c9b88bbc96a7126417882f516da2e5c251808d2ea214340ad818b02b22e640cf828b012a1f4c880881701422e7c152934d175d2d1e9df87d28d432d7c3508b5311122d1a5a9cc730946549c0bb885910ae1f548808091000202742e48b528d431a84b85888916b51a86350869d0d221a8c5a38b6d16de2e14022808d2dfa4acc5bc4b5f96be2e946398bb789464fea5d2cb7516de2e14217849727f6128424f8b9326762e225afcb5f16ce2e125afc03d27ea2d3c0484b5385e20bd40cf81a1034a2eccbac8c2e969f00e42518be29113097491b460f97ae2fb4307842f01160bcc17a888900ca4992444c07b16ae10bc0458889009a257c0288c47093a013417782f500724fec5a780ed01de04340ad92f0969f134c6394889988e5d749eb8ba48c1f183c61296ff1749183e3078bed184a0bc4a799371169e01ec4448b5f189a4dac5e2488980f64cd462a84990a0e2d4c4448ca5176d222624e94090faa20eca6288890afa12c25a9c07b2eb62d4c30d95ab093a229c5b58b4d0b220a2c7c74c5598aa2d945e6936b82be4daca04559d89324d32a79cc2518e62d9e0bb932c969f022c17982f508620194a79460f97da2d3c19083250aaa074403d808b05e60bd45de97490c1e5d6c5b3843100ca00dc01a460f82be14140d18587093e01ec15991d916a610a4307864d0e9e159c43987d50ff6209404a82772b39183e214860f0c3656845b287d32dc15d260af92770faa5d225b3c58700222d9abadc07b16ce04445a94b4f97da5d6c639953310b21f5424f807b2ec25d8c5b294490b922d3abb1c7d509fe4eac0039686aec32fb4bad8c732ebf127c9fd55438566550abaec07b16ad5d6e03d82f105ea4dc4286975102b2067c5d2815b0b0e00fc04887d9101207bc0898b569c8700fc72152b385e60bd421892b2aa0b144ca82463b80b218eabacc51302b12a7654e838515195d5e2ff845eaeab28244ff837914295d462869598ae971d04acd413f990e19945f6400f80820a2c04b88050fa6003c87e813eadeb03a41a580eea5c30a2c97045bb8b764c32af4c0650862022caf456e1851e0252af4d49529c657a25b9c65716e54ade95b8548ad971f4ca2456c180ca3cec127825b2d814d5687e828d2d3e4d52affc0b706d257fab60d379014d56b6032959496e75b842e28b728ec31ee43da86e30ec20ccaad3c4070fe953ce0258034a7db1314ac54ebd88e211123e4c7c92845218675e80c08f9313d434d93ec89931f2443084c89b03360483d546da5a615429d3c5ab0bcd49960278034a3f313d4083904ea12b16843da4ebd8d3618922c1d08d0b06424a6c0c58320f135e63348d6699e70bdca794b73a66a404a5acc19f2de90d7e03d81111a1604441af8b5916e6197432b85c91f012dce088975096b317141afc11106be2d6432e8f6896b30d7c0888cf316b22dcc2df8f5096e716fc25384291eea44c430c8d3310721ef428f932c96b333cc0888b5916e600e40c985bf116e4abc7a84b7399e60d7c0888b7316b134c601c8055094e10a46984b739af216fc5b94d7980aa030c2538429007234c675e80930fa61f5c3ea88430f9e2164aa595ad00de12c431c80f506861ef408b84b50aae1fc48b784e699e7195c1afc1111e8e00e41af8f5f2b3e1cfe9d8884486bf04447a393350b7e3d82088c35f022201ec39f8ca78b8a195c32e85c91b012bee0c985508e7f04448fc435f8e7e0d7c088807b15f65d2cb554afb888e01ec39f846d06be04445ac84a7085218dc6ab8d391ab605dc02085d308f6186457d8aa305163fac0c38cf30a061ef441c843c8e7f0d7c08891f9094e01ec39f8d3d02ee4f7442c87d5012a0a3c2df8d428e7f01ecb7e93350b7e35ca1afc07b194e0d7c088873f16b2044403d96cb1af234c40c98741060a))))) (q (q (q (ReplayFast.packedGroup 6 0x126462c5395807e59fa088c1d90221094e12995d8a6e719c4afa536f83b257c2454c58d11514dae79d95b687e70f0c1f9536788524ed2992c0b727292d3e0228b4e8a63143c9b3409b813614c298ec05b2bf14c2e35c95b2a60f0d14a5f52f182064dca5e9c07717a5495e25492568a7b064ca7c45358a7a14d2969c08d26dd212e30c884b2b3d4aae37f8492a54f02dc9ca8ae0a32b4654a185173835e413a8adc50d009a134c8e3915b03fa45ca078c0570eba193432482970b9e03c23f3c05310921f443f38071059a51da952c4a50a0a59fc64387d30aba5b9a951c0a9284e4b52943c4292c5149fe0b684af034249fc3e993f70002000c9994f93851e0a1c7c95109a7e63b3a623c05f221116ee42c8c4710ad16c62d885baa50b128c339943ca4cb1cd4add8c5884af118412b5237a4ea02a49ff523193020ae2914c64913022b7a90fc039051e512a903c28f2d3947a627a8458a32f019c05d8459020e45128acd45d25a545069f98feea2334754a45509f9086522a800cebf1f3a069c6e04f418036008c0414e9187c65202348cad50d2247da6ebc28f204d32d6ab1877d0f0a1ddc5934cafa14e40ac2638e90993b3e647dd84c71c91326e16c834f2c6532660298071192336e499746458c8a08f49d34c8f8a2e57fa643c03f23d2477cb3f4c81816e48f2639c171232e22d21d4c3a92a91316639a931c98ab0acc9484c5185260a64b4c4c4d8a260234a4c4c478ff644048a04c3f80be116caaa8082985f01042138503185d30e63f088452e0930ce26993e6985f1ef43e98b88854f1f4c88092a7054d30ae4008854983707142bb4c19884a1eca606c59b250d2f8e2878511091a1d74a0886490e5e4eba5cad21f17292f7e39b941097af05b493b4bcd89324f425e4c059015916b611c85ad0bd10ea60c980b707524dc25e2c4d31bad2ef6022928502424a8caa04bb380f602225d8c207292610841eb82de95c3136c05b95fb011a2b54348914b008e4944570811d0666085c01a86c324052b8626d80b722964c84aea84d90972527256ac6892e611a46351869109b12a360b68bb0950f2b8456a8a8d150a0dec5434a8d871a0e045464b2997662ca4590878516852ca63c1879b16512ece3cb87950efa2c925d7cbaf214e15fc8414baf8b02161483c4ba7a15e41ec2c5909e974b0cb47a04b9fac161f825ccc6791fed2e5e7fb867320012e56217849528192e4e89d83e3014d1a5e34b817702e23a525c5c4990e6a50425c4c16d01212dd601c84a323ce076c5ef948896c312749fd4b5b897e040c0604b5980a654924fdc6b90fe9274e4e982cf139d206614394fe9003200440c92288293183c99a814913f52d3623196b093f7183c32b86691872171465541498c1e4cd40a4860f0cda19a461f85c5195d0526307933502922dd42e286691715052603b860f266a27ec5a68b5910b217145d98b65029230aca998c2e96b3183c99a82f5171217145d94b4d8c1e01dc99a89fb051e128c09c87e110b252242be80070fb61f4c3e190fd16b2027405096f70012014c14b8b092dd62d6ca378b4c96b31a8c192819f034e2d643ae92a50af2176c27b4b598b8a30ba003c4a302721f8430b828f2d0e02540028001000e027409a8137255650e24fdc9fb10b2183c17a8b5916c22e263ea84a3051e5a1c04a800702b64e8a5b0c60f0cd22f225acc4a30c1e04e63ea9687000e04e24fdc0770832183c99a86270d3a0c8c190831705e60c9417794890cd215f4619804f051e2d646489533193605243ae8bc9240e05b44fd8095031a222411287d7174e2d8412187cf007e517a5acc60f051e01dc17782f528fa2d94a378ba7179230340bd93c7264a1f6c3e98c9b0f8643f45ac91ca970b019422d4b6fa5560a0a307c60f16de30925c0c00522312de614b8b718946481228ec51d26152dbe67d807719022dbc4fd8b71083216fc020843d10821f74049828b175230325b8c07719022dbc4fd804105e20bbc44485bf087a4cb456a8c0d169a1974b468c19020a2dc20a4c51305e20bd40a44b6fab0e2fb25b6c2871efd2dae04582f305ea10c4a7d4b65830a5d425abc61b093250325a7c1212cbd2b2603d967c93f70bc4177840d0769276650489ff070a28ca4afc8d911aa0de446e463b8be217dc4ec460f8b9232020a4c1b302b104fe510863f144d026e045863a80ef026c307895f15922f5c04d82c506420c5c33c86650cee01dc2118cb5195e186c6d68c59093a04fc64c93fd029104fe17882ef0e822d5c67d83b880ef01dc5a7809b058a04fa03bc09b0cca321c04d867712be186c03b849f093a19343ae8c9b1b5a313203bc1490faa21645eb93dd13f501ce03b8073006927ee30d81490faa21644af8bd70962161c9048c8e82932b244fd809b058a02540ad814896af32bc2de8c3e92bf0c8c04d82c506420aec4af8c73169f2b24575c61b114d257e4fd8bd712be2d3c42c87d529fd257e04d86770cf20b1419183210572022c4fd849d19162bac628843100ca257c2e48c3300965b92575c32306420aec30d8c4706460c84351832515d52d3e9ee8bd69693014ca684ac99592300a575c5db27522baa564c09b17ae27ec1628321062e106c91844758b1a010ca2784c708ea50fa4fdc2870135183e3388c8082930c8418b82f105de0ed41de87370845) (ReplayFast.packedGroup 6 0x544c51695bf049e4d8c11d82de945b28dcb2d917b1962324c5e5874702da52fa34cc34b08060c3420c93010c1a053c18481fb2a26100406c80e10c761a643a48a2d1daa596c6498bcb02da2f6a76ac23b2cc251f49b14a2d880610641a5830d26021834200863b145a3cfc36a965b0ea63b54245864c945b0bbc3698a2c9e7f18343278ed585de26a4516cc1305bd26a66588cad0cc231a234cc34b08060c3420c93010c1a081c0719667120a1d1434c85cc88070d2c201812e8c1b097c30647ad946a28b42b189c488070d2c1868403029e4dc4184863b01c61eb475b89a88f5b0d2c3d6825d0c1b18344fb82de8f5b1fd4a8787ad0a993ade79f8ed502ea3ada79fc16b02be3cfaa7ccee502d63f72a79c6d10da61eba201c403029e0c24a49834b061a263c4d44255a9e60e2454a8a7f04aa2982a79ca5f14da29ec12ac22904a91c3ea79870f1fe553ce3898711206152fea4e878f0eee2ad2a4ecab90f2a2aca551ceb71e7e0d8455144038696100c12e812e880718ec201971d18f94cc603d812e88070d2c1778403061a4d4c9984aa3851629c231dc5ef112a18ea450c6c72b72228248cca63123217cc3a98aa2a45f48bc48b547d885e1732a37caa7151e0e2453a4ab7a52e179a534c5e30c3628dc3264a6794d217dc2f88a6694d329a42f98ab6a7270f640e648b9a14e0a2c45c52c78dae591c5d5ca5918e9250e03a894295b7130c38486a4946f1b4c1ed965a8c7718ec10f82de92f70364b3083cd086217a231dc97b043e18ec4fbc3d70daa08f4b2d497b92f6087c2f7834b05de27dc4ed85f3146d27de36a970d21d125ee0a78a0d12f627b20e6c8a10399263e1ec84012a261b1a4bec5a90ea6114c2f4497b84e227da4a1c207025d25060bd9192927b1dd456d493b861a1a3c0604925824211ca491c7751fed22865d581508ea708e43a9488f86960bbc218934707991d4e11f83cc829f0f541a582ef28de4b1c1b78693029e49448a9468b8a52149c514425599121aa4491414f8ea622841a583d506de45eca3e841b28de4b1c89e814d0d160c340709297044e0bbc3498c130e0a1a648aa8837029e095407183cd048212042a8864d27260d2c20d830d05de304c16280e30c9a179449e888e9247203c36d488f825e01ac491892512821aa44a1888f1275250e2948fed02ea3d924a0c97b132625344a885290c860e7c7fe493d8836304c2ff9353025d1d4e1a583d506de45ec113868b061a0bbca3e841b0d26304c38286ef0d32455441b946f258e053c162949304aa2284071823d04760aac1e681d5085e120431a85cd0bde5c0c2aa87730f5a04bc0358753124b25f44a0898f0d56223a3a9c8f30d521b6c4478899128624f48f9863f0ea5248e485891d124a248c357888e97b7324c6548bdb182151bea37830897b70a5438b8a7c97a32f44604817517b52f460bb817f17a151f60fd8201258f51f41ea92c724f244f2963c489258d296652c949d155a158c55a549d8abe15745574a5994b629642ad8a5c80c7018c15580ac8fcf37447f287e71a5951f61a583d5061a51be345836ea8c7513c4d785231355513e4d98a2b0a4a28caa1ed43d1f46195c7cb543d8ce2196480e53938bde17925d2c899114645bc43f86df138a266c2928592917329e453e852314ed1d36362830c84ab085c3a6423397ba3f62117c34b05de0ccc12a8ba5046608bc1e6c0e12a6d0a2637983cd283a22e4144939299231f5c3e787d3220200e4648540182fa4f4a9ffc16d26594fd627f857f2249076e01c81daa72f18a49cb52c789064b1a9e8d61b2479440e8819342a77f18e4a5e53bda7f205dc90e53b58b8a3f628fac4a3107220f4880884310b636e640b948b0aba12c25d4d1010f9e36e45e74769893a03c45d4475988d2021a1fbd1f507ed0f46321877d07a21b740f587588dff1bfc3b453af8932141c39a8bcd0a9e13140ad954ca257109c9c35125898e44aa87ac08b22493aae06384992d11369e24294009297252c75890f51b4d36861a98da088df10c4217846e8d3f0d84772468d8d3e1a3426c4daf9d5636ba9cec63721cd4b1e89e836f016e145c96945bb894616eca935285836e06f48fb51a380724b1c2a95169a64a4b4a008c5870082004287dc05710412c3e1ec841c961747b487d948695eb05f47214ae98e9228ca571d443151312343f44a3f8162010c0b291690871033651f80c9019928fe51f80cb15110ade15b80ac951712ec25c8156872f0e5c545839f07322c3a545c39715ea0e74571439787260e5c1c78ae88e43518c496471f8e3e19fc3904a85950a0e041cd8399152d2a165458a85073e2c2a545c389070e2a2a84fc3f123464e72424c37b072a0e34585484786360cb40974821a91e4f8c9a147e78fce1f4c9d7909e8fcf00e424e8c05180202448c088470fc6216c410910b102e12c442487e7052e077c3e88f8d1e72490c942824325223fda423c7cf108e0b4c921482180aa127422584e52a96173c3f1885b2216205c2588297033e19042be855d1fea3fbc410864aa75f139424e87d30faa440442c8c39102e12c47fa819f0afa15747f788210fd1211e3e792430072211caa5806b180a30049d787d50be6495a9d7cd2d107a00e48c0828f1fe610f42e48fd89867125461953a98092118c02f8084a74705dc0b88e5898b3)) (q (ReplayFast.packedGroup 6 0x11bc385854d058e0aec20e877303b2053c55e89af1362148c36d889b1146213c43f8595134a1bcc38c86711f7516a643e859288df0b1c15d822f04aa053c1a58327083607ec20e8201040e038c4d987a1135e26d437042c7869608bc12a8327083a106c100832f029e038c35d88d10f520c3410b846f0b520f344888c09058d16a619380210d6645aa237c217065e08fc46083cc85770d2c1178255064e106c10086c5061a048404785ef112a2464533846f0ea5095612a85ef112a0aea163ca6328de2a0453a82c71f190aee12a874d1796228415d80e306961b1418680e10bde28dc10e821f14ce45942d485e714d2462c218808f0c9a25ec242897d08891a2655486ab156109561a582550d8222e4344874d1796228407189b593561aac4d848b98f521fd236fc64328511a261178255136a22e43a68bcb11421a241ec8a37029e26bc37a86df134926d610387ab084122e6450874d179626c2370c9a50dea26c436fc9b503d71dfc0f546d9936626d43ba89b084ab1d345e588a1057608bc12a8f8d043e0a1c5418a6c84ab1d345e588a10d1228dc0a780e306961b7c362830d04aa081c20296670dc24c045308a790db222e212ac14f043e22843a68bcb04aa3024a374255845e1084071814f11421d345e586df05762af412a4a61952a2ae41c48a7a84ab29fc12a8ab914d62aec53e42558ee609545308a83859a297a530c389058e298253fca7f15060e245364abd8d561abc55c4abb858e3222549c345167129e629190a70f161de455d46e195261b84559474d86961d3410094d2937b14342a446f5935e266c2af89b483d71b6c0f586f48e9b053c34483d90696544c3a648a18d120f640a7834b02b6228410389bd2a2604aa4dec0e3045e28dc15d88a1040e10843d5815b0d8e29dc326956514f122860ad868907b20aec51b822f029e038c4508421137a544c363854d1b4e1cd43268a79a63629e40b58abd0cb205d47544abd82ea3aea53ccf8d0cb23b640af8f42947b121c247854a93874dbc7b243cd8616036407082ef079a5984244848b29222b6a4ded3c11143056c34483d9146e053c071834b11420c348d68d090d1e1a2c4de942d1e5e1eb47f7817b1d251a2e0ad868b289d26e67c6817b1c9524ee67b816b1a5d248e0bf8f8c9143053c1178a3705761a2419583d9080a2284980815b2a26038c4dc83c70af252444e089231276270c51786f9232128be0ad8a0f289e04d478249c38a4e270c1c58a0d13971e2c85349c38a4e3fdc769878b026a2832491d301141228c451a85770a224644519838b1245270624185769373056ca8989a10f5a3cbc347869b0e8e26e45048a29138a28cc09a852907163b4a4dcc93b0abe284451e813507163b4249dc9c1138e272c292877f214d1eb63d6893b1396156c4e149a19e223fba48fcff71fde16147f548a182b6038c8e6854d0d82544c450891f1ff61d144dc869b1e263cbc49d894382d63c1a49dc55d0abe28ba48fc15b01c6153436082ef0df61424a66874491433e340558fef1ba23b440d3829913751a261a5822f0836596c344830d029e07ec1009513040e28dc9638c0702d62efa15dca37045e053c071834b07ae27dc20d965b040e07ec10086d70d12591c18695130576247c4508baa923f369c324491d814e0ae213ec28b04f924461eb823b2cb5242e1a580d91275223e5d78ba68dc30e2453c46d98efe2af231dc0692c3d100e3c4949c845f2f4436c96d301b203845e1888f080618ec16280e30696023c10e821f0dc200d44a18075025e454c20089a1011e0364070823b045e28dc96346e19216247437086ab13ee527c115891e8dc3244448586e112392f462018bd11813181444a4bd19786223c4d84bc397862f2e10094ac9787053c1a596d301b20374a8981fb26624e4a546c98f17663d3c80c903721f6402a4c7c07b17663792447c34b0e9a223c0ad814f2a264dc40fd898e911f223c04784030c763adc1038401137a038406c812108de08bc608816b179508be1a5965b045e5a1416f49bd82b634244a048a191422a3460448a182fe05ac5e1488f82b6100c0a7834b0d8a087430285bf061a171444786930da622844de874b0f5e535ca898bb1266a3b5a5d8cbff02fe30b24dec34b043a1b14186888f11421a4c06c85bf011e056c20180e30a9a1d1420c8aab137a4d8a555c4810912152a450c32b011e056c20180e30696081c4a19493079a1eac5e8848109121542447c34b04be1b1418685b5043a023c0ad80e305de223c84882df07ae596c11d83cd0902480c2a585510e4a2ec2447c34b04be1b1418685c5043a0364047815b0806053c1a582ef05be0f5cb2d888f1142048423549419282464c0be8c6a937b01d4097498f869604ac0ad814f06960bbc06c898f17a22aacb2d4403811e100a4dcc9b9070e26f2789c9eb070e2822644c229293d26864ce89ab134226c4370c22919120d1435586e09a0f0d7c6834ed582d605fc7894c7d895e18449034bdb81123f72555d51303f656e49c94a9182fa395253bc48522fd28b64cf89a5071226ca36fca7715220e2455546998d32283c1c389ee8d330e7c1c589e48c1b158c36f44038d8a0d2c201830d08324c043068309040e04840fd840101b218ec0a780e305de1a6451696671ff61ca42848c7d299928b62e4860d061a) (q (ReplayFast.packedGroup 6 0x395c4dc8fed00d602643f38c071806471c0cf8b75182a3ce24dcc03d180a30044be970b26523b4479c8e5727e63fbca99885710b644043e788f886e3014c251803d06e125f621b897c936f10dc4db897d1da126de7f293292dfa34cc72b8f390afe45024dad2f3035e060494c497da7fe3f624bdc839107a510c42d857d2e69257625f845e92b702e40258193060a13340774945897a53324a1c2d5134d24b62cb93ae92472e4c0e84919807a4abca2f406980d2178c22d42f781fa04aa06bc225021a0bdc06b4541881e1ec229cc5410a72151c90d453589a214d247cc4a3193123461438b81262122ee020816d0a0650fa431c47329291fce2388a1e8ef3186c2d092090b4d150e89d806105be38746094363933a0b5c4d341e38a46078c3bc83628a6f150c29b460d8d56183443186c886730d0435581e106721fcc8e448b986a61b9a459c3db15bd22c620f8d9707aa0552428c3e32bf90be6358839105f10f4e2b183d30c1a4c9c42888ba91571e841d7841c8d771aec4a24109821251aa44fc3af0f521072274c0fd01b1046689f84250d6a1ed2065c0f50966032c274918702310eae1d5889e91471bfc8d786349143001404b489b81d203b4182819884b3096402e805b2c850966040808304b243fa43ec419181921ee42787211849213e99a8828894f18642538854909705dc0af8bc090571fa43e948298c1e3172413c88917d91c8639085c518f11fd60d7922c8f1713fc2bf886e8e9b17c44bb472198ba19a430744b780a612da38ec60f18cd1c6603295828de3183c62146e18b3206ec8e646c58852129c42544dfa1f251da26ec7cd0faa4c4225bd10128ed0c3e14c8b7c858f24dc00b8461256a12143118445096e498215dc0530946024c5a98c9125f9053e2c5858f1e8d04d65188a330eea28d206cc0d9026a053a0fdcd1f02fa335a09ac2bb01b20eb41d083af06960b1c0fd83fd0822048410f8223061e0f1c03a8134878f1534111821f0d8a020c22084df0866142425d854f090e4d8a187c2c70242088c10f86c501b20bbc18784dd0db60174041430f81b20b1c090840d08220c3c7e2810d05ee3eec724817d01ae3e642e48fc10cda3ec2187c0d9078e0aec1638411075a0ebc143830e826b0bbc0418f4100ba49440a88a3702691b6e22084da8d4f0b4c7e44695954a17dc53144038d2a100c55846958f2a1e3c55c4683851e1a0a345c77513bd1a0eb2b97451d7117d63ba89f08bcf0f6c1e0459587b61e9421140d780864a2426380d68a531c0489043c798120f1a26ec3fd21fe1a5426e44f989f239940b88f4a89f305dc0be8e3288df305c41443ff881e169a1e6c3d907ae2f221e5ce9702ca3c521e3c6bb0da203641a582ef112a1fd420883ff025604bcb2d825926a50e2eb3e8fa0857703641a582ba861f27bc4f68237139627aa163c0d90696574215dc2072ba104d6b23813483bb12b496841358da21b5c3d68bc7194604d40ee42559d5a38da11dd18d02da3c2211bc68b28c508be2638e26844f05b40b28e9a826b089c1178135135e1e2c4d9422f941e1e2c5044227938a1e2c4e441dd9362283409a89c6829f0d2c182812c81b3087c06c40e1885e56fa06cc34b045e0954193841b040207ec103841d029e038c17782bb03ba46b43d0821701c20364a8982271f1a08dc18787ad058e5244034823a861f05ac76342379f1a27049f3892302d6179a113c327083607ec1009513042e10743d487a10ee6081c0ec832f044e08dc11d9347058e475ca8989431fdd0b1e2aa84f90f5908eea848035078e23e451e88c50abe268211bc8d3059a232a113c327065e08ec35982372922239c47988cb11d21eb45d28a9283bb0aec1a5822f04aa0c9c20d820103f6081c0a780e30a9a089c35d88d1061a544c2fa81dd061e1a2c163430f842e0c9c197823b0d660f32163c2c707163b4c09a89bb059a26da163c9d1059a27ca0eec34b045e0954193841b042e080410380e30a9a0cbc0a78f8d03ba0e2c1e68911047e193c3458a1113e6190c7e64227869608bc12a83270836080410380e30a9a053c163830f141e053c50682bb029e089c4e843638de2157c1e9887a844f0d2c1178255064e106c103814f141208bc1a58255064e107420d81d90a521abc3b98a931132226c4518883109e21fc2ca8fbb069608bc12a8327083a1dcc113814f0bee19c416686650e3227cc34189f70bae282a187c2c7069608bc12a832708360aec20e877303f617d429486af07161bcc23788b1115622744138363061e08bc1a58255064e106c0fd89c686c70f2c1b1430f95262ce4187892d026a26da2fac34b045e0954193841b03f6272415d814f045e0d2c12a8327083607ec100820701c61534b699513145d179e762951313710b1e0718a2b069608bc12a83270836080410380e30a9a28a415d834b045e0954193841d0ee6106c10081fb029e038c29382c7158e2c741e5813507161bcc4968ed31056544c459830d0d4e11ba163c2bb0a4e0d2c1178255064e10743b9841b03f6053c07186a9058e0d142f385f50db6546c23746db81c60d2c4ae895b16361b143a9830c8bcf1dcc29386a92a3e226c4278a0708df0e2c38e42c7957e2b341e5813507161bcc390871c85770d2c1178255064e106c10080e313560d2c1178255064e106c100820701c6) (ReplayFast.packedGroup 6 0x2c1a5bac7350b7e44da4f0c9cd059a278240fc87b0dee1b4c111804b003e00dc00c85b70b9218c431986bd299a207c249851516ea2b7c459909107ea0f943a383b504420b740ad932d0b9216fc8159025170319d47cc4b758e161cdc39a87a1033625048778a871fde2dd47ed878b1fd52dd64a0932c96730a1ca334b318c1e213c60f49458032005c22c84bd2699207e369852909251bee1438dba8d971b5c37d894485f71e1419b83f1106620bc40f91f305f619fc3654b1d80be08fc2f44b1b8562482256dd10311692b3623092b490ab109c42a4ac7906a365a380c3550e012afe1ec81f708351d2e37e874a957b575c01795fa95770984023808722220d2c1124ab9a74638c2126d60504992a56046805b2c0d282e2898c1a914b3efc700807b1acd21467e0871f9c0601ec6b4462d86a20f5c428833301fe15ea1fcc6c3141504b631682d507f2474438f407386aa03f4039812c8757051c1ef83aa8fef080490046c9878a0fc2340c5f72a210d1e1a3877f01ea54743f887f722de229427386810d91074e356877f03a60bea549d34708bd1ae635c88b895130ee47144a83a6be02b2540c11b01b11d5e2208757043a088c25d80fd26c601d4a634a7f8c9208f43264a7995a217cc5984a698b5a17a421a803490f3028443c856694c70a4c14c8c510c2e0014000827f21f2534243ac38514dd21762bf84ff093e0acc42e8567033e02b4028844d27aa54ca42ec87510b928be30d849928c2480c84890f48f671cdc18294d88e0308c442845b38a161be42a843b98e0205941dc8cf48a9b16748cf43c79aba31621dcd73d14c605c40b28eb1142205ec5178edf02f6298c3088165177e298c0b881651d6221ec1dc817b1422056c53483c70b6605942a68f0a8b67012424a84670b6614fc222454d8cda19a479143c78e7218421dcc15b018605ec0b281711d622844531887b145e01ec53f8a790b3a5c9c107812715023b3c5da854d09060ee4a809251078e56f21dcc20f00f63a44a4096eb07be0f9c1dc88950f6515362a691830a9e520428483df0eae0ee2540c59d041e1534b93807b092a13448c18e9129025bac1f38c1894f3059453c8f0e94ff10343084a7982f605940b88eb11422298c534866d1e1528be5178a69ae823b42531ca6914c6059453c4a7b892a54ac26584d100be118c024848f0a1628ac95993c50d4929e63388f0a8b83104460645b3892a012423384450b66170426590910e5a153a535c6611f89298e0bd816514c62842534c1651d85298e7618ed115d6199478647018e025cf2530c4cb21224e6a515c6d70daa115a380ca1102f60324515849502e20594758815b0e023c2433486731e1649947874701945605c40b28eb102b61c042ce8a611e1d1c0624a85bd1e1619b432b86711e1e3c347618739081e1ed42a787010ebe4d82530c66d0b7a3c2a51ec5090a164982515ca2b02e2059475880c302b628f43a0849914c259742a785092b1d29862ce8ec30cf23c3a51eca2b02ca3c2c3388ec2945705c40b28eb102b628aa04ed4eb013928ae5158a2f1dbd28de15982e0945f4cd47854a2b881a1d04ade9483114e187c10f9518945342442659211284528460b2817d1e09283e18e831903a9282e2209166940f18c4319849293ef0c6418e81f9028e07421d4c04d092a134c1d449f193e218d24f9c7230e5e480a4f8c72b0e7a480a4efc6c1061903560588503098e4a2441c883f21fa1fb489480d493a30c9c18c826c8adf15bca5d49cb87b207524e4d63d035e008c05649c7894602749f19526938b21043e8883922025cca4dcc51302a501c601e805500e217ccaa5497b8afe13fca4d485d90ba54ca3f3c839151225ea308cfeb019234b403d87e71fe226e49da425984d2494c12c44df8c22128c14782a517ca001400084df274926e67f580c91a5a01ec4dc49bba5ae1f8eba387e293731f9c044497d82424b0a47cc05f08ca02123f3cdd10fce3f9402b865d1fea25f479c88211fde19a447c8ff2936f19a47f948f98c361da23f3cdd10fce3f6447c8f3912fb03246968c07180649b432e8ff491f35c2c47c8fec91ff143405b93a08fcf03245a68d2c81931f9c7f880c91fb219a42e48ff291f319cc334865d1fee3fcc5c58ff48fcf03249da40d18cee3e32064c0c91ba22f740688f390fce3fb44db897d265201947688e5725f606bc0c092f32702544a3f3cbdd007a1f9c7f794c3093e12c42be85852e6e3fda3f3c0c91ba22f7424c80d11e72022c92f85990a0e13949d796891fee21143308ff52b3a528c7f240d183b203246e8808b00d626ec47c8e5702520344089817111fe3fb4aa687e7098a26e24ddc1d901923744045815b2a9a49dc26287d510b25024a478fe51fde10c403289b92b2a06624dccbcd16ae3fdc3308ff491f303246e887e7233a329476847e79fde08ce607948e819300f447c89c504663e341b89453019251d4165944a846726e47f6805311f24bbc79c89bb1da20614286808d00d602643f3843704660224ace8c590bde2e5a4e2c9b91fda014c47c92ef1e7226ec7688185094600f493b8e430faa15f492a49bb807a4bd49ca48f993763b4447c81a102be479a47cc9bb1da23014600803d057626e47f6805309460264ba387e310b6521c04f88f929123fbc3e6857d0596141c7558f8c9377)))) (q (q (ReplayFast.packedGroup 6 0x7c01384312b5e56fa14cc299054a0a6c6e043318b7e0cc2493c60f183d0cc6198842f20491e0618d914c8663059c198842f1701190636986f724050be619b82f8866321ec245848102ce16fc4b58635124e0cc421994cd0f021902493c42f186a196c61e46418b7e1904019801f11261a7e8c282248c83122c24081670b7e25ac31a86fd086210d42f28331091210bc018894d12de261c49f899312ca1e542f889851fba41041c383810d3e1904493895502b2254c1f192ca927f1df449f896105b209c44a84987930e1df44c5493f885e1df431f893f0be641024bad041054a37924b5c5bf226e10c42df833110f6122ca308c050a661e062458481086a00b491185d38dee4682198c5bf02ce122c2178975186a0cc4a308c3c866310bc2188c1d0da61b4419886d5091200c42e9898713161dd43c08751131225ac618840d074a0ec488b835f272525d643d89f0829f053c80a85911e95253e1b08ede929b253c3be894c92df25bc3c28797132525be4ba877d12dd30263c288fa980b059c5e8c8f30f1223da0b3cbd1217216fc0b380e097a310bc99a902a978f069499e46298c5254b20b3c43102ce418a5d5c28718092bee2548a628a7b0d8409e4167885e40ac5e881672a423fda0b3c1671ede059c841807709161224240802d18122f1c02096fd1816323457d853d098a15f45d5843e9817420c5e396fd214d3026217902b21065bf4b7f848b1d36229c5648ea7018e19c47e24c07a36623ba57dc489090210d421990a7191a322c3968afa980b4b648834c03a202210cb8247df80721f7a600c5f10be624fa2f6c2350bd92fb6477863f11f525ce846939f21250cbe36a832b065e1b4c4b94bd182ce3dba0dac7e910ad059e5e381b502ce3f14217801f004e10c4070825d2b5d27c6245848113e106d60da85ef02ce02247e2424d868a09320dac5bf02ce21ec7e281b5266a32ca0dac027014e06d4133926282cf059c5e5c42f086211ac4714167a10610c483181671796049c5e8972511e52f464718167178e2f2c03e88cb023e04842f78bd105220b44a8888df01b2235a5e8c49d091612242408435085e00b43e08f8f098a32bc338857d0a923234645922321712f2e471801f004e182403f416791c610c421784688087059c02140d599661cb2021c04301a92f1e217902a97874dbc6c04bc1863a47aa5dfc05f18152a7688082a528c92a5e54e837907222a5a537ca6f2b0a29ca5d7c08d0a1a56725d5c83d10b65cd25d2c18323852cbe0c181b328592cb63ad870896572c149a040eb81d6594c07345d580960c140c685d4963f00f4a784b078eca4eea582c2f5017e533257bc31b061a51ca0d6c1ad2bb900de2df85c9006e011c2394acf9d0a160473e4ab99d3616147494a9f850e391a40fc6770d9719cc7e240cd942246fc7324037844200dc06686cb0f4e26a238ece3102ea2ae2365c5bf006e08844ea85f7226e288a299ca7f22ca192217dc673206900de066857d0e3a012c01b85c90b7e1c2c29986cb05f640bc85e843d093e51ea365c71d0096006c2e485bf103d14ce066804b0b9216fc38586cb0afa39fc80c817d098e14cc94446cb8e3a16fc85040cd8e3a012c2e485bf019a1b2c4a2d0871cfe4ca480c46cb819a1c740258037003617242df86cb103f207c8129329265a1a5c0b691a52a8a38aa40fd02f1d2a4cb40ad8697262a2842365c70b05f640bc74a90bd093e10f4996883d02f6216c7fc84b10e6e161486442fb8d9640dc17d8e688d974ca421e94e71d3918c66b88d412652339a1fbc6d50da22b4a17dc17d0f1504663d488b8819b1c74111804b0b9216fc26d86cb226e543c39b80cd1fd60464117d0f72025046657b8b11071a2c7a066c6310b7e18cc36591370e6e1dcc35e86eb066a207ca8781190096172438e84db0446011c00f80370e162a7c21e8841107a1f7442d822f1d0e18cc318801f008e012c111881f0b921c7426d86cb2a1e1af42df86eb066a44dc3b9870b006e046439b8a9f087a21043ee883d10b608bc36882fb019a056c93b8d6285f71c742e4804b09b6088456785f3128908be11784c716562cbc58f865d0cee16342bf83c907ed08be1178af716222cac5978b1f0cee15fc1e4838d05f52a7e8108e6309b634ec0be94010f1640148118c4d03362a7a365c04b0b921c7426d822115a6173c36a8b07160a2cb473190210c4e183c023801f0032005c2e486310c6634eca00900509261b2c22c4b2d808e1c74025801f006e18c4319843d108220f43ee885b165a08bc7434b758a225332117cce117ae08bca99911b1d112cb62638945808e00dc21e88410fba20e442186270c1e1c7431886331ac61974aa59277290a429482c815b14223fb44a2920d29992c1e26d901320f239e42638b05959e17dc59649a9975e275238ec5b704422e945ba871d15a60064318801f0c661b5435e85c916091c762db85bf0c6218cc35e862713521b5400f801909261c748484b0589262eac84849a98e521cd440f801f003217242df86310c66124c3248509175626a4a664b01960e2c143be8b0085333e8c14c8de8976b28842f989d4975f17dc5114a9f8772033454f4bab8c4e2cc25d3cff705223f125d2c6bd0c6618c42df85c90032011c43d80170b6e580c36590910daa55da5c9cdc901123792583c7830f2a) (ReplayFast.packedGroup 6 0x1e7c47d81d30662235c0e983c900620d0401387730be2038c84f4031803e092c3d388f2804f007c12587a711e600c401388ef006617f40e9801f04961e7c47d88d711960f2419e80e3871a233a070c33103a500ce00f824b0f3e074c36a86c1086a10cc17786a50dfa0d1c3778773086200cc44c91f311f61b7c3aa939d11a500ce12586d50d8210d421982ef0d4a1c940e983410ee610bc36e86ab2296239a013c01f04961e7c0134031803e092c3cf85ef004f0f44477401f805a237c019801f004e00c4a84810701c2092c189854711ce10d421981670e621c940f688d7066e038c1bc88db05e20eac8b886a5118e23ec36b86d111d2183447940e38496038439287310e7210bc071431381c2092c2448481085e230c2a586bf068a059c39c872503da235c1c780e381c6213c5fd41ed8496038439287310e7200b421a843305de1a9418f89df062607b41c1854704262f621c1caab031e2f62189c4890902505c8c440e1805a0c4c172825f01c10c4e01688df005a0d140b396ad049610d4217843306622f9c39389f307061b043a58312874b0d847604383866200b41a281672d5a092c2178be713e62584198802d02ce092c2178be70f6e1af4320434787920f0c4b24345820e23b2198c2d5119d0c4e7c681eb919e0dec46d41d3805a237a083c02d0f36237a071c0330062007c01395090496122421a84330c821a9447d8f3106263fba016c33103d6092c019801f004e00c447381d303b20d1401680e3235a0d2445588bf018623ec1c1889f083a23cc3d5950906260d1c08388e887070cc4125802d069222ac47d91ad068a07ac47380e303a617944618489086610c419483d9264a592410588c709f614fc2b188e8805b0d1412581eb11ce1afc2f288c30662120400f848b086a00cc01680270062235c4b5853f2a1213841d2832b06420f5491188db07063e4c46744e1806600c400f8027049607ac47386bf03a625ac29f95090a36235c0ec87730f4223ec18985a90ab50e961a2824b03d6239c35f833102ce107418b83530c8223cc3bf88fa868b074c12581eb11ce1afc21a842f06ee0ebc20888d712d61d0434f88f30b9a17bc17341d3849607ac47386bf0bca230c1988435085e10cc1a283a503a61384211832b0d4a1cb48a544e1875e0d3cabf41d3849607ac47386bf0bca230c00f8331068a0e9432088fb075e235c1bb842f006610cc01380310f561ea439c950911e6138419d80c303a50e962f280310912092c1d2815706620c5c19084230e72212c5e94345886a10cc21083450abe1a9418b85548abf0c7c195841a8663007c2f281eb0496122c2448435006610cc013803106621e843d58419081e21ec473950911f6230c35f8313068a1a9436a94611e62157a1a2c48900621bf439281570d8d0cc61258331109e17b435f8641068917b60f588e68bcb092c0f5842f0866239c35f854709b1156e1258167282a1ea447943d1886a10c430285e483d7092c1e881eb0dee1b4c21a84330ab61af4352455b909e0cc21e8c1eb068b059c12588fb0efa543c47941eb8ab6092c019801f004e00c43d087ab0f5223eca8488f30bee0d14355831307a207ac46988db07ae59a22afcbed19410c4e189855e8ab7092c21a842f1196156c60285ed11f623bc5f686030f5223cc2f886bd11c618246558cad13e61732301c24b02ce1df4479917d0c16238a2adc8cb0916156c30286030c91156e4a8855b069e092c2458435004e10c43d0940f08464fc48da89ca8ab7122c21a843105b2272a2aac32108350c4e2aa855b0d6e23a2125c24b0626232c16988ce8537081c889424b85360c4c465824b11ed181e020938285fb1ab417e455f8abe231a302c48b003e00b40138031086229fc534864885370c4c14d8605062723dc4aa8773086a10c4189821f11e6233c46b839b2a2217bc2f88c068ac7158c4d043138c0e0c4a4e5c64b046a17a4301c60311c517b621a84310bd913ce18e832d04d9041e2448433086213cc27b81070aed0bf619d82fd28291ade2198431020e13ea0f6c033003e009c01888df2a1207b445f43138916120421a842f0d6e18d42e640e184ba0382125c8f3260e17dc44c91f30626092c0358bca862725543b9843508620c4c114822b1396234c47788fb21ce18dca0e46059796007c01386050105272e21a8431045208ac46990eb11dd203e07d89ca84970d14125880f260d204e0b7881293e30c944f849618d6e25822a6c1910a9922ae1ed88aa913f0d3444f44a78852129a294c6d30a51242e1ac916c8b2b0d4c2ca40f981f2242a129c2b504a5302e3088f8c82331ad408c456f897a15ba602c3db2c7d2f9e4278be692ab1c2c4aa4be38072495a153c039054d1d86b56876081e312a4078407980ea01e25e8c5092ae92e0687e94f696cb120c5f1481390264d524f8c31d2d99264e14796f688eb1264932400f82d6003a0b9c17308e9262e3689610900b0a2c40244438d86110a4c2c88924d902965b280a492ab059c5e88955130926260d38eb0930b261446f498787aa0d241d0841c930b261447b47c58f8a045a4c2c79102cd25be1dc8e5502d638824b5c42f0866136234fc033003e1a7a198c331085e375c4674961886a10bc2e686072afd25561a9972492a70ebc8974951891625361eb9722927f0a3c7ef429b885e)) (q (ReplayFast.packedGroup 6 0x19dc7cd49cb8cee3eea4d0c6771f952656b2593b892d7189cb3e496589061d9c0de857a92c35454a9949558a22124a4a8c6d3016e5a6c8aa91712b1612e4b8f491187ce4eea47bc8f72af923ee30d87e891ef5c7c8aa403b9a5200ec72a41b5836a504a479c02500b6244411248ef8ce23e6a476c5110c46124a474d67d2061239e01e95a48d5f195c852452f8cca3eea264c07b1ae912ce259852f0d5e1322471c6651f35237e04587711591231e4638d4291b751c47f948d79bbe0d7c7cc43eb87d63f141f68f8c91a7377c2de8e00919f16442c390d8900320042bd48cb90b2215c40a91012872205c1ae96d4918f379c03d8fa091870acc2f246cf8d9a1b3c22448bf838a34fa44fc75d01e21234960857709ca067ca1a91d5102d227637c884e9133300c3e5485da06e1dfc7724855a04216f485043eb87d63f8a427d4612242124a419c17902c633b221acf57106610d47b485c90cd23daa425c72b282120ce2e28434905f12740498f270fa615f457146298c521e2a400c75d0b4e510a3f2c19f052e4a6a00fc01f15291f1e00f8a068b67007c2d94757803e1d5a039c01f00e514de00f85368f57007c95f47a9803e5c3a274c01f09d1042600f810885ef007c17b40fd803e03f23a9c01f0ea51e9e00f90f48eff007c99d4771803e2d5a2d8c01f0b6101e600f80788eab007c9b1474b803e3aca398c01f29e91c9e00f930c8df3007c37c471b803e503236fc01f25a51b0600f93508d6f007c8764493803e124a01ac01f00691a7e3b287088c831d742d04435886a4cd47a44527a9ba11a488844358a4e1a7c21a86c11ea110d67a486b7086a16a63a086dc886b1a7c35b843500f6190430d86df0e3616a4b3b471b9b6e4ca46c646df84ba2ecc2f794dd0b5a171c996815b157a1b7a377c8a91ef1190634f86b7086a2ecc996815b0c822ecc2f7825d08f62af42e386df88d21bac56946418cba3ddc9948e40886b010429384350dbe32f4320843c8dbf186c4538d0d2652335402095430566173c326874f10ba343cad594db271a3ac4b9a8dbf17111b76b9d88592e6a15f4b5f469f8d3e3d22364c0bd29991ade7a485270d3e1adc360cd130d7b2b2406346b78d6e1af45d986c1171659dc42086730fba3fdc14591068d83186c5d9807b00824cb492592f5220e0a2c3b48fef0d7f47d4b3b46bd8d6e2ecc99686bd0cba3d0c0bd8e408d7b007c35b8bb3265a1af424c815b0cba19cc7a18f8b02d61cd475895bb016e45a235ec65d2b691ade29384350d6e2e2c2df8d170ce6344221ac527086a17f468a46b78a4e340c68686ad82fe4cb2355c29704f91a7eac38f2c8d1f010424e8f270cc215f4b9b8fc48cff1b1c91f466b90022152320c7e723ea343a31fc7351f8918368a188568c17186c07846098fca4a521b9c70706e5181627f857f0a5d11fe23c847e8a731304a664535803e172c24a808b088a16e429c853514c1129e40084a68c0754cc7bd45f98e4a132c93045e58daa5b122d4c7e91071157e2ae94348a4f157c29386691ed1149e29385c91ed5157e2e28526890312047b645558afe2bd2293cf57093a01ac2d4846d0aaa3d3c9e9931902b619747a9828f05163d4479b861b114e3d2c27c816d116e3ac43e587cf2baa562c421885b2a06552c25886730be2149c7aa8737167515562d485551eae01542f29335018e3e0424093190ce6157c7c482b305163fccb7982430bf117962d485551eae17941af85fd8cba02222f2c039058a01dc2f284990bfa50442e385b70e5210f451788391082210c3e889c500e22e4a2fec49d1f0619cca628f8b096217b62be97368bcb01542f285ed0b9e550c04485f30bf32f3c93396768bdb58b4aa545e59f063ddc9e98673298a50040b6953302b656d47c58e411d623df42078737060a02dcab789b88b9b1d7429945a9ac723d222b1d3791505150e15985428abf529c7c345558aaa3cb22adc507252515563388f6b1e5a172433b85bf0df63d3a2a3c68f0a31138611a94dc89171c8c974448980a6128c42b885b22021f3ca9c448186be3d5a21ac07b1a0e3452176c11d01b10bae17582ed0f7508d611a85fd22c910ce69d843180f6377a217c6eb0f710fc637587ae87cb069c256816d26790f460648d2c879312f425f934d156d0f0e36192268783140c4ca43abacfa3e721cec05709524ccc001933e87330e741cc89ee8473007c11c823f00690e3e00f83e52e1d0e0e2fc9164868f0c9c0348770868b43a45694341803e2b7c95583c0867b4594569433782be0cc697291268483017412043138be6154a17cd54b2df64602167c175052a025214cc299221509360bb8bc6849717dc12641ed87b60d4c3d2841e83d708c432541d383a643147e5865f2195074e0e98fc90ca63f320e9c6590cd6431a0b3c6972659041e7b581131d19038e18f832b0839038635882f90f8e1c6a019c619185d00c68da864c805b0b3c36440279ed2161c83e401f803e059c016824b11be009c3cb88f30d6a190418b9506804f007c0b3802d1812237a00fc01f005a092c245843508661dcc3d3879f03a6009c2e7864900620d0401982ef0d82038408388fb17da0f2407183f103da1a9437e81ea83db2fdc9548cac820f087c60040e3905e47cc419889d03a60f240188341004e1dcc36e867f0c7e1d52019c01f0496) (q (ReplayFast.packedGroup 6 0x234a4d0c9a113e74cb46f049a1893a5bf42c68e431b250f361e685c913423f024e5d3cf04ee4b3a4d0c3cd0b8a26824e3d3fd012926861e685c92be5135e64784d72b15237e3398fbe910f46940be96c68d9705dc0ba8ffc889319dc85943cd88920f3481345bb82d63ba227bc12109ed15e60bf817702fa05b47f984351cd616ec773455382ee05f40b684351cd64fcc773453b82fe05f40b68fef22123952224d67d079b16fc1e690251a420f361e684490a762eac7e0453b8b521b7439a88710a6f2e9c33c8db488930f3459d860f088e12642d486dd0e6a11242a98bf31b923f547c68fc501164c7c3d3861b086a108429b853b07d605d454d45538dba1cd430784470af2154c21a86791c3232c498f45798cf2437a2a9c1d90dba1cd42d488f71d6e50c433c87d51c32216446f948f21a9112636e8735103d0f362bc85530af2111c2248435079a1b2c8178f9f0cf2410c4438e690f663f740bf92e6910f05f497346cb8cee3e8c7cd86cb1c8a19cc7e2860b0f663e747c68ca102fe206614592e28d9712740be94371c861f4c2be857f15c63e722bcc447089210d41e6857917564cb47e593ff265205fc76586151ca115e699686cb0af22eac7e693ff265205fc76686151ca51b2e9968bab1f924ffc994817f1d92393c30acf8d0b770484aea4579975615e43398fc50c161afc7e345798d964cb40bf8f8d2652182c3d986bf1c9911261e6844918862eac33b90408aa73e8433b903e88930f342248553205e3e7c0bb92e68aa727cc02b8821093a16ec2c69527138e05dc42c8857033e390c3ea91011086442ca458553052e13942e78d1710323afc30a8f9c88935bf422489a121891126b7e844910e20a1c7e4444980ae2084b7e86770ce62a547e343cd8c1e111c4e5843508920f3482086771f450f3624e83cd1faa15e41438f8e879b0f3433b8dcc879b011c22380592b5e58d412883cd192e221c05343cd84a20164b1a91ab093a4ca433b8e5317ee3f44443857f17923e3c90b95ef05160f34a158f8c8893183c2248b3b871619dc6c644499676112461a931f1bc9112659d861b093a01046c08b931c1219e49948e191b361ecc6ea817f05224c44aa68f8f0fa61f5c26290fd108620f42244b3b9b1e2cec98f867717d1363e30d8d810cee19cc6e28fc52652363c3d986ad1f193606a30931e9397272c6c04d8dacfa40fa6c0d0252dfa42824e5c9cb1a4319dc7cc49cbadfa272a68bce45103239922b1c4d526f9094e159825304be0b6c20383fb0bca158a688c50d031645140aa80bf06d24a32360c507092a02343608b95296d342626983a9266d341ea6e8193060a0072673c04f05453356283855b0b2e1ce436b921a996700ac047822499471d040c98305077a0efc1ea837491ef186c24c8897811a14342494615994a144c47b4559ab16323c9ab41638ff647c49e7861502c512ce3b1889682c7058c29685032aae12ca2abc5572912215c8808843102e1584a4545578ab2155c6514caf8c3651844c2452b8afe14aa656c5032c8132ae223804704ba5adcad749558c3e2552534c23914d132962bd848d0ca1328e88c88169003210ca4584e52202205c0cf8800994312743f0884510b236e264cc07b279a359260ccc191bf91da63b48fee992335ac03d8e04991b34d403d8dd8991719747e14c89a2724f9263cc59d23b531ae30d8b8b114e3fda633cd772b5635ba264c4c91c1931760cf8503190d31462bf8f2698873f34b7e8fa28bf3167424a81850a1a50142fc854e8abf4404421855f102d30c687f9174985f564c1dc4c2d851e53fa612c1770fa61f64a969129272d307e28f84b08d9b00e402b842923020be43e987d50d9a0bac5f1411181261f5442c87d3108612740d58e09297a0444793948f0b9e431c2c890bd0566193c3ae90c88f171c2c3c5463d84864404a0182dc8c7312742148c390faa024428f88250c7a18e488591d52979306e289971e983301ec6b1482f80d621422aec49d1e4e024c3e988432916440440b855d0faa30e4859882f2151305e33090d2982b38643308e1684d319b485a425990f609a4024971d04b1304660a8c41014a304260ac6610b0a40ea608ce6f207a4a947754c098566179497b4c058852301227bc55b2396063c90781b709ed11262be849d1c123864944857f1b363844aac875d1b52112432445799c2e431c8d5857f21a511262e7844d089200242729451033e15e2603c5570f7930163de8843277d234639187b0902b1f5440a88d0804f009c8544c019b7e54ca5fdc1bb27b12fb63c881f2889f173c227857a97cf4ac490447e580ae4404421809f0fca205a5e9c2cd25d52d862238b61086a00e402b849d17a62f64258857d24aa1f545c4918110ca0b4cb954bd990b2216c3ea87cf23020b4c5e74bd3aa6615fc42b8f2722020b2c04f4bcb8e8250425e3c50d25750a8e151853496af19c47cc4b3b8cee370200ac0c500292bd633b8e50959342e490c90aa956f34fc90c8d4695571f8442280f690cb440442180f69007067cb3847f18cd23b9a306c0bd23ed08b630695328357382403d8d70822f03d408b87f1110645bca0540f7902e442c2a9948b079e08b407b81ab10ca200a3f3c7e708792a563058fc4827b06841b0816102790f1e39a94f3078d29863f391f51a41281e334902693e7) (ReplayFast.packedGroup 6 0x1f548808859102e5ca40cf86570cda4f7485990a9216a472c85048a5914a20640d586271ffd2296347855d036a09740d5849d0852111ca6e80252a8210d440c828f0c2e0cc404a87d322021ef440b84fd033e5c7c784455d8d1e229440c855d0356189c7ff809511af1f4c880910b052e06d412e81ab252209a2452c8a50abb1a3c46b88190356189c7ff8e8b007e157246bc447086a1a3c0d58819051e0cc47848447086a1a3c0d5828f012a1f4c8808817033e442c14b849d0cda217440c81b5058a209c12e89c72de632c468890c891a719a473448a5ad9e06d242ec1ab266a208633490248d1f0a640d5806b0d1d206633481aa900305fc7ec47e5860a0634a2d471f9b464fcc6f146df835619a474546878d0e4fa20dac1b50b8a0a64afb81aa8d1f19a4452463f891a1f9230ac1711cc50a6633881aa836b06ac3388f9912d606ae0da85c5053206ac32e90b0836b0a640da852f853206ac3328fc08a4f19741e6d0c502fa3a8218fcd9d02fa382a14cc299063e149c22385bf04ba17243ac843503560f340ba865d17663f721e6c299063e149c2df85c9035619745d983cc8a4f172422385268a5340bc0bf8fdc879b0c7c0d5865d131e3f7440c8c38863f16fc38f83cd1f1a0c7c2e481ab0a5219747cf452985161a3a1e6c71f063e17242d48f98863f14a42df831f0532111c38f88011f9205dc0b6817f086a1854764431f8356197499683cc853306ac14c831f0c7e172422385bf04ba1264023852f02b605c41dc84350a1a56bc011914503625d0436f463f83560c7c2df863f0b921da632e8e688c7f19745d9452f8c6e19743b4431f8b920a640d5831f0e3e3e6218fc6dd0cca198431f42998b92111c0d5852f0b7e0a64410817102fa10d418f865d205d20860d5852f0b7e19745d98e688a5f0a64410817d0a5e06aa410c1ab0cca3922400c65d03550a660d5865d053201ec2df8e8b007e02443e98c031c011da62df807b131e1da4996803f01221f4c880897522151da69968e6885330a64294c5bd03560bee32e86651f7d0a660d58447053210d429482fb007e02443e988e3220206ac214871f270e4e647ce91ab1b811c7e33281aa879b19947cf42fb8a520f3214cc63705f622d43e991010a521c7c04c82988e3f14a40ec866511ad14a6aa6866519390bee17d83cd8cca391217dd6fd0cca392a0d5c60f088e0f3403d81ab018e0bec38f8529204e09745e284d3086a341c0ba8ff28a53056c03d80c704ba183c22385290ed210d4090953d0882021a3b4c1d902ee5c1c2378c950ab11c7e1e6860f03560bec12e84470e3e10d43b4817b2ac23fca3b4c60f079a06ac746471f8c1e0f340d582fb02e23a322bcc17702e23a5a294c57920610bee1e6860f035642dc30783cd03560974162806b088e14a438f82fb092a2f14269843510a2341c7f9933711a63c2a0dac07b03691c7e1e6860f035601ac24e871f1d1a00fc72180910afa1f4c3ea8ae3194242aa294c60f079a06ac22382fb0ed214a421a8c8504ba494c5de45298a52183c1e681ab214514a60ec876905f60f3430781ab00f61274214888527ba0004001885910ae1f544218095089a112c2e784e510ba20841ce8ce90c1e0f340d585cb0b7214a478d8c9f09ad14a68808817033e442c14b8ca50a52200242ec7fb17220a2c7f985b909ae272c6d54769879a183c0d5807b058a01ac746803f01221f543e9849d1c8615f43b48e0b15c6328485f47698afa15fc4288ae321551b2e2c68e4285f70f3403d860f035606d606390268357172412e8447036a056c0d582fb0b7e1b2c3ac843502ea057c3b485271fc11da62d486dd11fe3b62365c2fb0b7e06d40d584470d9630f47368cab02e210d2365c5bf04ba011c22385a90dba1cecad78025044a4664a6742fb8b7e06d40d5844705f640cc61e8177195610d217dc2fb02b6097422387690d961d6421a47699766111c42a42fb888e0bec21a831f0c1740cc0be8e6c863f09745d986732ac24f94b6442fb82ee05c474c41ab84ba111c30d81ab0b7e229c17d8759086a23dc0ba8eb70ce631aa17dc61b114e16fc223831f086a05d40b88c6b0ce6396a0d5c15b088e32bc21a817702ea05c40d5860b0b7e015c2238caf086a186c17d8bb310421da442acabd04ba0c1442a460b888e32bc21a817702e206ac02b84f91766208474986730c163a6a0d5c15b00f60974035924b1b3216fc1828abd035621562e3947308d21bac19e45278b7e097429341b5a4b60974223861b036a16fc5c588a710aa4cb442e8759086a23dc4d08ee511a63f723acc1210eb126869968057088e208447b89a10ee244dc23489790bee24e24d0cee31fde234e145833090bb06d42df8b8b0c36229c24c8855265a015c223831f086a234c7ee8e6905162b6c198885c863f097402389852b5e0c7c99148d3a65a234c3398e6e91a7015c410932d093a390c45a86730afa1f4c571903c90ab01ec4c7932d0ce637aa0dac447195e10d4469932d05f617bc0da885485f7015c2238caf086a20840da902d205e182c17d41b58c3606d2469c447195e10d403d89a111a6111c657843500f627cc03d825d008e127422396fd1bca4f7442c87d5012a0a2c6e7830529ba171ca39802508d20214212833c9343111c657843500f62682469c5ef11a62ecc6f048d3adfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fbc10781af1dc518a603a8447075612749fd8435058a14040bf843300aa07a442c885b0faa1f3c8c08bcf048618a415996dd127d140601c8055093a4f4c93b87d30fae1f5442187cf10b250d4a5e8bcf00de54cc115834301ea0924406888322de139c3428501180a175a219c1e91bbe01d422383ab093a4fec21a81e90b7e0414219815b02fe19ec32e860b0d4e3f8233dc1e90756111c24e93fb086a16fc219817d02b614a43538e688c53056c1d581e90c1622dc7f04433a7a640921d5c1e9086601d20f4c07510f64cd41d5862903d2031c64a867b0dbe431412f92f721964f94b1d46df992a19749e490ca8cf7010422392c5086907a603a8629265a056c02a83ab10f6111c33d8b87011219743399319298a383470797350afa0a2c6e98737081e0efc3da83bb2b7651fc17f821f0ebe1d6c0f482db06ea10d4a6f970c8cf74cb40ad887b00b6111cb0484350b7e041423689e9181e5cd42be867b1926431c145955d1ff210649f296f1041e1c04109467b8cba19cc8678c9708324f9410782130e020b82314c3ab00ea016c6638c0f00b64cd46b997350c5216fc0828d710cba35d2314c447086a0d7c2c3859118ce35d21d5c075266a0b141d58d330c2b1274996851f0a4a162c2bf8439107221044218c050fa250d4a5e924328f201c407a822b0cf50eae99683ab02fe4ca402d8cb9086232fa1d5d32d00b605b467a815b23860eac26ecc0f2a650eae0bf932900b63fbc2188ce480eb137481084dd00ea200426e849d088e185401c92770fa6210ca5e85cf0dbe189c338943d11de19b431483ab1b823f149fd967908691b7e26e90210c2a127493b87d510b212c42be87d3108652f42e7943509ca4f4c26e844727f654cc2c584350e1e1b7c8238de7207259e4822470f893a210ca1a84e50cca30146e08f9d09fa24c236fcddf0b7e40dc8218bfb2081185626e855380b634ea26ed33509ba4cb403a855311d205fc7f94553889e12740bf83311a663e3416985252486499c21c44dda65a01d402d849d1ac605fc19881b5850e3e3203ac07516ae25ac03ac05b036a056c03a81fb0aa63e6c69e803909ba22da2a9c15b0c1e016c24e844702ee05b421a861500721a9c2a990391bae3142353c49d0f6622dc3e7885b126a12c230ac04b19822d44677808b035e02dcaea95470236048c3d48a8283f707ec8188f9b0cee16fc81741fb82fa39ac72286770b7e39a203ac1b502b6016c02081fb086223a421e88410fa222dc2df8074886301040ad805b088e5bf40b68435087a210441e87d110b622dca998cf527e635920fdc1b5086223a422781fa8abb15747e286731f91157633b86792191113e02a85bf2cee20e442088430fba1f4403891810d4e2f3a0fdc05b2b0e07ea218d67d00b64ca424e833100ba34cc29284390b7e015441c884110861f440388bcf05a6393a198c7c10a4a3e3a0dac05b265a34ec9e981aba04e16fc81240759a3e19dc6b8405d850e335a02dc0750b8a15740da82c5104e06ac99a8447066210d409095410046017402d87e50c2a10c40ad86df089e05ac61496b51dbd1b7e0d581b5266a111c19884350aba550409080230fca18542188801008e056c990825d2a7a016c02e82c5104e2ec422784d924d205ac25c93251dc118561628827052a2ffcb5b4431886201d42ae81b5088e0cc421a9541058a209c0d59335012a1f4c336910122160a5cb75929d18824962227c55d088e0cc421a8121036a550401187e50c210cc60d593350c2a0cc40ba8fd8866318542ae81ab036a4cd422784310c220a5416783310fa65c4476f444f83564cd424e843100ae1b7c387839d051e02543e98c250cae4404421910b102e0a5c0cf902b204640a476f8513111a1d74227470f83564cd481046df8c2a07640d593350c4e1dcc2c8870f0b4e2ba2347c72d0d4a0ccc1b383bc8c2b06d40d5933500d619b421981b504ba06ac99a902b051e185cb7982971031157603a85c50c2a06d4347855d02f618422aec68f007e06d403a84470dbe10d42ae81ab266a02443e9910122160a5cb75902b0cda06aa36fc55d00ae06ac99a849d0d1e00fc0b88adb267a067c33686df204640ac8e5885d89be40a236fc49d03561a3c2ae817100ae00fc99e819f267e2b6c0ec8615266a111c0ce90231dbe144c4dc942d25e24d6a347c1ab266a398a30ac0750b8a06d412e84470d1e06ac99a86150dbd206624e8be52216001488f46df80ea17142ae81b503564cd412e828f012a1f4c880910b0cda0a5cb79902a8abb01d42e28431835606d499a843080eb06d412e844710ba157436f88a5103201d421a8bc51fe205fc850407582b6011c0ec817702ea3adc7fc808d016e134c48280e901de01d43aa48a58aba1b7c0da825d02b6537442e8305003a110488846df8aba06ac3138447114a263c40c89a1086a3ffc36f88d7278d26860b881751cb5263e452855d036a01ec40c973f1b3522960da81ab093a111c4528819051e185c4c7843511c60a5c5f2803f1d15263e40c855d02e23a2a471c25d2db922960da855d00f6097422388191b3605c4347d561086915760da82c5104e09740d5849d088e1574347881911c610d40909541114a02543e987d50cda440442c910b102e12c414b819f0afa0b8c9508cb124b1238e34788190356127445280950fa6) (ReplayFast.packedGroup 6 0x8a40a8805b093a10a4a1b813902c60a3c0498095000a03cc038805c84ef4d749794163888e10d41af82cf191904e601d81390b8a054420687d5286e08a424e842902c60634ae0942b0dfa09d49bb837484eb0abc170416380b65d3c67541398faa50dc24e86cf0452054401d843700b610a4223843506be16344428b6919d600042e2820f089611346c18cff0ba2058a07ac8590faa08a402d849d088e03d46639437051e185c09c8cb929fe258465d843527e6332207ac15110b21f54114805b093a10a4223827504ee34bc1479687059e02549e38005086a03d402e42778faa016c24e8429088e30b413b843484eb2164114803b00b6127413a87d516ba0a3c09c93c719ee083c671427582a22164114805b093a10a4223827704ea10d213bd3cd245a06bc67c93aa84eb21643ea8c2d045109bea478d7a8453054416281ab10a1083e390855882871fec3ea816d0a064f3c5c4809504ee000c0a1415180b6054409b41ab8b9200ea0a8c6711a3904de01d805b0b9235a207ac0f300e25a82079ccf500eb05b449d407182b64bcc05b81af09fa05441ae861716dd017602d8ce08077017403a803b0ce200e402a849d08521f4c3eb87d510861f3c42c9435297a2f3c03786570cd212c41a1822b01ea0924406888322de175c3428613180e139a02ec0752d4e00ee03880750076031402e9026802b1f2c13a801500dd031601c8055093a10a43e987d70faa440442182eb0f9e442c36794bd179e0b342f98be280bb017401d860f00e201d401c849d088e49dc8c0815b016612c49db843508ea0c4c06280f30b7e410c330904081e7056c24c94110b7e171c2db8729186a53e48488b2a818b19ccae740b3a30249dc01c8055093a10a442c885710b6440442182eb0f9e442c40b86cf286a2f3c037822901e60f3c1a1827304de20943dd84b5026e0314059403b80ea01c401d849d0fa6210ca5e80550fae1f3c5e785f3035500ee038807524ee46041078315127e056c038807500ba12742238431096200ec1b8843508ea0cc46e78deb02d6161438f4331888e04142df847b075500ee2be805d0932056c0388075093a111c4b7803b0a1a1f2c2a788430e6a50d4a5e84e50b9e0cc42198435071615f401c925f182110ce9eb81751ca910c60388075093a111c42b885b10861f3ca5e85cf00760dc421a83ab0516373a1d5c07100ba550c2df885329f219742dd8fe086e305d4064403b80ea015401c806f021a2f3c121815b00e20174223896f007610d41b8838b9b9e05ec6c94371ac7a06bc00d802f0412104c98943318a1a1264aa1941116ee1ca4595403b80e201d402a805b02ea00ea18ac31300e2409a189c05d093216fc5e580710523409432e9028841f01c47cc930f00e901c699a807500ba1274223820f058a4cb4b9d87cd108a5024921947900e250d4a5e8435068608ac04480f5049230bc18a420f841e01d418987d5220e0a4403a83130faa441c02e86dd0e6a14da189c49d0f9a2114a04924328f201c4a1a94bd01ea0d0c11583131f1a59ec1249485062b1f1440843138f9a490c169887085233fcc148838a841f01d4223820f2cee210441d87d12812490cb688434841f01742d4967c81e3097c16f40758aa6016c03a809901e2031c10783130cca195c69243139b0e19c4693420f80ea026407880c700b62eac530967681e301d4996815b0132017402d85a90dba1cd407880890cba083c69a817b02d633ac47f8cf4841f0264044804100b61f9c33986bf1afd03c603a805b1756347203ac07500b6362203ac05d00b61b7439a80f1041e35ac3308074841f03c436e873500b607ee32e86731b1503c636e873b0e6a1ca4313860f00b616fc2db8a2f19a219cc66540758b7e361202ec07500ba03c4810820f013207ec0638bf11f962fbc334973b17c5083e1b8967683f702642278089123258b418940f180ba01d424e93fb01e207a40ad816d062a07ec198820f116e1f2c3e788992202210c42d90452a6619a407b4331862a07ec03a805d03d205b40ad80f1093a4fec31b820f116e1f2c3e791011086216c25895330afa03dc57186692071083e10782c5062a07ec03a805d03d205f40788e6b051e4c64366420f80ea01740f4815b01e2083c7cc431580ea01740f4817d02fe03c4223849d27f610d402b853b17fa2fe42bf9533062a215c5d4885a83f707ec162807500ba07a40be815b01e2111c24e93fb086a00e43538b9d17360cc4305865d1872122460f9366866301d402e81e901e205f424e88fb10ae12c4a99857d0b16399c44f8e6e83f701d402e81e902fe056c0fd8f8d041f19dc3328b6083f7189c03a805d03d2056c0788447093a4fec21a86a703f507a693b850117a63d9a078c49d27f64cb49ff833103d2440488580f10cd2195c35f886481e334cc165861480bb01d404c805b00ba34f410780c7011219746ba861b0ce635dc07886bf1add083e02d8bab1a3d017603a805b1a76026402d932d265205fc0f4805d018e022432e88fb1a6a10c4675405d893a4cb4198817f2652016c02e843117563e320f4c83910ae10e4292973480eb07a481081e91bbe01d416283ab0a0205f40ad8433088e12749fd8435007201540f4820f10b618a43e78d31179e01bc121810d127e1034b1596e90199083e0b6815b096254cc2be853b081a)) (q (ReplayFast.packedGroup 6 0x15404c8007022e050e0449018822f050c07b8055000e045c0e98feb02fe4cb469c81dfa34617cc7b341d3800e10340b18e611a7205f4a1b8f670c7a1f4a0b1c8fb026f20e4b3b4117800e04dc08b8e6082a32ecc80c414381ee01546578142829345549dd41438c36001c09b8e61105650da09bc61b000e4ca412a8115905650c207bc0f7000e3e5c09b8d1b007a0454996815b02fe05247f54137800e03dc7cb8055022a05440208007026e3cac090843d2baa210476087dd286504de003839d02ee3b049f6954c822b03dc08a40558b9203dc003813700aa40640a181518d5a3faa0a1c0071bea3edc22381ab2a85015609b800702863fac0bf8151000e111c0e9846d02c6022c1599543020a01549dd41d3800e01ec0b1d32d1bb9054600380f71f61050e09b80f70286001c22381630356550c6ee8cc300822d9c0a88db2835716b42704163800e111c03d885519f637720a8c18d02934abc45b4143800e3ec209bc0f7022a001c73c800726523774082807b022f3d1c9eb8d38822b001c72393291f2d04464e891b081ef17240039587202503d62cf8a1e81ab02e405b8518818b02340cc922e81671bdc3cf8746814b232416b88dc8127023405b803480e348c4325406f802a2b7a02ec6f90a8e1d1a02dc04b01da50ec4ca4055809616b411a916505ba089411c81ed01b61a5201dc317064609b4b8a4015864e45944c04007800e024c038803b00b6111c174801500ba1abc01d85c500de005402e80070072015422380a526324bf408882430cda10d48648c551c110296147801480df01c401d805b088e0ba40374071807617140384093802a0314b534071802a01c404986692d5d024e0038055002a4bbc338805d0072127421486370cd219b4147918125fa0be47938e3d0fa608ac08a8843049250d44068811110621fc2eb85930c26301a038c007002a0a3c98c8e8a80df0054338805d1f75005602e844700b600ec00a82e90b92428a00ac03b0b8a06ac858803b002a12540d58007093a01bc06280b3096215f493b860f009e016c223867308e211142dc84cb00e205ec1dc8ff301aa5a0a038c1ab1d19005601d85c5000e01bc062927700ba06ac1e59181093a02cc74b8447007212c49db843500aa10a41e685270ce6432c8669219217e32842ab855f002a2092037c03b00b6111c03782e9035601c2037c03b0b8a01ba038c05d214501be03780070076111c0d5813727ae10d4038849501ea05ec1dc8ff30a1a153404990db0cc24372049c65d0ce64382038c60f00ba431404981d280df00ec2e280710c1e0174003803b00b6111c2e480f727ae10d403783b9014a045c70182b3139102960278fcb1b962fd4151406f888e4f5c21a8039093a4f4c7218fd3218a3854654857d279a029403790d081ef183c027844701ed045e307805d079a024e36f8e0a80e3024c03840d58e72035207bce971b3a2eb415140718cee5c8401d406fa54a3c7a02ec007007200ec24e8429088e4fec21a805d00de03140f49181016650dc5c484b12a6618e428f80f70cd218ac03840f781ee172486b93f31e4903de2e48ea480df001c24e8039085201bc0498143022e05fc0b6860f00ba111c003849d27f610d401d85c91fe64dcc70180f7081a5704a1582750dfa0dd46428276828700ec2e2811702fa017401d85c9026f3a9432e8ea0822f0174003803b27a6140433285c5216501c64128aaa80bb10a424e800700720174037c6710a020a3c30b96871e4e2f843e9405d888e001c24e93fb086a00e401d805d018a02cc5c484b12a66162c2e4814280bb111c003849d27f610d401d805d058a1724280817f1fe6103451b8e0280bb0174061860f0c6e111c003849d27f610d402a803b026e17bc2da806f02da05fc0388ff3022e2f6433c953302872b24785411797ea135c765406f800e12749fd803900aa49dc28087d30fae2f6442187cf2a6650d4a5e8bcf00de08ac1228116826f01743078447000e12749fd84350076172407a816d1c0657cc07bc5c917ea09dc76540f58076172400393d3216101c62de803a80bb01c402e80938b8a00ea038c447000e12749fd84350a3600ec16285c90a020c7c0be816d245a06bc716405d800e00ec02e94012e41017601d85c915ea3a82003c137000e016cb4b40078076016c223813700ba024c24e81630076017409b805b088e21643ea80f505d201c442b88432916139442c87d5007601742e5813702a202640a4805b093a10a45a580072756334c2ab86c119c9017609b863700e2016c24e8429028612c4334822901ea01741478007059a02543f088451942205c0ef80f6859b0a3c003809502b64ddc67a4229893a050c0b1c4b10afa01c402d87d30faa2b8c0b14143826e01c402d849d0852216442b87d52202205c0cf80f502861f5414780072756025427e815b24f233d20a1c8590faa04dc038805b093a10a46718143051e185cb438cd3012a2584002815b119633920b1cca11ac904e666c817f19c501c6038822902a2195c64840f5807e5a1a038c05b198a00ec03882290e42016c22386690b8a2d8c6734093851e4f1c174805c80e308a40a88657012601c4648409380b63312038c071093a05442238c1927ba54cc64c843480e308a402d80f52d2203d4114815100e2195c264407181ea215c42188590faa) (q (ReplayFast.packedGroup 6 0x1b1c30d946110f6172435f870f0c5621ec30d94610b821afc02585c9106a07349a3832d13e203ecacb85bb1136087c3aa9457124224242fb808920491c3e0e7862a8d7f012c011802f016a304c112830306665c34935462b90f6230431586af06060b941a8945a8c57012c94b81c186664d1c79e8459263a11ca033c61b28c221ec2db80670efe144c0e093f3243206cc2e38633054602ec58286bb23321d8c65a86490e1215ec7fb814b08a25af435f42a38366144c046946102a65a6c8aa855f13820dac10281c78d5e0b920e0c0670a261dfc30d946110f60a8c0ce85c70c662cac3b18709038202ec0a686bb233227043d885a683830a8c31e8067038e186ca3082a3033a144c43d8b2b0ec629fc0a981c106660234357877f0c661c74172915106a618aa318c0472d8518ae30a89b313621e247fb42a380ce071c046861b28c221ec05b85cf10f6186ca30808d00ce071c05b804b252e1abc2db85c90a2609d42e38225004a0a8c06fc62901be01fa099c62b02650a8e05b887b05ca0b7c151949301da11cc305d5b308b10a8e289875d22a218b40e0881c84eb02dc025830b1656452c07741c78562071c15140678c1632bc033863d04e912de3189277172612dc3e94701a65a40f481a8e6f0ddf127c2aa46a78c721a9ca4446df8d9e5af453346dd8f62167a367c08920851afe5538a75072a2a62342c21f0ba109d6305861b28c221ec2db80bb0b8e4be413a887b0176023430d94610d0a1abe12d93470d6d1a1630d808d0b6e21eca30860b0b8e4be43e380bb0d0a32bc2e486af27ca0b941028473111e1afa366c6cd0d9e2c641c68b228cf719ec2c2857f265a40d233dc67b265a40b2367c39b072a2c32366cae716060e4457946bf96262be41cd8b348d5f3fbc9f282e51fee22e4102858508e62cd43c48b328d4f216442b87d522024f6ca3b4275856206c413a40bb8c36518400d802f017602fc11294cd04b6304cb868b068d0b182c30d946110f616dc2e392f91656537c0ab915506d629fc8bd8c132acd19ee2c58e9f265240f231ccdd31b9e4ca46c840678c36518443d85c90b6e060403382b10362171c4a893ba8c17182c31c863d8b8e087c8cc82e48c73182c0ce871d0c2218564cf85c113460e6c1c089b3106e2692305c611011a02dc305805f0eaa09742e8805f096a023402580b7252e186ca30887b0c2a18a22e8c2b10ba118562e485b710f6186ca3085c725f2184c0ad808d0f8e02dc30a4629a94253548ff46158aa65184262914b0abe5a6c0cf862b0873185424f897b0962216442f883b101610e40f88f4a8c2b185431481f08c570fa44248aee8c53201c405883b125e10e48164615a65a3d32309c0b700964a9c077460b811a02dc308861b28c221ec2e485c10b9e182623985d68be727fc4f5839b070228cc41b8a088baf27a44fe839b0702289441b8a0480cf02dc025887b061603bc073847322be11640128067182608922e8d3bb07b60b722e7d6b90ea9170615893bb07b60b822ddc61b28c216e415889108b7355c42d4d34708b10c2e05b808d06160c0c97c9325268e1d5228fc2b323b24eec082807b0116172428f804b07ce07443d5821d2b2d164e86186ee8b1f1c1c1b7431f863e54ca2afd155257a0dba2accfc50b163eea2abc47308b1154e4ab857f1385151e1f3940e8a774be49a6453793c627941bc89e68a57503c9dd4277834a05d413b4527893e474c2584525a17a41c4816451f8ae2218a280cb711bbd139e3c48a3089c305b42818adc89af168c4eb424d80a60932264c923014d0026004933c896b0114049449d95820b5456244898b22161c839444f8f8643f409e444d929e3f62223c4ff224910f60be833088673b247e7816d295650ca218c63b06650fbe8b2864e879f066c4a088c0879b127c2518dee8797097402388f32dd90b3658282cc875710341cec21f06e10e2e158840105c10dc630d87370a660efc1db875b2af10cc62c084ff10d90c7e42c91f10a550c56abd95bc8627010413e42f98f560cca175d251017a00d2166c499030a2f1a0e9c4110b3d058e39b85c082a3011c0909559030253a40d88ae080ab186c02a88a702c501562e4887b000e3fac0e981510b7e015424c94110b6e171c3948a2f1bba54846d941d383a6186c0038feb0b92111c2df805508d2126438d828b128d074e0038feb0b9205440e985bf11ee01520a8c0071fd617242df80550932504439481510a1a06146308b2a82a3001c0a8932d02d63bda0e9c00703a63abc3f087d50ff650c47a38edd2c3a405a13ac14902b1074e40b8275000e074c7ae42a38a264eec8aa952884ef1624ae54275834a262212ac3b902d63892124c03f2d650916459864c8457477cb0e422997462e8435241df837a482a0b1c5bf00a905460039012822f23b4427411587de163c0f8405580aa001c83c40f797124fdc75840558b92015404c800701ee045c0a8814300ae186c003811502c634e401c9213179e4cbc121810d0baa3fac0bf85f32345045600381151a723d1c0bb81de82a303dc0038151022e03dc02a8caf022a001c7a3839d1dba186c1148feb10560a2ca7f4229888e07b60c38854822b186c00381ed1fd605fc08a41ed8c361fa402087d3107251245c4843927da3ac20f4c1a70c11074e02b80072686449c77d411781ee) (ReplayFast.packedGroup 6 0x189c2e4860f124e2e849948c62909f010443740439e123a2c8508ff100864092424cb5b006921168fb845924161db2420c7950f362c9a0abd29702b245542af864d06d60ae20a4c15302ae4a5c8e28148907b0f9caf54839a2aa4af489e482b90562d043cb8b2290571e443c78789164120963bb878f1649206680f908d28ce3a120f1cb15162e2b0c5898b1103c6291240bd14f119a46e45d34811911e04d4857480d941a28e41bf8a168427231447888e5117a46e48cd420b84162c3c109468b93ba1a2c4ed480b95b224f456b48079e0622ec846430b8b920c2a288c5112c291f4640e859e8eeb288c3ba8a2689c33fdc27087d08f0f0f447f542b783860ada132c6d704c91b3644787870d9a3fda197cf3b065d20062d184d7142a0b444f547878f0e558a3a3c8d125d21ec2348c04b28c21fec02f923523f609440388451263a47dc3488b4e836b1d1c40081b50703201c1c0948c900f27e41c68a02900314dc06847fb96d64c7a068c0d11fd51fa650b877d14351f360ec877308e626fc5118999233628723e5c3e728c25a6c1b5855e816702cc53f891d0c9902ce45580b304211f167f58f8d0f8319dc38f47bb9e060c4c80f479f94fe0ae4326438b87163faa3bfc4c71fd51d1e38f954d20311c7eaa6903712f640ba219cfc91f3e10cc6e446f39daa3fc2353cef91fd51a16359864c8c7b0ccc239806883d713cc0f5826c8be7024c01a86c71181083602f804b04191016202963307b64eea070c9a3134a26cc4d38a970de603822e9c3e70ece07321f3c3e707c61932295c4e11fed07ae87981ea89c305fc0b58f18898f1ee41c5cb991f19083605a8f3d023a565c085406780ce0e2c342820c871718f4033433f88e62b4a151d08d1d0a4ca480f420d80ce186ca30887b0d7e0c0c35340fb83ee0b92033c0fb071603ec0338feb0c36518443d85b7067e171c106819b011a02ec97c86af269a0a8c17293e5040a223c2f9420d820a3fac43d820d098e20dc38f8a87236a10642e993ba841b041430d9461041a20dc38f8a87182646d420c81b70a55083630d88312b7613843e8820d12811386a309155227a053453f86af2ace22ba263d5bb09c2131c4a0471f906e1f9c20c8a8689c356ec3e8913d098f02ec0a9433f81f632bc033861b28c221ec2e485b700961afc07381810b8e0c2c07684c70486096c60986af268e20c419f8639096e1c8c37b819f03f225fc8468f0309c23582263c04b01da21ec11282e505be009420981f7098d0c2e49287ba81f703ec0ad80670b924cb480940fb861603ec31e471ba5f2054a30ac25d0c6113661a8807e861703ec38e80670c2a3faa106c0bb02ad03ee2e0804b00ce3fac30d946110f617242db86bf01f60c2c1818eaf227a4d1c3aa8831122624341bd891512a61e844818a7f038103ee025887b0c36518435f80ef0b8e019c7f585c9229613642af8a8b1d5e1852033c61b28c221ec033820d033603ec06d821f06061744353d347011e1d5207dc0fb0716019c106819b009603ec657861b28c221ec2e485b70d7e1c6c2098201268e1a9a38dc87b0c365184033820d03361afc02585c901f632bc2db82e504b6093c9a3924f0d4f03b434ad14b0c730f0c2ab44c7ae1a12dead9810a867f4c2c2ab420d81f6083415884010d0a4eec8aa84c6841b019c19f89410b92171c07d8caf29da0b14106821f0d76466416e8297096e11cc34a420d80ce44f4106833f128203ec65794ed0c36518443d85c9098e106420993470f3e1d1a263c20d00ce0cfc4a085c701f632bca76861b28c221ec2e48a8717b6131c12d877f0dce1c7a263c5c90c36518443d82dd052e1a9c2be86731fee21f45b292c10e4613aca66420d80ce0cfc4a085c90b8e03ec65794ed098e087c8cc9385061a0b748d48297041a15f423986a7151e29d41bd8a98867f012c07d87c1043a21ec30d9461043e174435f8303268e00d441885c9067e10645409191229603a219fc0fb067e1f02263c0fb195e019ca7685c90f82250438d82b108024eec8aa8a871fde18e43e2822d12f63b3c2638e1e8e37019c07d87c1128232bca76861b28c221ec2e4913d0e361f2c20993470e8e086c1108c1319364eeca0788310f991d1e2e487470fcf18cc01b91a10df21f7601582248e8f1d1c3e8ca8514fa21d453847cb950e1d1a38dc067227a03ec3e08caf29da186ca30887b0b9216dc20c8a871fde1f443e5825b18264d1c38d47d181f61064657806729da186ca30887b0b9220c43e5825b0436088460993470f9b04242ab47cb92820b7414b86390d4e15fc3e2cd2f1cb22c2c76947c1995e186ca3085c90716039e025887b0d7e039c23987bb80d2493a3dbc75d0b361eda3cfcc1309e2155a38fca871fee11cc38f477f8c362c6c2cd84192d4a304a3a3cff70ce62f6a38fca990f2e2a9238dc87b0e5e1c8c352870f89de155a07dc06729da21ec2e485b70c361b1c0cc85c1227a03ec2e3870f0e36011c02f825d09b61c7c9898225106a1aecb69919926920b7431581170eaa120c5ad961303991c7e30d9461005e00ac08b84830c665854b0c471b80ce066436385c91cb91c3e07d806729da16ea315c8fd1242241c48489150bee078455145bb839e066436385c90c7a266c30a8daf1fde069431c41cd8c9211442bd40fb80ce53b42e0913d0332)))) (q (q (ReplayFast.packedGroup 6 0x3b202dc01d00be07dc30d85b70b8e51cc06f804700ce5044add848712c620e4099805b0715037e02f8265008e023425a80b72566086c3e580de83ef172400e80470b8e019c0fb913701d604842d382f50c66468437c914b005203ba17ac61b2b76184c41c8a870efd07de00e80470b8e172403385b70c3603ac2128121023618cc07088390d8e2a1c1b58f8c82371ee432087b081c3017c132808d256606c2059c699145902960a6805d809603bc239945b00d2455c11280250c1500762e380670b6e186ca30801d00ba25340598851033a066c8cc87e703ee053482780a52d350376277810a8167019c00e805d0c3625343fb804b00761f9c06e966b01660894012802b01c1037600e861b00ce0174025803b0fce036c4a694612822121c2e7801d0c36019c02e804b00761f9c06d894d0fee51842e485b701b9036e06d814c81bb089407680250d29017600e861b28c2171c2e480670b6e0174428855f03364be43e3878701ba1aec08d814b160a1444384875b101a0bd45d387890f2e286217ac78d1031046e02e80dd044616dc30d946100ce21442e3801d03364be40ce855f0eaa019408d81b302ad046e03380dd00ba157c3aa80650b8e0c3418c831b0d761e1c2db861b28c2214400e819b25f21f1c0ce80a50235056638082a28237186ca30815903f20bd4447886481bb1e1c033805d0abe16dc30d946110a2171c00e819b25f21f1c09981470296413c3e580a5a2aa1e7a02ec01d0c3651842e380670b6e030c025803b02360c0c06e80db01ca02941858633036220e402e88d911ba0dec466405d80ce00ec30d9461003a16dc2e38633036206642e487550f8e22749a3805d07ce1bac3e6430b81ca036c06e83030c3651842e385b7282256ec2438755268e26041f387cb08aa06644b292ff0422533444a87650db9029610f861b28c23e340528755268e260422989e9028b0b4c4ea411b80ce012c01d861b28c2171c2db811b0c6606c441c8381023618cc033804b007600742e385b70c363e340c087c7113a1be406a81448303237416a88cc828b16dc2e3861b28c218cc0d881990096056c2e480670f8e227437c805d1fde1f14a6684c5097a03b40fa820306161d7c3d6411b803a186c0a281330236060441c411b828a04cca0884872b76019c025801d0c36046c0cc4145a822121cadd8067009600ec00e861b0716016c0a2883885af0d5c0f54145a822121cadd804b0c36046e05b8147209e055a02dc15b0c3651842e4806700b630343e284c5102e012c94b80ed0406046c42a405b9fd6012c0ad861b28c2171c2e480672b9206641f38145252e0b5c3e285a1098a131c212805a85af44548e295a881c3012c30d94610b8e17242db86330f8e227437c80d50c7203b200ec61b28c2171c2e48067003a21442af80e123321f9c16b8633006e1f1c37c8225299a009425e855685af00742e380e12332186c03388510fce0b5c1bec37d073228041cf89e286fb268c4cf839b13650b5e7f58f8d0dee05220a6c01b2bd905264cf82d313390386033801d0abe214430d94610b8e17242db80e1061a087cb698319029218cc3e3889d03621be441b867f299a082425e8473292a46a20a4c01d01c25b4c111821f0d76019c2af88510c365184add837d071a0e5438e820912820b5c0a6814886fb0074070821f0d76019c30d946106fa0e36add838b0a761ec43ad8b2a81c3019c00e855f10a2186ca3085c70b6e03841c686330f8e06c41b9438d871a3fac7c6836b0def19dc44340e180ce0074428861b28c2171c2db8a871f1a038431981b112820dae4a1899e81c32a1c30d86272b760e2c3b980e1165a2caa00ec61b00ce012c01d836b003a1bdc41c80b38606186c4a6841b1502518495193470b8e21b4455885f016521b630d894d28c25044add84870606186c9a3841d0eaa205e05c8b2d29991bde00e821f00ce012c01d836b0dee46ec29d837d902e0df41c9838714050df64f2837d13cd205e4d28817133d19fe363867f0a76269440bc37b134d1bde00e821f00ce012c01d836b0c3620e429d8699134a269c1bf89b28a773fac7c6853b06c50076033804b0076186ca3085c90b6e1bdc3f38225004a1a5400e47e793a20d3c0f546f780ce012c01d861b28c21724436863310fe533439186f90dee1f9c89b881690ff02e40778473097223843e3486d80ce21fc1c5838d872e21b44d3838d134521fe033804b00760dac30d86270ee620e4070ca8701c10dae30d94610b8e17242db92f904e90b5e045861b28c2171c2db92f9035e3c5c3e394df02a645541b5801b005e21fc35d821f233232d43d88fc52d922e9c52f82d714e521fe1128357069e32d43d896c9174e29bc7fb40e181c23fac7c6853b8cee1bca0d8c08d0a7506b60ac81ad036247da43ac261008e007c8fb836b07ce05521f9ccb51fee2e9c40689e713de0fcc4f247e9996a21d23c2c7e90f2e1e1451d48759fee21c65d3886d93ce5a8c4f74395934e26cc1ca899e90cb282450a837f1465204622a87ad102120660ad870110311e364f3878d13dd157e04683ce86d7157c381836b14fe45ea42fca7f238a193229bcc9d135506d626281b487030e0429b485b9a463ccc0898e4e90af0f9c8a342f58f721ebc0fb915502b2577417a84168b7301a42dc48558f6a1ee43af921490a3) (ReplayFast.packedGroup 6 0x87410f82ff05de186ca308067092e120c243812d00e6053c0f1c75b0ebe53349a38035017a12fc218414f8c360074241849700ce00c417f821f025a01cc1fa88930776056c2cf814e82af274c16989e0829f0564447882a80e7518453f864d00e642542d1889316523f141518593100101ce0398147912a1ec2039c2ef112632d4039815b044e0eec15183dd0666537c0668a891a022c7c78e412d803a00c4111821d043e0bfc177861b28c2125c243830b05b5010e0ac80cd044e2a249948e2e8063007430d8067092e00c442880430fce27440f583bf076e0d5c1aa815b00e60fd43dc89f706ee11cc26d89bf142627f4511899906722872039c7b10619010e033803110a2007430d9461092e0534039812d129a010c0a3840b0eb65334239814e8293265c0a489b1133a17dc42d414fa68e01a42dc8333025203720a3c59506ee168c1fa83bd02b6055c0ac932d029d010e0968073003a019c2e384970086168420585c707e1010e2d188b9062a056402182090d2d04b60188073003a053403388510b8e186ca30849709060ddc1df83b7032e0d940a38369209e53343cf83f5025a1684217412da09e0c6c03885a1066a1dcc26d84c308a2287c4df8a25142628744f481e50a4604b2039c01d029a019c01888510b8e186c24b837700e60ff420484110dce078c1fa83bd02b608140ac80f90cf62514073828703a1078ea308a7f0666078c0ff829b0fa1078e23981e2862b0b9c07c41e3a68e16e422c84db111e45b40f18ad1166e2ccc59a87770d0101ce24b8473003a0efc0c183b70b8e0ddc313807321e207643d886eb066a28945138a1313fa1ac43bd407380d200741db80670062186c24b83f500e61932186ccb502b101ce1db83dd077e01cca6582b880e70efc0ad807283a34cb47cb4031803a186ca308067090e21ec0e8825b061a17043578c13268e02ec05e8101032e533405383bd077e1c0c018430d83a2096c00e821b044221ec30d9461092e121c184864d061711cc17a4309881a0edc1f0870303e90bd6158970d268e042422c42e78f2a1e0c51d4209946217dc4eb41f5881a0c520e8c49708e600740a685d110f6171c30d946100ce16dcab082e50b42101c20785b9111e037c38d88671541037e0cb83a32d3501ce447913710560562033c633092e11cc00e861b28c201cc0c684870906125c0338305009601a403c803b01be25343f394dd004a11640e894a106a203fc19941d1803a186c2438483092e019c039818d00f2012c01d80df0fce537401284590b8e56ca0dac2d30596273a0abca3113fe135c2fb82e681f3139c51940e793da17dc4e640df803a01cc0c684870906125c033807900d20c141db80df09e627441b681d101ce008c05c91e881cf121c30d86b70b421ee41fa88110c91037e00e8305076e01cc0c684870906125c033807900d2186c06d94dd004a1164065928b01fe13242d087b907ea545c32640cb8b8e012c24b95b3113501e603485c70c3651840258497090e170443d86bf0d5e5374012845905ca101c2dc833301fe12dc44d4073803a0c1431983bd090e120c24b8067009616dc30d80730b8e29fc94b80b922e101ce30d9461003a0c14acd83bf0b8e01cc3f380a480e7007418283bf077a0f54acd804b01ce101c28f81cf0381019e182804b2baa02dc0c3971f2b164c9494b84732b32565c8af8a2b0b7249a4a4a8a0e80b72bc4572837915d9010e2c98f631d0a25cc80f401d8b8e007402380c100b6017c13285c900ce186c0399199129a037c0658201023e010c07c91f68087011c2e380c100be17240418079011a2504021407980be0994a3980788197017c02382650b8e46642e4805500fe086c07c91f7003e066c4a083cf09b601ac08489a31362265c4d589ad0676032a039c5c7003a011c060805b00ce01cc18440c1884a017c8ae807e80e7017c13280470b8e16dc30d87fb2c6a0c34104811f00e6066c0fa8203011a0384959848302ae01f442286b680e7082408f804700be1724185821b00fa03e40da845900e612fc17a80c0861708242e3805f2c6a0c3413285c90b6e186ca3980f9029a43fc3e5894110720d8c5438f8c8413017cb1a804704ca171c2e485b70c3601fc128821b01f208240cd808d01c2007c97c86b70c660ccc582814b0d3d08260238209036a0f9c3d591f68613016c00e80470b92019c38e819d06120c2c130821b036a0bda185c4db06c614da184c19d0e3a017c023806b0b92015403f8081043e1b6c07c81b50d6e0bd45ad89a71346265c4d589ad1492032a17ac21b00be09942e385b70c364be443a4043a37a010a176c05f04ca011c95980350a724d320fbc0bf160a1d6c3a34157811a05340ab41b589b602344a0890d122a246c16a8c9c81f3189c3078827124e318c14394c081d7017c1328047010a116410d810923ed016e00e805f008e016c07582ed043e01fa075c01d00b6019c02f80470b8e172430d894d01be0484b1a80eb157e1a4206fc04708364804ac8405b803a017c02385c700b6087c10e809300fe48d418480f90be5016e00e81f728e6011c2e385c90b6e186c06f81990242016c31981b523421be48a5802901d906d600e805f03ee186c2db85c728e6037c0cc8067246a016c8b0863322ba04840ad85c90f6e1c8c0da802901aa4d320dac047036a)) (q (ReplayFast.packedGroup 6 0x120c2e480690062032c052806701f70f9c3b3857a814b186ca3085c90ad213ac052864d299a0f7428840cb8c6600ec018801d0c360c6417f81490eba032cab7904f0f3d032e00e82ff00760c6c31980fb006205243ae811b06da05342e484730b8e10941df83190c36065c06594950f3d052607d85a700d104d609a87910f2e28e209aca170f12286207dc01d0c660bfc1df83b70906121c2e385c900d200c42db861b02c6060c10181f9031a44dc239835b09b603ec2bd845922e2008c26140fb8ad22d6c32484550d6d01a600e8069007600c410480fb0b8e16dc30d87e70c6a045c1d780370fb903ee00e806917be00ec01882090b6e03ea096c50f16e9040615c82c91f8903ee2e3861b022e0c3406ac1811f890296278863c80f327ac16589f480d3007401d82090062438c24b8483090e186c2e3863300f202944a687e700d218ec2ba857301761d8c0a694cd098611cc26d860b004a5372034c61b003a00ec10487e7129a171c01884f12b6613ac23994cd00d214448bd83a306d20d441a9899510ce0522052c03b0c660074104803121c6125c24184870c36029431d85750ae60f9c3b1971901770bfc10e822305f1029630d84eb08e6533428887030f6a44dc5948fc514260b544f44079803a00ec104803121c6120c02e87670ec65334275863b0aea06dc1998409003a00c401d820900ba1d9c8718763299a13ac31d84830aea06dc19982ff288218ccb8b40738f1e210202ec4830c3629fc4e0864d2796471201dc031003a16dc30d85c910f6518401d805c80cf11cc2d4403b890e00ec00e863300ce0ffc2e0861b28c221ec17281c7043e1afc1df80bb032d019e43d85c908e6019c9dd82df043e0c22033c40d0c36518417294b10442086c17a403b803a00c430d946110f617242db803b00bb212ca6685c709d6045c010855680770074018887b0b82121c30d94610b6e171c02e84070076019c3b186a5160a13ac3578a930c8e0b7a033d46114fe2dec4e0403b8062007443d803b0b92019c239807880cf219c0cb8e5c80bb21ec2e08483090e186ca3082e5038e088410d8c13020204242ba403b8c3651842db85c70c6600ec597954506d22c1201dc48328c200ec53f89c10ae60f9ca589570807710343b3876306120dd4352821f077613ac07d8574806300740188bdf0b3e00740d88209007600c45ef85b70c3617242e3805d0e5600dc1d785e728c21f9c11286490d4a009401583c90aad017600e81b1041200c4136803b17be0174032806717821322033cf3b08124a8a02ec01d00622f7c01d85c7117217240d8820904da186c03381cf025a089c9a688b300ba03544338305014a0d3c03940d5a97e1bd42c9909280bb22cc45c83770c6e26bc09a886707421c1c06a805c825b019c0d8801d00622f7c01d85c7117209b41bb863707460eb40cb80c3025a4d34459888f026b28d451889eb141228cc09a86a905123f12096c8f105360bf446a4067836200740188bdf0076171c45c85c9041209b430d83fd0812019c113834100e608dc02194bf025a04d211bc3050149089e01488eb118204b4182805c80cf00ec00e840907fa06c40188bdf0b8e22e42e4820904da186c0ad818d02b20a6c1a0813500e6019c33d868b044e091c11b429b9b8e23d20d8c03b003a00c45ef85b70c3617244259411081a21eca3085c7006e0ec41d781190b4606c4352887f10ce05644d88795135d00ee00e803117be167c01d4111a65a3e5c80085271f3900ee14d801d00622f7c136803b0c3617242e3811106161cac01b85192452130425c85e3065d05ce7e2855d0cee3e1482181731d450cbe7e28043060a0174076818d22ae2004179c5930b063d8a088c01d00622f7c2e4829b1f8a09b430d94990f4e00ac02188dd119a537408882c884db007430d808d269a0cbc28a8517299a082617983170646214413694dc80770a6c00e803117be186c2e483310e5600dc01d9461061a53349a684bd2452218c10443398b1216047ad42098b92186c104899106320cd6ab6879e84131e14a07864713a2055c219806704110cc62e48473144a287c3c98a12861b44dc4b6430b8062504214dc01d00622f7c2cf829a85df164445485851ee10a6e2db861b28c221ec01885c70362504400e884b17be0a6c185815b061a1934158837505de0ed4182810285df186ca30887b05dd0c36a0783f523821742185c61b28c221ec018801d109653345ef85c90616056405c861b28c221ec2e485c105ca071c60980210e1d0c2e14d887b0c365184018801d05df212ca66896d269a13040e3c61b28c221ec2e081c6853700c42e3801d17be1b92018c633006108de69c8d591aae0cc466f4227a11e3bf46fa8e7f1616356a0b2c6730e3d053e3e08807203d04b609683b9159e39ea096c1030b162a240b28ab88207089c1dc8e2e81cf0f7caf5407393a213cc13690f304621942033c14f0b02162c7da403180ce125c2418487003a16dc30d94610b8e00c417782ff043e0874111807307420eb44a69347006a04b408181e30bce22e434d84430b3e039a0dac1b513c107ae5088433103e391a073c23701ce3f1415186772191039e07c814f0cf2251414380e6829f3f1c2c28fb2820751844a69347081e179c34d8557020613d2096c61b28c229fc38486c9066501ce00e80310446) (q (ReplayFast.packedGroup 6 0x11cb8a888f0b8e02ec45c805d0b4616dc070805f04ca1724035861b058a01ec203884b2822073c2f383b114fe070426d886714ca1a2455a8ab10efa092a05dc01d00762f7c02e85a30062017c02380bb043e086c8c280df01d60bb401491b72a12231446e88f103ca1e642c98f6281d71cac1b383b681bf097410d8bdf0b46186c44780df0e5655b434282ec81bf2f7c8c2821b04a2087c12e83b707ea03ac374808b12ce04044a440cb808e209c0c092b28177007401d8bdf00ba168c018861b226e223c05d85d107ce20f406f80470b6e171c0708fc51296127205dc5b70b8e011c07080bb2e2a017c132861b28221cacab694cd14fe193419980bd06ea0b943cf86b30f4e1d5425c83b529aa065a05dc04706320bfc1ad80cb024a1cac1ba957280bb00c42e3803b003a2f7c313805d0dce02ec08183fd022220a402f82650c36052409691f7293206dc014881c820732bc2db85c7008e038402f82650b92189c0938103029e0bc4351869d0c1e209c4938c6328562ce4114414f84a2011c02f82650ff6186c09694990052504439594cd09d603ec618856d0f3d040e5ef861b2e2a04b4a4c802900560894a6e84db26ca533439585110ec60e9c3748fc50206242448682d11229049e023805f04ca03e410d8caf17be186c31a872b05da25b406a40f98c365c540968cb3293102ee00e803b006202ec657804700be09943fd83fd01f104461fe804700be0994b8a814900fd03e630d83350c6902ee00e803b17be167c05d40eba69a1c1c17640cb844a0edc01583750e0e4d3205dc01d00762f7c018888f0b8e01743738caf0c3618d439580bb04360bb44a4896712da030616a8fc48177007401d861b0c6a1cac5ef8031111e171c02e86e7008e017c13287fb195e16dc07085c9017625b4594934d05da1d3c1fa84fd043a50ac1da815b0196044205dc0a51f89017689b80668077171c018805f04ca011c00e861b090e120c31989630076017405d87790b4e1d7453f80c10dd6046c4a6840f0c5a03ac0e693792389030601d803100ba007424384830c66011c02f89630176169c2e3840b0182046a05dc5c700be099402385b70c3602ec4a6814903fe020403f81cd0d6e47dc3b186c88177017c13280470176087c35b83b7077e080c0fc8081039a174c30691708177017c1328047010601fc2e981fd21fe07342b4863a80cf098417f8409024e0d6a02ec031007618cc2e3801d0c36017405d86eb00ce253407c8933084503e630d801d006200ec02e80bb008e017c4b1848304ba03e2033c04700be258c3198483090e171c13285c90b6e186c07c821f0d6e0edc03380b9016a53341b391f681f3017c1328047010601fc2e980f902560ccc10b94dc81f313c4a5440bb803a00c401d805d008e017c4b186330b8e09942e485b706360c6413094fd05fe136405d40df81be19d433c907c81bf237c7d840bb876e0efc0338629030e5932033c3bf076e136c1358197138252e48b8405d808e017c4b18483090e09940b18caf03be017489b8763299a13ac31d857521fe02ec0db91f7066610241ad403b803a00ec03381d30b41019e2e3806700621bac30d803b129a0fa4023805f12c618cc241848704ca172407c80df08461ebc0f1875b005e085c10e94cd066613bc26184c509b6083498e815b033e053c2a9932d17863d1a0a7c439265a3d1c80a901710d64b3206fc0f900ce186c01d894d0062011c02f89630b8e09942e4801d00f6097406f83050d7e5374a3983330c52047425b95d5039d037e00e803100ce00ec207888f00f603e42e386eb008e017c4b186330906121c13285c90b6e136c0a7880f05ee04ac017821d01fe037c1de815307ea219ca5f8aad156a2aa452d83d31565053e30a803082973d6473c907920264e7c83d40f98b8e019c00e80310dd6186c01d894d008e017c4b18633090e09946578411111e05244b88251043647dc3d5891d01f201e47e24149823e0364a3990fe819719d433c894480cf00ec31980310b92007413094fd05fe101c1a9840b08120d442d1888f00ce5754b1594a102b613148a585e70196053c7e240cb9602202c0b282d303a1019e44785a30c66019c0a484db019619d464e40cb967a2cfa01dc031008e017c4b186330906121c2e382650b92007401d86eb0196167c2d087b10f66078c3ad875f09b600bc10b94cd269e0cca065c5c70076007401886eb008e017c4b18633090e099430d87b90196059c12e821f04a21adc1db83bf02960fd40cb864d016a4dfca8b41678196171c01d801d00621bac31987b9111e20ac023805f12c609942e4861b05ca059c0a48305023a51cc1db833307ea4af20b3c631006105260b982a28197171c01d801d00621bac31987b9111e20ac243805f0b92186c6578fc5014a1adc3b6845908be01f442b8210814b032c09080a481971754052c2a30cee42d201dc03100be00ecb1a85a0807700c431980470b8e00ec06087b8807700c401d801d0c660bfc1db82610632017c13280470c360fd489b879f06b61fec092826b209d019e0b39024807752c400e4031807600c400e8067041217242398a2b11c204b49a64069822e060446e932b11e1019e2e48069007600c400e861b0c660824a3080cb129a052405280668293007403484090816169a065c61b28c2007401d82090c66) (ReplayFast.packedGroup 6 0x3f4092812d808e098410d82eb23ed049600c85c908d203f430d946100320054041c04701062aec928411ba65a3e5207ec0fd003200c4088861b0b922e2c02a846d01d6046c09287a50fce38e456541258236015400c80311716186c2e480eb08da5184a0881110eb65334243812d043e26a430d85c9003204b411186bb024a02e43258239070504b600c805522aa036208dc055003203f40188b8b0c361724075846d0222046c3d287e71351046e2e4801908da03f402a811b142627a416a8fa51f2a3eac68c88e71e51046e00c80310c3600541ce803102e61ecc02a801901fa2e2c30d85c901d611b4a0881110eb60054a3084870b6e046c19e8ad3044608fc11c864703ee04b20b9c0fd0032186c00a82d700621ecc02a801901fa2e2c30d85c901d611b4a0881110eb60054243811b0446186ca3085c900320154092864b070608fc11c8b05025b0dd41dd815b227604b40ab8fa4824b191c5da411b8032186c00a837081fb00c430d946100325044088875b299a005424380fd008e097408d8125082a0384928864b14d216b40a5c0b92625049600c80312822044408d91550c36518407e898504ba1d6ca668015090e17245c5805505ba191c00e813302e6049405c83030295049638e819d14ce04920b9c6bb069a02e40a5d2510ea9046e018861b28c203f44c2825d003204443ad80150b922e2c20796f30c8e059c08d814b03da2a3208dc40f0235052e3d18a8d08d229e42a9814a82cf0dd41dd95e5032d03f6018861b28c20064a0881110eb6533400a84872b7617245c5805508da059c0b9915501fa0b943d29237030311b44d4803a81fb0064110821b1826087c11a87ab017a03f4aee95432b92516c2dd41738c365184a0884872b76172400c8055081e0b94110821b1826087c3d58109017a03f41df84c302b613145098999137e55340f08f4482cf0064018811102ce455402a85c9020a00ec20c846d1716036400e889500b9059e02a80190c3600c42e48105007610642368111002a0eac18482db055a225419e412d879a4cb480390090aaa397a018c055003200c405d812d0cea19e4828416593da17d44f7414f88d2053a0b1d1650275053e0239455010a0d24912413b8c3601c2096cfa5103e3eb2093d06b20224ca473b406b897e01aa092d06520164ca473a41118c3614ca081d0510b164192080c59f0d9903460688fe881f71dd451240f9983a311462584dd189d03ae8288d4f20ca41b458f900a81b30edc099801c81ab289451187890177415c83b86771f8900c600c80550c361724a08849928c216dc2e3853307ea02ec023825d130a168c06f803101aa038432585ad0bd22c74112832d08d203649a440e18b9200641e540d59056415c065d06b202213748394031912622e401883b7003902ee00c94110932172402a846d0b3e44dc4478b3516661e2483140818bae0072035c10909f50176099821f15a60b7411e833c807702248054031912622e4099401d9fd63f9c7f784dd1fad00662df8627003a2ebc01885c900321dc4045803b0e8201743078827124e2eec18783131fd5017600e80190ee200c401d8735226e1d045d791610e521cec014808b0a0e017c13285b70d4a13ac9b2853f099a15d402e8835158e03aa02ec61b003200c402f8265003a00ec394873b0b6e1a9427585070ee200a49b2853f01f615d431d804721fe4a1403f403b803a1264a0840198062011c00e8baf0c4e006401d832506420c8c30788270e964acc6328bbb16fa0c3c0eb82b9125500ee00c803100be007402e806b0e6a1d0401d842080d7017400c801d00d62e2c065801c80d700745c5803100be099400e805d003201acace8029010200eeb1a803a8103011c24c819107fa15442a7814903fe1f9403f808107f2042c8fb406b8062017c13280dd0039017600c801d175e0174070808b00d61cd48b080d5236e02ea06ac06b00ba038400c80d481d725b44ef895f1fed035600e8735006244dc5d791610056017c072821f01aa25b42a28a8703023e32035c01d17160384247805d01d60064035801c81d7038402e85c70dca00ac00c803100be00745d780e5043e03ac09991a71fed03ae87787e881cb58d4023923526250386018805f04ca007424c861b29320376285850929990066018805f04ca011c00e8baf093216dc30d8aeb00f609744448985282200642e0883917160b740e785c70e52488ca0785a5226e1a94014802b09c631ac070970d2626047406e40e1808e00ac11295d706960654480862b02d63ac2065c61b114e108200cc61b15d651844a68b8b0b8e107c12d80188177231446e88d907d6367c7588daf034e3ad2035cbaf093256743d391b711ea237446283eb1d6236bc0b5839106fe230446a88d9032a224c09d80e521de030c109405d95d6007201dc405083900662db831706924244ace80190fb900c62e385c9003a16dc313803100762cc4848403b88e60074470959c8063186ca30401d8062017c1328047003a00ec5ef805d00d644dc2d380f904ba098405d842306420f6c1ec812d0aed02ee5ef85c70b6e186c065806880d70174018803b003a2f7c30d80bb00d60974130894d084501ae05d861b129a01aa06fc2f305de0ce48428f5c80d70074018804700762f7c05d805d00be01ac26c842280d7007401d8bdf0062))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4070c0e1017503ae0c681212c55035605280430182011c2e480d500ce0492070c52f054503562e386e48183005423d85c70b9211b40758a250182284c45c962701aa021409f8007212d03063c880c08087005423d85c70b92570420694cf08da010c3b7810923de087c65a80e1077d04263b7840d021232d456986ce8213103416d8103ad2a1b9a052c5c9014a28ac132805f08e502962e395bb002a029424c88a7032229dc4518491262e187c2a784bb2a5e5d0415e810308120ff40ff95b1268e0dd43aa83bc82070efc65a821f02ae3f12052c5c70b6e00540818491262e042c15e80a508120ff49a38111021104160a492ac814b042c00a81030dfe171c98b84910b6e1724372888f0b3e32d40828fc500be0294088d0e512ba1ada085c1030c3e171c98b84910b6e172400a95c1081a010c06881f505b6088c17f942f05864d1c22f84bf252d040e2db85c9002a18d4243810308120ff49a3888f0b3e04140a4897121ca1adca9a91f682130054b1385c711721724add81b51f8a0c540ff8205040e1b642ea81eb02a605544c3814c8207040c31a84870b8e16dc2e480150dca223c2cf882b1f8a041402f80a521ca58dc35b410588e6287a081c635090e171c2db85c9002a570420694cf00861dbc06882db0dca11cca178cb501fb2b4c85a4043881a0c6437380fd05ba087c18483b7196a0d9402140fd86320ca420683dd22ee0eec65a80e18306010a068c21b04b64394609822102122a4a00cc019077239ca062c2e7146a1df451840bd9e7652ca040c48d048901c6a0d813880df17bc1a2406b8d42553a00dc01b00d5016e3c8882480ab119c12c40318dae0f0a00ec039057500562df8014803305b41dc8e22802b015400c80150c4e1bc401880d10c36006400a862700aa1bc401885c900de1c8c39b801d043e01c4045923328c220dc082846d00b501c600c801d046a186c00a85cd0c4e0154378803100de1cd48ae807104a204ea038c5c900e1007600c85c908d2015400c86270de200c438580150e6a172430d85cd0e6e007404080e1006e1c8c39780fd017a0cf40628327020503f602a80190c4e1bc401880150c361e7429940e18c36006400a85cd0c4e015437880310b9201bc39b873508da03ac00e8a13028a0e4c08d406f802a01bc313805500321bc401880d18f420442037c0150032186c2e694cf00dd0206828906d2016419427f80410afe05fc437406f8c4e015400c86f10062005439b82e5046a5a3c10f85c908da1cd4040406988420d3c03e820a802b172400c862700aa1bc40188069002a022c3b8806e80d3189c02a80190de200c400a8069023203843b8862700aa006437880310e8211a40688947007638e2075c46d13d10386313805500321bc401880150e5201a42f38110817b0fdc19e8ad3299a0c6c10b814b04710056313805500321bc40188015011603ac313805500321bc4018801500df18cc037401580d2189c02a80190de200c400a80e101fa011c30d85b70b8e058c29980eb28c21d8c01591a1075e53f411280bd084503f602a8019002a189c378803108da2384075c61b0b6e171c319811681c301a4313805500321bc4018861b129a5184075804704ba32bc07089530c9616b411240eb802a189c02a80190de200c4034811908da00ec068c61b0b6e171c319811712f217dc2f88939046a25da038c46d01d6021411a89a880d3189c02a80190de200c430d85b70b92171c3198015022e022c034917d046a192c118807104ba11b44bc874d007501a630d862700aa006437880310c6616dc2e38015022e00ac01b8225112601a4313805500321bc4018861b0c6616dc2e38015022e022c2e482dd055a11a4085405b9c72016c068401580aa006431386f10062186c00a861b01f9041609694cc82070fdc19e831b02e62bda037c61b0f4e01bc29940fda81e14ca042ca230be22882018c0190c3600c42e68085282102f61288235236a12cc32887670179021624b848702060214018801902221b4c3b38763299a04b4082812701fa46ac2118351029d049e0968047043a13a40a74105890e00c400c81110ece1b4c0818763299a04b404285b7092e011c30d80e10c9616b458e822509d211a49a44103a822006423880850dda015406a8103003200c404281110ece1b4c24c85c90dda015408282b32a86169c8b2831b083e2a0c0d581c5032e049c43384028207006404281030b921bb402a81810032021402a85c90b8e11b445c80d48207186c3f382d9049e4c0a042c0310032186c2e68084817b02f43524085803217242348031032a06c402c95e101161dc48d5807b008e006402a861b28c214cc3b180bb299a04b40428103065a0c6c10b9473056a09043a9812a820744dc2d3833d020620aa085d137067a00ea05ec26104a247dc942925121fe13b405e810a8363006423881b0836f06ecb2441b18362006402a81b70176284c3c88a24836f0064aa1823505c906c600c8471032b00c430d9461032a172400c80550b6e171c110821b230a087c299801528221d8c243849901aa304c3d581b10612059c4a88135024d06c68aa8133026a3fda0cad1370b92006402a80d500760b74156833c82e70484a2a4163864e0f6c1eb83ee824b4944ad740fda8e6058a018c0312822121c30d946100320054088875b299a) (ReplayFast.packedGroup 6 0x1dcc00a86610166373479a8037000e06947d793df1a4e02d62328c46816702d405940d584ee05d48ca40d18faa50c205ac673011102ce33080b480ff198400d8015205219cc00a807f016616fc86340b38082127c442407f8b7e3e0a03cce1722863c8200dc01b20f6006c037c0150b7e01e200dc0b30cc601fc05980d101aa036406e806f1fd6109c3a88773002a01040708fa50956022c30c828b01c60614b1e81af10a65994017801b1c8e1dac0bd8097155e29748f087d281c70a2c30c8ec1074a141407140e180fe03447f580b30ea21dcc2df80e081c705ac25340e1851601ec24c801508da228c57f40dd80de3fac8b9941f052e010413e8ef680df00540378fb081b3034406c80d50166109c7f580410b7e037206cc07f10f6034405985bf0cb631a406c40dd8cb64b8484340db84ce4daa06cc773002a032c01b40d5a026034633080b3802a02cc84040cba88e0abc15594b125a902ce00a80b3018b127c2c280c1981e12c205dc0151f8502d600a80b38b7e19cc820407f8ee601fa052c6270c1e0062042c0151c0901fe43d801880fb005484040798ce6305a037c7730e82229c0c8840d2b7a1bfc9808cb4806f01fc05a806f1f6d00662df8037010a006403c8741174e00542e4807c80f3021401b8015057a3f14447859f00f1021601b80150b7e172403f8069016a425c6fa8b6d1f6d01be3319096806f16fc01b405d8072010469c4037803200dc2e480bb002a017408c80c50d9e11cc4d495550109017600c805d01661d042e480bb1fee005405286cf00de087c1c0406fa99e172400a82dd08e601ba05dc01901760464200805d0e82005401b80c501823fac065821f0c11032e0a1847313510316200825d018a508416f40c1802a00ea05dc019002a46bc052878481671d043949161106e0614286832b165501762e480c100ba006405d8015006e468434980b3018b100420980ca8183017420680bba99e0054059c0b3213a37ec05d901e81671b3c32e90d9219e1374824405d8032017400a8119235e030202ec019002a46bc02e80a5a2fa5cbc4c84069a032196c80e405d8b3e2ca201dc6730cc20224820401f8cc23f0a00cc5bf0b92017400f8499003200ec07180dd014a1ae400a80b300d2589c23480fa8167006402e803b002a589c00f86ed0f02005416084992b7618d42db92db0c3e0354052803108be017c8a780b3036a3f12052c549040a154201dc01500ba171c45c80a508d211ec01d40bb9376358201dc0850075029602e85b70802104c4188015014a11cc200805f24f609940a440a594564d1c06880a4816703ac0598b971fd501a60348fc480bb44dc00c805d003e005424c81d90c4e228c31a80d507e501f603e881f216901a605d80071bf62eac80f405d803e126400c8015299e228c31a85c90b8e01a423680c51fee1b9406a805d0d9d035630f85c906de0f7cb10832b238e0b32062d137196901a600f84990c6a172400a88a32b76533c00c9137196a3fdc239806905ba01bc3674069aaaa087c22b945d026651b40c29620803f00540349627003e00642e388b90189032e12e8104818b17240608ff7018a407c356908c818b001c06540c18b3e031205ac65b0cea3ee203fc679103e19847ea4069803e00642e4913700d2030409a80150c4e02ec5d3852f00fb42746fd8f7f203d01a62e494cf08da44dc00a847b00762b4c10f810125ba036409980071fd500ee01d80070285007e05a80470b92017c00a8019003e1bb4add82650b8e30fcb1a859f00fe0974aaa821f00fa01a420e845f07aa1db4ad981ad247101fe2e385b7008e0054b13801901ca01fc017821d0402535c0a4871b07aa035427040b58b9202d42398a2a81ab52fc35386730de502d62db801f0032005405a914f1062100406840b5802a006400f86ed2c4e02d43c082c1036a3f147c680eb0166261c1be40b58b6e172400a801f082610049a38473014b116ca1782de803f005400f86d10da632d46388cb10cba32da021c58f227a0234249401f803e171c00c838b008647bc10f813510e1010e2e380430dca04d2021c01f002a3f1415e81b4803f171c2db85c900320054418801f23de087c0688043196a4b74099891f0b3e20aa021d5bb002a3fdc099839707be056494f80a5265a010a052c7bb213a0a946fd40439bd640f481a822d1dd5007ea6785c70b6e172400a82dd26da50bc00f83190dce32d419f86ce803f00542db82dd285e4db441885c70b9256ec00c8103196a3fdc00f86df0b6e172413a852b14ce1b3a00fc15b02b2012c06d929705850066add85c9014a006434986d10da6010c24c88a7032229dc2a79419003e328c10395d4808717243138043018203e42978c2116fe2eac5f54019814a171c2e4801500321264453819114ee228c24893172a5e11a400f83fd081a03040968082803f1724234801508f60efc65a821f01f9006605285c90086030406a83fd029203848fb801f003202ec7e282990545007e05a87e4803303541fe80a50086030407091f7008e086c00f85c711720054b13862701d6059436c80190a5e0ee454f40eb840a0c52070c0d50812029402180c107fa494402385c92b5d035605280430182171c2e4801501aa47bc10f83b7077e1dac0c68cb50c4e038206ac0a5008603042e385c90c4e035418c86e701d6)) (q (ReplayFast.packedGroup 6 0x3d4c736900f081a50dc8b987d30fae37a488087cf02b3014c5b882972e5a2f3a0a9c51b019a05440a981578cba16fc7a741538c32128400a80cb02aa50dc3ed87d30f8644040ab850302a61ef4009827f0b7e19744ba415799de4b5c6d141559b260ecc66d41538a06186425094370fa6440494087bd04e20034a3b8dde8197001c08480ca82a30054814414b860a562c0c3814b15c21a3497c83650e7a0ef20a5c3050c2505269d687d32a15049e3e190fd08ed01f624f90ac808b127c0a5401f8292049c022807d002a007a0a4cfb100fb011433c80450cc601f4093c1491f82049c33680448293049c33c8044824f3ec483f866f008903ee0038dec80b3001c802404580b203ec02280152356381c7e280fd21750116093804501f6189c307801500b204640a48142824f016407d80450c4e183c0938149002a053a0a4c05f04ca166c0a4414f8cca1122093c04501f600543328078801318dc0044115836659b207dc0fb1f8203ec08a8044801319a4093400382da2c24001800881f7011407d86710089053622c94e3109101160228fb0829311945df814929c101fe19392da808b016402291ab00fe37c20a4c4f109d617640a4407f802a01fa0a4c5df082e122c3b04045808a3ec209fc495256d04ce0248463187d01168418059235637c4022807f81fa4202022d07f027e0164b0791ab008a1044606873900fd0116149921923563fac0a481331be636948e5819f008a365412487db0fa61f0c87e967082673fac1498133012905267f5921904aa1a9c022c04509ed04ce3e990fd0fb61f0c1499219026641347768803239504fe83f80592c1e48648d5813f1bee414c77f816d25cd04fe09f8afb209504fe8d58df082671d742cd84a9026602540cf87d30c7e1cca03fd0891f6641346f984a900fd04ee00390588273140c27f8ef080f3001c8304059824a1724092813900f2052409d8fc51f32189c30780590b3a0f1c0ad81911b6a181a02ccfbd00b23eec9fa897d1c9104ee09286270272183c03c8149029a001c8028139024a01e40a4813b000e189c307814d0202418a09dc0070c4e183c09d813e829b01642328f3b037104fe02c8c7520b611940dc413b802a04ec09f414980f204e4092801502865b7c003867720b901e6092807902923f142ce97371f31052609c812500f200540a48ddf01fa40a20a5c4a31f21052609286270c1e048600c81018b3a5cda03cc13900f205247de8f991f7613fc2bf8119224a392402281210201052603c8139028b049400a814399163efa03cc125002a01e46ff80fd215901e609c8125002a01e4052c665205101e609285bf0272049400a80a500f204fe3328e8f27ea429203cc1510f66199403c41399f6204e42df8124827701644be4139824a01f432f907c81fb0a742578619050e20545f287e101f904d60bf8a9080f3010471d80910fa601e433b90d280f319dc03c4133968e0252077c18901dd049609280d11f8104b60c993d0824f3efca128fc2824b0344b3e8fb11f321714afb411b8daa117208cc0071f4d045e00380b51f4d045633480071f4e588c7df411189fe15fc896410b8226398a084cf3b183904160759425216d040e77794a51fc9040613188f881df49e4992960103a9034606880ef2cfa409a07ec001223903ee0758677016a42c207ccee9195a3f82077c67101a259f480940eb800e417a072c5871ed5035601c824c81a3171406880d52be5038e73890591dde0ea47f240e19902471a06ec2c72db5035633880d1a0fe1714b0640c58b3a5ab403440b38eda58c4077407f94c637ca03bd62f1aa901be32583e722f101ae23085db22b22b32034c4950a9a142c284928c80bb0054859405b851614f200dc01b20f6006c03740378262537200dc01b0ee600542df80368037017400d807700fe01a400a805b1fd601ac24c87730ea216242d28015114628d2035c3ed0b1205d406a8df900f6357ca1887d9101257340f9819f0346044c78091c71d05016e3b980150b1201ac3a885a509321dcc45187412b7615245a286c30f12016cad38b4280d71d04add801518de01ac0208e830b4a1d0424c801523b6152478084c502ba1fe421f406980ee00542df806880bb017403f807701663fac83c80c5084e05e4389884c818b162400a908b09fe05e4389884e80bb01fc03b801b002a017406e40b380ee01fc00d80b3002a03743b985a3018a12ac3a885890cc63ecc27f8177002a111c72380d110e615942b384e5033e068c760818723ca2962062c589002a422c7dc84ff02ee031489294490e163a0c3ec88092bbe0454780819f2b765c7a06ecf970cc64072059c0b300fe01dc06e865b2ea644acb6540dd802a03742c4908b09fe01040bb80e11bf201ec6af93f9224a21bc3ec8e830e161e4440495bb03e2067c0d1971f1e01038625681a52ab650c206ec5890ea21ddc84584ff018b010496440b3803601fc03b805d802a40543b985a302ee13fc80e84ab0ea216243b98619016601ec69c805d27f221bc3e987910f7a260cb138968816712ac6ee81a5054a21e203fc01b1eb201de33c80c50cc219cc059808b00fe12642c2801b00ee1dcc00a8f531f4630f4820807b1a8a5d2401c8ee901ba3f8439883ed02ea39b404881132439037624c874103162f442d840d985163d0a059c5850036) (q (ReplayFast.packedGroup 6 0x54c05ed36b082652ba05bc007021200e405b8015056624fc05e92f7086a3cdc7a8806523b2176c088845f0c9e15c47a640bd802a53b4a778669201502de8078f531fc201948b9913b0d563ba2036c025026a01b405b858d017a336c66084a31c8502f605b81d90a36067409a81d902164d1205bc0b71a7604d493b865d1bbe309c61182a6816f02dc6828d291a8a330400a84a31a8624fc23f866d02222adc67740b7800e02dc7eb8435201e376c00a84a3201a24fc23f866d02223b6c8089219201102de09a809502a204d493b87d3220224fc81485db1bbe2dc414b8fd9204e02c6336902b111a04448114095a4ee1f4c8808039012a41046f28f4f1fba0054251805316e23ffc81f933d052e19b4088819f0d9e2f9c81b4095a4ee1f4c8808673140e00546f48f5320922dc47b38419060d01b6012813500da128404a858d006e390c66d4095800e401409a851b1e9201948b99589033644f422689a480db001c036858d012a336c6948d371a8a50dc032801505661f640568d432252067c92288bf019d02560368135000e4fe43ec880920520acc802858d23b2067c08581ee80db001c036809529da34da04ac135000e49dc3ea88592a6653b421a93cd201101b60038e6d1ea605940d1402580da21ec01280b7012a00dc69d4095812a351400a8d430cda19a40584095816e4fe43e99101012a02bc07882970a0102be9fc87d510b2005481286692a4e379a04ad3f90fa644040bb8de9094603548f393912076067c60d8ee8804b026443d806d016e00945b98037118e16fcb55403789424fea012c0b702ee163400383050096009469b8d4500ca005415980ad1a86067c14780950fa61f6487e8809225207bc08695d519de14b40579450804b02dc0bb858d27f21f6c3ec87c3101200dc12f85bf29ba085401280bd056602b4a7282da817b41141478195274900de05b93f90fb220240bb80070212163401b904120160accb8091d9033e07bc915851b002a126c9fc87d92252022c2c681d91dca5d24ae390370e16072c9bc88ed080e059a01bd3f90faa2164003866927f6523c3398037002a0acc8069039208e5b04b794037a01e5324b6080370e3102de05e80b71b62032c7a984df02ae3d42065cdb10946341401c80151ea2185c147866917ca05cc7a740b78a365704206870b28561bf405b92ed02aa032c6a086691a8600543d98d450cc2351a065c51b2b821034a1586fd25da055489980ca816f001c28d93f32b1602dc80484c5063d032eae0840d28561bf428d92ed0196055612f85bf0b865bcc3a140b780960234ac580b72baa0d9494b8ad5249d032e206942b06ba063406180cb002a086412181551bca3b9481f84a302da2f5c30b92810fa505560aa8f6702da1fc20aac6691bcd032e61d8c371bd23ba4251816d17ae1f4c8809281003a09cc5b840bd817a032c0a985bf0cae3d420a9c65d1e9d032eae0840d28561bf40659739000e033632e900a819745cc976941e817b001c05e8f53002a0acc7a8866d1eaa103c16d825f0cd23d3a05ec1092b8210340b2942b27921bf4976941f201d01b6065887b00da128405e93fb19b502f6250851b03b213e436540b19a8e5c4c6a0406d8162398c0368d45002a05546a186691a8101b60368de9002a05540c3406d8b1a044c9de83e9286e1f5c3e787d3220200fc0298b71060e01b2058c007021202c405e8e5f1cda0194b8082b3015a0adc92081bf1826576a05ec0b10a36076427c8007007e40a400a82b3019a34dcb8091d9017a071420382ff1a7e1e2c13540cda86e1f6440487d70f9e00fc2c68007221a044c0cf91d9015a4034028866d00da4dd480840b18a36076427c858d000e065c0588e6d19b6388400a97491cd6399c12988d2816350dc3e987d70fb243f43f59129019a005415980cf033e02c2067d4370fb220241e0910d19dd02c601f91d9015a403476d8051051e02c40b4890f14da09e43df40cd807e351477481130162571c9de80cf0e1633ca065c87b0196054c066817b02b2195c7354159800e19840d297132022056477541a58cba001c77281592015033600380cd034a397ca768e6c834b069421a8f531d620194159850326d2321a0d2c00702124f240d1c007201e3ba40accc5d209d0336065851b019a10340ac8e6b1cda364c66d8e210c2e0a3c02984a300720f940018be50cda399c0cf829717ce39ba0acc15502b103360668f51032e0a3c4cf41958cda0a5cb79904882b334ec0ac81879bce19a46f24159a86e1f5c3e787d3220205620a9c87b0196001c0a9817b1e92060c8b9900d1cbe0a3c0be899e82f705ec0c38e6b09be364a0c3d43703031f4c88092d71bbd05ee66084df1a85054e7a4887b0196001c0b2815302fa39ac6c98cdb0c2e0a3c25180390cd22f947348173852e03c20a9c00702ca21ec065815282cb45cc0d7922d201d054e0c1815302aa39ac6c98cdb02bb185c14780f1094600e4b6b4155a86e1f4c88087db0f8603c414b85011982350ca3b828f2ca9054e0a988d31cd5054e0a981550946377a0aad4370fa60574a1b87d510b205520aed03f0cda185c1479043121e48643de84ff206d0556a9986730cd22b220a9d0450cd24102065c15302ba055c06585bf02aa05f43b4415582aa50dc3e991012d56058e96b865d1bc9057600a80071a8a) (ReplayFast.packedGroup 6 0x1c0668053094600e463d8c770c2e0a3c90f8be525fa0074150829f0686043c41141738cd202c402c826882a70054851810b8cd24282084c4d3092a14340c483a9267102de286808d2cde511402180bf06564f0a02cc5070b323cc443e855b0e4a13ac9464035804a21ec01a80b72042068c02c902902e6001c0848473170a52540cb8499030e042c3a08f49034a14340c5919728d9042e2398499170a022c0a981a50a1a1cc424981290216187c32293a7068e06520d2c0392046492476f41878932022c28389550926187432291d90062061a0b9c007007205cc0c0c4730301068e81485bf032d066e032808b0b6213ac2fd9494832f2dcc8134173a96a05ccac095931fae0a5c13e8eda83034dac5c29495063a0c6c9824173832210342cc93ee82d3167420c8065296a4dacac486e325bd02de01a9029052216fc6ef84df204d00d601a807f800e41842e280ca806b02dc012887b030200d40b981690b9200e40cd81a3092a3cec032808b01ca12c479388590faa49dc0ad807f171e013caf486830a1a3444a1181bf032e117c2d58625088216ca03fc065009a134c8a4807f08be43a48ec407f809a134c8a4923d00fe117a0d1c4a12cb105a60b981a302d1061e283818683471254045850728463cec9f5861d0a0e3cec032808b283e413c322845f030f13ac2b587270e7615220b9cf3b0116118451e85bd170a5254a1185d902e6061a0cecf6b18e63a320caca550c8629020b9c08b1e7628f4a118461170a17642ef94950b7a125427886250df205cc2cb91510ec100d60c0887b0c4e171401c80350336195ca5390ad093e161c0a6c28f1e4d04c62c380f8806b189c79d80650116141ca11804f0cae413c0e481c5033a05340ca845f026216ac4308034832b141c79d808b09d615ac2208194833b141c07884d3032a165c33690ba80ff01fcb0d419b80ca022c9b5941f209e0c740cb90e908bd065e2b787c8832b125494686f90a91061e312869b23f1060685285c50cba42820bdc1b32cdd05be2e480ea816f05bcb4584df016d046e36b811a82e710ec85b416f8b9217140b4d0b10cba42da0b3cc150cba19cc70d409d8fae1f3c3e9910100a602749974165a5ba479439b83ba82c71544132909082733c2c7018e8d161642aa072c0e52155009609c80251f310576078928c82b305e40b78eb0822b166c08a4143802a3f0209cc02500da0054092406d8b8a050a012c06d004a055a09ac1351b0d029eac082af014d00de00a8d5116aa49d491693cd2546008c0cf81af1a9a04e4678828f006e22046958cdd02461f920abc0071a9105562df974c82a333f4281815081f7128467c8150804b009403680fa82a3146c7f98cfd01e61864145836108f230aa088c111028f00546b44135806e33fa088c6690162359a07dc87b194e03ec6b580b11af235a2001c4a31af6000c67e40fb802a35aa06ad5510f51024639b8147077d000ea5281a70fa621a400180910c0a00041c481e880db009406a806c81f3044c639404386de1c1402140e981d25bd442388ac81e3133c29840d58cae1714ba140a78376029c01193b30a265414ad891550d3606da065c0072b4501b601280cb00da53b4012806d000e035406ec6690b8a417206ad4ed000e02b204acc0924ea0184a1394ed0566025406a8c550bca304a06ac669000e19b483b4095800e48b40d793cd29da00548378ef518022f5a036c02500da0254065d075016f17149bd40b18162032a04ac015012a02dc06a85c52161035600a80cf002a035401c8053094642ac642857f07ca1bbc7938f0b1d1a0a2c1078ff281ab005490c8f0b0072014c251816d17ae4cf43e9819f220254ec5f340cf8ce642e205bc0950cd2057401c805304d2033c854857f09fe02dc029803907ca128c30b828f2d0e2f943e982972db217947f88f09041e060c487817d1d15033e2518617051e5a1c5f287d3052e44049a58be68197118451580ca8163118456685db145613ac16386490ec64982036c025016201b2066ce011bda2e0c065c46104ae037205bc2952259025605b806d176e025205bc0b1176e19a42e28f68816321ec70280fb015f2e0c334866d1c02095c70340ad802a417a04acf6d012700547b5406d9c0a00547014037851a11fa012c02510f601b469d8037012602b480d825f27f21f4c8808095002a37a45bc82de815b4fe43ea88590fa6440405781632a4e37a2049c03701263f640bf818124ed024e01b80930b7e02560039029127e40142ed8fd9204e46043e991011bbe2de405840938126005404a851b0a5205fc4db40939fc205fc04a4037816e00dc05b804b019a16fc9fc87d510b21f6489481770b1a001c28d849b01263f5c065900c8127163403280930566176c056845f0c9e523c2b89022812701947f09045248a03e481d8093222a16bc62640cd800e0334807900b002a19a480640cda7f21f4c87e87db0f8605dc0258065019a00547f093fb05161c6409880932d3e3ba2066d3f90faa21643e990fd0fb61f0c0bb80cd056602b40cf80cf1042016ca478ee7038a40e2067cff30cd23f72066d3f90fb244a40bb858d1fc24114065d24727f502de00380b701963d242df80cd0cae4032066c25f0a364dac8b9904f296a104c091830303ce0d6c371859f111e1984baa8ff6819702dc00380cd016e)))) (q (q (ReplayFast.packedGroup 6 0x128400a807c806700540198435000e16fc8308101000e197433090768067013400a80a900a200cc04a8f830ce63e2a04ac015009a02a402880330cc23dba028c015086e014404a40a9886e006c05480db1edd02be250849f21b102a600a8169012b01b4250849f1ef901b6b9b857d0181014600a8180809b0144026892d000e0054af180c1000e478a028c50709320054026843524be1b842cc9581276647742a482af179a0afa026c43700973cec0548f3b0335008643d801d004a00ec010804b266a239c855404b80964cd4075404ba66a012c21b804d1ed5012e0258f6b2b2653b40b4904f033e42ac7858505190e3a9c3308ea48097012c7b5404da9da0602025c04b04be01949b5818f0246104c18180b306b65d5ca4a4021803a001c010933520bd0086026803b003a008402880652b2a5d1499640518042013400e8025007659d401e8f0b25ea525a026c03b004a007443d8b8d0a0e06ec2cc95c32b024fc49d98063055e01441998413280e0434a3f403b804a007443d804d018e022400a806d007602542fe82331b79025600a865d1c2501b609080c6809b009400e80c70112005449685ef02ce00ee01e89c52261009600e887b004a005499a80c70076025402680151ed65d7c855404d804a007400a8007266a417c43d801d004a00ec00a80c7012a0acc99a91d9038a11bc996403ba66a0132012c03b0042007401e887b015e02dc012806d019602f406440cb96ce10d205cc361051611da036c025000e01b48304033886e0602012c5bf007a12849fd80cb006602e4066802510b1033632e8602804b109c41d8024806712849fd84352b5a128401940cb8b7e01b40654025804a10fa064c0c9289253c47be40c98faa2164a9990ac817b56b401e92f501ed02e62508427286255343e987d510b21474258403380663ac205bc0af216e12849fd8f6b000e417ca5a9173016e21643ea8bd71e1502dea9990aa815f428c852813b015e16fc05b80b90cba3dca05cc65d11ce42f205bc5bf015e10dc38c90e90cba4cb48ec81c5047502be00380af017a41a2057c00700da16fc32e906480db10dca5a85bf030100ee00e806d214a381404485ef086e5c2c6dd87e316e20a5c01d80af1f165bc406c40af81124ca46dd80c71d1e0a2c33980c90f6642ea036c5fd00390096290930880434cd400ec01d1f320074012802100d901ae3348dc8804300547e0811910f657dc24a8937159a118400b80210dae11145ca806a80db007403640938322554a012c01d004a3eea00ec093003a34ea054c71908e6061ca4a4093803a024c0ab409d800e3542049c01d10f60444049405b8f8643f402d4093803a17246b48b731ad501a60c480e080b32e7c04f404d802a428a01ac8ed02b9009e5298385149500760138007200a00d4a76801c804f00d400e8007002a009443d8059004e417c0268069086a0acc003813b0212024c0cf905b026239c2049c109000e5be2034c435000e416cba48eee809b001c02681c500d24162026c13b011612544768435000e19a4034819f0126056c0af8e351de62ee402684d301d202e49304093800e49dc3ed87d31dde1f0c87e805b0cda3f9466a906280d3141c88b8ce6804f21ec0128035003a0164159801523b2009c0348093093e42aa049c0150566476403480e51e7612c442c87d524ee024c04e88b50152042474640a982ea3fcc1078578813b056c79d8065011600547ba84950a1a0424a118b8f0c42172c51481632ce6152a049c15b08de4c6c1dc80932e8a38fa049cf3b00ca0134269812d247a452407383d9017251a439683ba80d3067c79d808b002a024c851849511da4a3407884eb020e156c0ce85912171009e01a801d10f6009402c8069013a0acc8ec819f20e202a408486691ed2009c07c8e8a815341c43348f691e125d24854409d8cd2154c01c8525093e0532034c0690cd2022c15991d9038a067c83880392d0e1f6c3e987c321fa19b478490b5132633543084069a0e2042a02cc007002a53b4604927508e2005c02c906718ae14d202cd275002e02a460494ed000e04ec24a844509a2132c8b2925d242219a4629401d803a00d400a902700b200746ef828f16a63d2202cc01d000e401400e8ddf004a00d400e9021002a21ec813882100b20a3c251803923021f4c880926f204619b40d3902b1dbe167420c81850139016601c96ef0b6a141c2cc8f3109462dc49378297033e36b4926862309d6594200ec007006a009400e8059086a04ec6f68007002a417c0349277059e22d40af80e280d30054003905f09461f4c880953124de19b482d819f2396418a02cc025006a007402c8007002a417c003866920b901660128035003a001c6f68035004a007409d8007002a21ec82f828f094646043e9910124de067c0038c4900723c9c336857d20c610648e5809d20b617e40c88102803b005443d801d015e380a00ec87b016200740a9801500a601648588f6b16a6076c977867329123a3485c857d09a60a2c46d405990f602c43348f69051e2d4a00ec87b016200540a980cd1c0600540588059216200741458ff3018a033a00ec015190a320c63f85cb094642c424a9181003a1f4c33980c3220242e409c926f00d2067c05b40c5881a031202cc0b1002a42c400a8059019d033643d80b102a605cc334887b0162) (ReplayFast.packedGroup 6 0x6c00180210065009616280d08023195c01080111ad10086010801b02ad008600a801b1ad61994001401b8df60082008c6650041003e85293291d1d000e0018021003a003c008801b00da0104a61803a8037342c00a973b10b2523c6be84a10cc212c42f68d7e802300740108003001e00440368d63003a003c010944918023592008c041002a342c01b95a51add003e0128021003a21ec0078d89086e012c00a8089125a07ea007c01d0042000c0079335028d003e0208d6b0942358c4428d0a800700840ab8003004a008400e800f0022005400d40118022006e8b980c6802345cc0088c792ad202240228c0f007900468b98183002210340b280890bde10dc23980912a7e03d2008d3f31ac64ca4670400f90f6007401080250006004400780c7032255a423a801a807b19742588d7d0b0a362a007c437296a53b40074011804a007400894ed00a100460128021003a21ec0088cf5008217f46ba92f51711004621b94b5001f036c0c04003800e008400e8011002a00cc008800f00060094010801d1816014403282b32cc601c400a817528621f5442c803ba66a09ba008c00700423524605801d0042000c0088d0b007600f499a8d86807b05d4a1887d510b22dcc137403b9a1605d4a1887d510b20554a478d7c8023003c010801d1a5a56b4026400f8022003c0018021003a302cac68cf5028e50c414a87db0fa6342c2278cc48023007401080250006003c0088d0319da32fc69a949703422a743e9401180225634a1887d321fa1f6c3e18cf50bfa0a2c09e8cce802332f45af8d14801f0094010801d001e0054003801100674cd46a84011856600548ec819f17ba5634a1893350fb61f4c02d8cfc801f000c010801d001e00ec0198ced1a6a00447f74033807a33fc6be958d006500f66b2801119e900ee68a8d031d62343cac684a100e9003e003800f0042007443d8d49086e012c6c4400f8042358c0078003004a008400e803d002a031c00382b30076340c695944900ca3004b318fee807701c40bc858d05660054a2487d90faa44a442c803b002a001c0e291d90fde354201ec00300420074685803780c635aa019c22b2861003e0018199004200dc012801d007a003c6978d0d19ee331c0d083610066266a007c00f00a30054063400f806e003a01ec003004200740288015007a0074010800300a201c400a803700fa4cd467e407d808250c499a88850fb61f4c7f987c321fa02e2038c01500db4cd46894051806e001c0078d2f19ee352c6ba8041286201941b088052ad609f2007c00f00a233fc031c04109422212028c58d00a234d4020943106c20a2c44287db024e1f4a028c42709424f84258400f9a2a340c0078eb080774cd4a188d73180235ea01bc0371a5e34340b08cf6806f05644198d028007009400e887b000600dc01d80512b26031a028c43709324ae4286818518b2006200dc437003635b201dc0370042007401d8bdd002a34d47f78ced084e18649c481368077008400e958d007500de00185070b32302c01b81b322c605ea01bc01d266a000c0128021003a21ec01b8cfd008209f414b9581018d00de01b847d00770a2c3034037893216642838437031e3fec8c191610932141c79885630b7e124c2398947122e0e1c4ac403383ce2692001c033004a00745ee8003018e45cc010801d266a0272001c01d00420094019803d007600dc99a8ed70006333201bc01d00420094019887b007a00ec99a80511b0e53b4003803680a3008400e933501f500f699a8d728077031c9e694b51aa604d499a815080670094010801d006600f4019803b008206bc0319173002a10dc0288d2f1aea352c14585bf1ae211b42f5910480a326d4038801500a201b47f793f519b101466be9681247500ce01d8015006652d4053403b80a20054079803b1a5e35d46b78cf7218201d6282836105161864335403b87a2014400a803b00a233e40798041002a01b467f8d7d04fa0d84145849f012e19ac3e9827b244101b6020842725c23592028c0151ad6001cb2785fc809b35ac5af8cc4807b0054044803d0cba35d40bf8d34807b50c42fe87d51aea59146be4033a7e601c4019403b99ea01d4a1885fd0fa635d466796a91af900ceaa685fd2d01009668e802180420074b3e8021002a3f0c0108033004a00745358015007a01b2019c02101760094010801d125a29aa012c021004a00747dd967d002a3cb4b1293fa804b00840928021003a00cc0128fc5086e006a019c021004a156400e8fbb0066589400a967c80674ca425888591c921f549f98bd71d8500960128021003a00cc026803a807b128424f8fd080773e347dd817f286230047de4033804a00cc39b84110b36008400e843700761ecc64e8e4b2a9a2844a20811512161ee201dc033004a008401d801c806700847c6801d0d5a00847c68033000e007421b8fa9283e00f49f98c9d28b2392a01ec2971f1a00f413e8ec480670094010801d006601367dd803ba6521ecc7244033802a3f0c6e18b5f1f19009609280218076009400e803d10f6008400a804d0066001c028882d00fa1224a6184b080fb0054416806c80a300cc026801500a201f404a88cf0182127c057867321a50256330803d27622164a47865d21a901f679d84370036076424c85a500fa21646ae968880fb523c857405180da)) (q (ReplayFast.packedGroup 6 0x10342e4808908e6519c578807d28561ecc03891370ed62bf2014c07b007600e40bf80970fa6210cacf804d22e62e0405d402182da140ca8587db0fa61f0c94393a52bce013200dc00900f2196400d401d8b92027200dc09d00f200242df865f00cd004e06d800581b20a3c009801b000a00ec00791810fb61f5443b801d0122008403380e10cce1c2c43e8070804301b403580d5058a1c842f78034803b0a3c8c087db0f8621dc3e9806d00d6185c07080690e1a1c540144013803603543908005016a00ec147861700a646043ed87d310ee1f0c88090fd002602442cc8c330a0e031409f807d01760ee426591fd033e448c3b1928c8027210c880803b00a602d406a85cb092a12b45ac9487033e02ecb37808d0a1a51141ae80bf05064f0c009804d0f7a1584225401b800a035402a8b4d00ce013400d801d012200cc3338070803b03540078617051e015403386272a5a199c3e98071251e032c03e401b80aa019c05a825d0e42008400d80bd00fa199c01f8071003a4a4435580ba8053440401c805325060f945ac8013085a10ac0d48687050500163138125051e001c43d806d00d6035416280050076014c8c087d30faa44049a180910052003c0188067006b02c45f1804c80630a3c8c087db10ee185c33380e100d201c438580bd0eba5c6c8ae85408053001c01d8053051e46043e991012686024443d80b501aa013c24a80e305d200f42698035017600a404781a1006203b2071c03b000e4bbc03e4005851e00140038617001e0a3ca7f87db10ee097406a85c500ce199c03880e32de601a405e40e3800e003c14794ff0fa6440406a829722162d340264005800e21ec05a80d50b96001402684a900ae0cdc05d80e30d8200f4272807d2716112a071c50d000e035404c809115b601f426980ee81c3185c31740dd8092199c02d40db802a027206cc6270249035600a8089266a0272068d329001d033e0b88617051e18bc3c78bec819b58841b98492812b1c4438b809480ab015400f40cb883221ec12e971b24a6262c5de40c5892a0234a0288970c420312064c18d060101a638b862e80b301a417440518326341c182962b09aa2af4a39811d00a100f624a8d0880635434462400584ba4ea401e8030800312bc1528c7d051e0014000805881470b7c17283d701a900360d381dd23da0034051406f8bca01ba063c5c9029501a68ad8068818b13445144003800608ba03bc00300ed03060019098817b000c7f540bb80063bda05cc00318e102de0018c6e816b000c63040b380062f52057c0030cf902b600190528153000c84d40a780063d82052c0031d010276001907e8137000c844409580064232048c00320f502260019012810b000c741407f80063a1203ec0031cf101e6001908080eb000c7b140718006420a036c00318b501ae0018c5e80cf000c83e406380063d7a02ec00320a9016e0019050809b000c825404b80063112024c00320ad00ee0018d548057000c6f8401b803209745e287588033017caa0400f800641e2004c0031f61001e7ac8003800616fc01d400380120134004800700760054001807b0cee3f0a003c009000e021401d40098cca0514001807b0bfa000c03d804b000f00ec001800f000e002400a80b520c1003e01d801500121124004803b002a003c015970b214a00ac0248c0f0012128c01d80150ce612c42f690ba801f016c01d80150012000c015800f003e3cd2007c00300be002401d80150032006c01d8009002a003a00dd5411ed90066004803b002a3db401d80990c4e183c080801b0031016e01d8015001201e2024c009009900ae01d8049001303f4001802b0012045a015c2fb001300ec2df802b001244ca015c0990bf9006e001801f00be49ec08f8265000649ec01d825d008e189c30795412c6a55a4989801b005e00ac87f8401037a0b6c1c79122809b017401d4049802a012201dc05b009a199401d81050005016e01d95f3009b00ec7e0804d0d7a000a028c30512b6064c347404d80760024813403ba66a19c4004803b0006012c03d8f9880774cd4001803b00120134a12885c80774cd401d404d80122082025c0091bbd012600490288077001c0049004806f0ca419692db13e1006eb6994728013006c00a80250006006c01b8009002a20ba01bc003006e026c3388003006e006c01d942500d6002600d80150006002402494252be6006c01d8009028501260b780098ce20124001803b0012006a024c007094600ec5318fa68077000c5a6803a808b062cae9403b800e006c01d80ac807b017c231845901fe26342f0811b092a4e3c2e5952b025628a401594fc8077000c5a680368063017c231845901fe26342f0811b092a4e3c53d85cb2a5604ac0188a2922be0c6449486230ec6010c2bb853f0e1100de00380dc806710643ae859b1911008612e85c50092238c06282b1055a44dc0339692803b167400e401b803601fa00ec4952abe501439284cb2519006e099800280235554a6e4003800600743388011003603aa008c01b1ad2006c0088003003a380c2518b490fc21f549874011803600440328021126e000caf9801c8043000c00e801100360b14a26846126e5006e0088015000600742e2814e8023000c81380150006029400e4003802219c400140118022006c0a34011803600446b54003800e) (q (ReplayFast.packedGroup 6 0x1294003815f0291002e013804c800b003c00680010a0a21ec0159275245a008c00b819f051e001493880bd016a01f495181230191000600080ba800b05ac1b080050281000e007800d002221ec2a14001806a0034019800d003621ec03d8013004e000c02c800b003a000405c401d99ce0032000c003000200bc006807b0026009c24a804f003a003403d801300b2006c22080290b4a04a403b802114a1004e001801f00361d2405e8013005a02a404d871326b1004e006801b0afa004c06f402d8036169c00d801f017a0254574401f801a003c3fa800f004e00b401b801f006100de006801510f601ec0598b8d19ce0222018c00d004e003c00a807b003600c401b803f00fd00de00a803b022600dc45a93d70fb61f6405688771012033a018c00d00f600ec000952300b500b60068027001e005403d803b0002006c0168031006e00f4a9193d7007f199c052403d81ba02b201bc04927ae01fa018c075005f018c33380a6805b00340138001003601eca6d85a301be1fca013c00d29da003a010c5890121007e006807b00b200d2005c00d090201ec01d802127ae002a000c00d000221ec604800e8003003c006801b0566000403285db23b2585c89a864e8003003401e807b007600049b88007009a4f5c03e4001801a009c159801b007a14340148001003e59ac2d28b2900e1009e00682b3003600f428680290002007c3268623090a193c00a86b50c021d140c58da105b9007e1fa8547008100060068029058a21ec15985e5006200f431b850d0bde006c03d802f004e00b400f8485092a193492e808907ea17fc9b8804100de0d341a9803700ee1694526879b0001007e00682b3005e009c01680290bca00f400d8045137a27ec18c96832602010c00f80bc805f006c0384027801a00a415985e5007a006c43d803f008e225c31185e70c9e177401383d506de101c0174027801a0acc00d8029007e00f402388970c46179c32785dd0a1a21ec2f280310082070c920965b080e0d4405e85a5003f003400f93710a1a21ec03d921b011200dc03b846b004e2912023c03d092a00d2022c01b0b4900fe00d85a5007d0106ae2800c807f01cc415403d8052003c006803d0036037c2d1887b002a0acc2f28031010200fc327864d0bba12140208319080e0d243a480bd00862762020c00d003621ec920833307f60f54ae488b0807f007c00a801b07b60d042e2849a807b0034008887b001e0acc018922d038649ca016c00d00f60d64008887b006204ba000ca43149e291c52b83c507221e44057888b1122206c8c78001062200b200dc00d10f6003c15985e5246e0b82005c00b003500d601a8088806f00545c64035a66a00aa019c1af245a003a018c00d063a0ca40df8a82805f00349208a8280230034008835f118602da00dc01b0019004e0e280ab0566004a015c0db001d00a6006800f038a48b2010c0a516e6021200fc08b001900660068019001d00762e28ebc80334f3400c93f100c201940dd8733239e166c9ec401980e2036c3378008802754143b58a0a80233cec025400180020aa2007c00100210036000802a80172dcc02e40058ffe1ff43e187d9114250e2001c001002a0042000c00b000a000400e80888003000c00085bf0139000e0098619001a0b14413800300fa02d412e8019000e00045af809d017a16dc028800f018e49fc05d401380ce013402b80410e7e49f2006c00501fa0022005c03b000a00342e4808913760012001c01f011203440018007003e022445a87d322021f6c3e1801300f212bc5af82a50c3202f404f80a10016067c0d0828501760d74022401f800a0076000801c8007004c03c82a5000a000c006c0010139001600980788007005403c8003095e003401f92050fbe1f843ea883b2d7650c2001c005000600362e48088800b000c002809d01121714b714005813a001403c40038076007c010825d016a4cd404e887b095e10dc01f80c30b7e4f940388003093200a4234805f24f604341528031005e085c87f84010c320b6c1f19445017628fc13e800d098a02f404980908063017cb1a927b0932011c43d82252626171c2db808f0eae1d040c881628053011c43d8abb221e020c888925926260b6c3a08c6c8007011c007817d0006021c88880d68007003c21b80c30006011c2df80b501aa00fc04c8469087a4a2402f8091107e49ec01b87ed021a034c51f80bb011a028a010c43701aa01e200dc0c106be02b2008c02b00f200a42e4801b00f2008403d835f009a00c42df8007011211cc5c294e300225bfc03e4031800e02f414581750b92181c04440218042006c03c85bf00ce00c40c884750cb601c2018c5bf0b9202f4145849900f6022cac9847301760d840668aec804301e4010802996e60272010c021000e003c0bb85c9265a0222010c01b001e01ec01d80790052027499a8089006202f40198021009a400c2e28066804300c405e93350112013c147807b007600e443d936b22e6096c17f80bb044a08540104031851e01ec01d80390c32194c0bf80672a16195412f87db0fa601c43e18813083202ec1719173052e0134140952d06ba54140484029801e006c03d803b10f601e42df806700520a2c05e80330d8a00c4026403389fe140c0488ba5017500c6a58936a8053006c2df8067001e01ec03c8029017a) (ReplayFast.packedGroup 1 0x1e000400a802480030024000800300320242000c00d005601ec01d803900021414002800b0852)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36044 : (runProg 6 (evenMask 217) (s36044,get4 s36044 0) p36044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h56 h72 h82 h85 h86 h103 h104 h108 h114
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s36044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,Z7728,(R u1 Z3 1)⟩,⟨Z815,(R (R Z4836 u8 8) u72 72),Z815,Z815⟩,⟨Z1640,(R (R Z6505 u44 44) u108 108),Z1640,Z1640⟩,⟨Z2682,(R (R Z7154 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R Z189 u72 72),Z3763,(R (R (R Z7801 u44 44) u104 104) u108 108),(R Z189 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5105 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1890 101),(R (R Z6642 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2917 57),(R Z7269 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4054,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1345,(R Z5491 u86 86),Z1345,Z1345⟩,⟨(R u37 Z2281 37),Z6778,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3143 121),(R Z7375 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z698,Z4670,Z698,Z698⟩,⟨Z1505,(R (R Z6142 u44 44) u108 108),Z1505,Z1505⟩,⟨Z2438,Z6878,Z2438,Z2438⟩,⟨Z3271,Z7483,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3570,(R (R Z7748 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u114 (R u82 Z925 82) 114),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u114 (R u82 Z925 82) 114),(R u114 (R u82 Z925 82) 114)⟩,⟨Z1656,(R Z6540 u104 104),Z1656,Z1656⟩,⟨(R u101 Z2738 101),Z7178,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3862,(R (R Z7819 u44 44) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1162 21),(R Z5150 u36 36),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1961 37),Z6684,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2943 121),Z7287,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z602,Z4178,Z602,Z602⟩,⟨(R u91 Z1383 91),Z5735,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2336,Z6824,Z2336,Z2336⟩,⟨Z3184,Z7393,Z3184,Z3184⟩⟩,⟨⟨Z726,(R (R Z4754 u8 8) u72 72),Z726,Z726⟩,⟨Z1527,(R Z6202 u104 104),Z1527,Z1527⟩,⟨(R (R Z2483 u104 104) u108 108),Z7056,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3294,Z7649,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3641,Z7764,(R u6 (R u1 Z42 1) 6)⟩,⟨Z985,(R Z4969 u36 36),Z985,Z985⟩,⟨(R u114 Z1752 114),Z6568,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u56 Z2813 56),Z7200,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z455,(R (R Z3978 u8 8) u72 72),Z7835,Z455⟩,⟨Z1199,(R Z5215 u86 86),Z1199,Z1199⟩,⟨(R u121 Z2109 121),Z6738,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2979 121),(R Z7335 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4308,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1401 27),Z5850,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,Z6844,Z2368,Z2368⟩,⟨Z3204,Z7441,Z3204,Z3204⟩⟩,⟨⟨Z763,(R (R Z4775 u8 8) u72 72),Z763,Z763⟩,⟨Z1553,Z6270,Z1553,Z1553⟩,⟨(R u114 Z2581 114),Z7108,(R u114 Z2581 114),(R u114 Z2581 114)⟩,⟨Z3322,(R (R Z7670 u44 44) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R (R Z7780 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u82 Z1029 82),Z5076,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1847,(R (R (R Z6604 u44 44) u104 104) u108 108),Z1847,Z1847⟩,⟨(R u56 Z2867 56),(R Z7249 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z499,(R (R (R Z4010 u8 8) u36 36) u72 72),Z7852,Z499⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R Z5431 u86 86),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z2168,(R (R Z6757 u44 44) u108 108),Z2168,Z2168⟩,⟨(R Z3076 u44 44),Z7356,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z674,Z4504,Z674,Z674⟩,⟨(R u21 Z1455 21),Z6014,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2395,(R Z6862 u104 104),Z2395,Z2395⟩,⟨Z3247,(R Z7465 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z783,(R (R (R Z4799 u8 8) u72 72) u86 86),Z783,Z783⟩,⟨(R u91 Z1592 91),Z6337,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,Z7131,Z2632,Z2632⟩,⟨Z3384,Z7695,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3472,Z7736,(R u1 Z9 1)⟩,⟨(R Z824 u72 72),(R (R Z4842 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1644,Z6512,Z1644,Z1644⟩,⟨(R u114 Z2689 114),Z7159,(R u114 Z2689 114),(R u114 Z2689 114)⟩⟩,⟨⟨(R Z193 u72 72),Z3823,(R Z7805 u104 104),(R Z193 u72 72)⟩,⟨(R u21 Z1099 21),(R Z5117 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),(R (R Z6648 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4126,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1352,Z5587,Z1352,Z1352⟩,⟨(R u101 Z2307 101),(R Z6785 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3155,(R (R Z7379 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z704,Z4704,Z704,Z704⟩,⟨Z1509,Z6150,Z1509,Z1509⟩,⟨Z2445,Z6882,Z2445,Z2445⟩,⟨(R u56 Z3275 56),Z7487,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R (R Z7752 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u27 Z941 27),(R (R Z4869 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6544 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2755 56),Z7182,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3868,(R (R Z7823 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1173,Z5158,Z1173,Z1173⟩,⟨(R u37 Z1971 37),Z6692,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2947 57),Z7295,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4194 u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1388 91),Z5751,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,Z6829,Z2348,Z2348⟩,⟨Z3192,Z7425,Z3192,Z3192⟩⟩,⟨⟨Z744,(R (R (R Z4758 u8 8) u36 36) u72 72),Z744,Z744⟩,⟨Z1533,Z6221,Z1533,Z1533⟩,⟨(R u121 (R u114 Z2516 114) 121),Z7064,(R u121 (R u114 Z2516 114) 121),(R u121 (R u114 Z2516 114) 121)⟩,⟨Z3303,Z7654,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,Z7768,(R u65 Z65 65)⟩,⟨(R Z1011 u18 18),Z4988,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1786 u36 36),(R (R Z6576 u44 44) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7231 u44 44) u108 108),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z472,(R (R Z3986 u8 8) u72 72),Z7839,Z472⟩,⟨Z1203,Z5297,Z1203,Z1203⟩,⟨(R Z2141 u44 44),Z6743,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7339,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z648,(R Z4342 u86 86),Z648,Z648⟩,⟨(R u91 Z1421 91),Z5962,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2376,(R (R Z6849 u44 44) u108 108),Z2376,Z2376⟩,⟨Z3208,(R (R Z7446 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z768,(R (R Z4782 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1560 27),Z6278,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u114 (R u82 Z2586 82) 114),Z7114,(R u114 (R u82 Z2586 82) 114),(R u114 (R u82 Z2586 82) 114)⟩,⟨Z3341,Z7674,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,Z7785,(R u65 Z130 65)⟩,⟨Z1034,Z5085,Z1034,Z1034⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6616 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u56 Z2871 56),Z7253,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z507,(R (R Z4020 u8 8) u72 72),Z507,Z507⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5441 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2194 u44 44),Z6761,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3101 u108 108),Z7360,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z678,Z4527,Z678,Z678⟩,⟨Z1483,Z6024,Z1483,Z1483⟩,⟨Z2414,(R (R Z6866 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3258,(R (R Z7470 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z790,(R (R (R (R Z4803 u8 8) u36 36) u72 72) u86 86),Z790,Z790⟩,⟨Z1606,Z6456,Z1606,Z1606⟩,⟨Z2644,Z7135,Z2644,Z2644⟩,⟨Z3403,Z7701,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3514,Z7740,(R u1 Z16 1)⟩,⟨(R Z828 u72 72),(R (R Z4848 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1648,Z6520,Z1648,Z1648⟩,⟨(R u37 Z2703 37),Z7163,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3832,(R Z7810 u104 104),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u6 Z1109 6),Z5129,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1903 101),Z6658,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2934 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z570,Z4136,Z570,Z570⟩,⟨(R u27 Z1364 27),(R Z5608 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),Z6789,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3173,Z7383,Z3173,Z3173⟩⟩,⟨⟨Z713,Z4726,Z713,Z713⟩,⟨Z1513,Z6160,Z1513,Z1513⟩,⟨Z2455,Z7042,Z2455,Z2455⟩,⟨(R u56 Z3279 56),Z7638,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7756,(R u65 Z32 65)⟩,⟨(R u91 Z967 91),(R (R Z4886 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6552,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u114 Z2784 114),Z7191,(R u114 Z2784 114),(R u114 Z2784 114)⟩⟩,⟨⟨(R u1 Z411 1),Z3876,(R (R Z7827 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1183,Z5175,Z1183,Z1183⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6700,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2953 57),(R (R Z7300 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4226,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1392 91),(R Z5769 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),Z6835,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3196,Z7429,Z3196,Z3196⟩⟩,⟨⟨Z753,(R (R Z4765 u8 8) u72 72),Z753,Z753⟩,⟨Z1542,Z6252,Z1542,Z1542⟩,⟨(R u114 Z2568 114),Z7072,(R u114 Z2568 114),(R u114 Z2568 114)⟩,⟨(R Z3312 u120 120),(R (R (R Z7660 u44 44) u104 104) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3666,(R Z7772 u104 104),Z88⟩,⟨(R u82 Z1018 82),(R Z5014 u36 36),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1799,Z6586,Z1799,Z1799⟩,⟨(R Z2858 u103 103),Z7235,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z481,(R (R Z3994 u8 8) u72 72),Z7843,Z481⟩,⟨Z1212,(R Z5375 u36 36),Z1212,Z1212⟩,⟨Z2160,Z6747,Z2160,Z2160⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7346 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,Z4412,Z665,Z665⟩,⟨(R u91 Z1426 91),Z5992,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2380,Z6853,Z2380,Z2380⟩,⟨Z3219,Z7450,Z3219,Z3219⟩⟩,⟨⟨Z773,(R (R Z4787 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1571 27),Z6308,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2597,(R (R Z7121 u44 44) u108 108),Z2597,Z2597⟩,⟨Z3359,Z7680,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3750,Z7789,(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1044 21),(R Z5090 u86 86),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6628 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u56 Z2875 56),(R (R Z7258 u44 44) u108 108),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z511,(R (R Z4038 u8 8) u72 72),Z511,Z511⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5454 u36 36) u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2214,Z6770,Z2214,Z2214⟩,⟨(R u57 Z3106 57),Z7365,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u6 Z682 6),Z4546,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨Z1496,Z6126,Z1496,Z1496⟩,⟨Z2427,Z6870,Z2427,Z2427⟩,⟨Z3263,Z7474,Z3263,Z3263⟩⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4812 u8 8) u72 72) u86 86),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1628,Z6471,Z1628,Z1628⟩,⟨(R u56 Z2652 56),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3432,(R (R Z7714 u44 44) u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z7744 u104 104),(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z4857 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1652,Z6526,Z1652,Z1652⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7169,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z300,Z3858,(R Z7815 u104 104),Z300⟩,⟨(R u21 Z1151 21),(R Z5138 u36 36),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1939 101),Z6670,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2939 121),Z7281,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4152 u36 36),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1379 91),Z5636,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,Z6820,Z2325,Z2325⟩,⟨Z3179,Z7387,Z3179,Z3179⟩⟩,⟨⟨(R Z721 u70 70),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1517,Z6190,Z1517,Z1517⟩,⟨Z2465,Z7047,Z2465,Z2465⟩,⟨Z3283,(R (R Z7645 u44 44) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3632,Z7760,(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z977 91),(R (R Z4901 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u50 50),Z6562,(R (R (R Z1733 u36 36) u38 38) u50 50),(R (R (R Z1733 u36 36) u38 38) u50 50)⟩,⟨(R u56 Z2807 56),(R (R Z7195 u44 44) u108 108),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R (R Z7831 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R Z1195 u85 85),Z5190,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2096 121),Z6731,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2975 121),Z7304,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z628,(R Z4274 u36 36),Z628,Z628⟩,⟨(R u27 Z1397 27),(R Z5780 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2362,(R Z6840 u104 104),Z2362,Z2362⟩,⟨Z3200,(R (R Z7437 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z758,(R (R (R Z4769 u8 8) u72 72) u86 86),Z758,Z758⟩,⟨Z1549,Z6260,Z1549,Z1549⟩,⟨(R u114 (R u82 Z2577 82) 114),Z7078,(R u114 (R u82 Z2577 82) 114),(R u114 (R u82 Z2577 82) 114)⟩,⟨(R Z3316 u120 120),(R Z7665 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R (R Z7776 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1025,Z5065,Z1025,Z1025⟩,⟨(R Z1813 u103 103),Z6598,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2863 56),Z7242,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z488,(R (R Z4002 u8 8) u72 72),Z7848,Z488⟩,⟨Z1232,Z5401,Z1232,Z1232⟩,⟨(R Z2164 u108 108),Z6753,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z3052,Z7351,Z3052,Z3052⟩⟩,⟨⟨Z670,(R Z4474 u36 36),Z670,Z670⟩,⟨(R u91 Z1430 91),(R (R Z6004 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2386,(R Z6858 u104 104),Z2386,Z2386⟩,⟨Z3236,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3236,Z3236⟩⟩,⟨⟨Z777,(R (R Z4794 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1585 91),(R (R Z6324 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2623,Z7126,Z2623,Z2623⟩,⟨Z3376,(R (R Z7690 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z182,Z3757,(R (R (R Z7797 u44 44) u104 104) u108 108),Z182⟩,⟨(R u21 Z1053 21),(R Z5095 u86 86),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1882 37),(R (R Z6638 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 Z2879 56),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4046 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1329 u18 18),(R (R Z5466 u36 36) u86 86),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2221 u108 108),Z6774,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3136 121),(R Z7371 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z687,(R Z4578 u36 36),Z687,Z687⟩,⟨Z1501,Z6134,Z1501,Z1501⟩,⟨(R Z2433 u103 103),Z6874,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3267,Z7478,Z3267,Z3267⟩⟩,⟨⟨Z807,(R (R Z4826 u8 8) u72 72),Z807,Z807⟩,⟨Z1632,Z6493,Z1632,Z1632⟩,⟨(R u114 Z2675 114),(R Z7150 u104 104),(R u114 Z2675 114),(R u114 Z2675 114)⟩,⟨Z3441,Z7719,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R Z7733 u104 104),(R u1 Z5 1)⟩,⟨Z816,(R (R Z4838 u8 8) u72 72),Z816,Z816⟩,⟨Z1641,(R (R Z6506 u44 44) u108 108),Z1641,Z1641⟩,⟨Z2683,(R (R Z7155 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R Z190 u72 72),Z3784,(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z190 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5113,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1891 101),(R (R Z6643 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2923 57),(R Z7270 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4078,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u82 Z1347 82),(R Z5492 u86 86),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u37 Z2285 37),Z6782,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3144 121),(R Z7376 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z700,Z4671,Z700,Z700⟩,⟨Z1506,(R (R Z6144 u44 44) u108 108),Z1506,Z1506⟩,⟨Z2439,Z6879,Z2439,Z2439⟩,⟨(R u56 Z3272 56),Z7484,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,(R (R Z7749 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u114 (R u82 Z929 82) 114),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u114 (R u82 Z929 82) 114),(R u114 (R u82 Z929 82) 114)⟩,⟨Z1657,(R (R Z6541 u44 44) u108 108),Z1657,Z1657⟩,⟨(R u101 Z2740 101),Z7179,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3863,(R (R Z7820 u44 44) u108 108),(R Z326 u5 5)⟩,⟨(R u21 Z1163 21),(R Z5152 u36 36),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1962 37),Z6688,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2944 121),Z7289,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z603,Z4180,Z603,Z603⟩,⟨(R u91 Z1384 91),Z5736,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2341,Z6825,Z2341,Z2341⟩,⟨Z3186,Z7394,Z3186,Z3186⟩⟩,⟨⟨Z728,(R (R Z4755 u8 8) u72 72),Z728,Z728⟩,⟨Z1529,(R Z6204 u104 104),Z1529,Z1529⟩,⟨(R Z2485 u104 104),Z7058,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3296,Z7650,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7765,(R u1 Z44 1)⟩,⟨Z989,Z4972,Z989,Z989⟩,⟨(R u114 Z1755 114),(R Z6570 u104 104),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u56 Z2815 56),Z7227,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z459,(R (R Z3980 u8 8) u72 72),Z7836,Z459⟩,⟨(R Z1200 u85 85),(R Z5237 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2112,(R Z6740 u104 104),Z2112,Z2112⟩,⟨(R u121 (R u114 Z2980 114) 121),(R (R Z7336 u44 44) u108 108),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4312,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1402 27),Z5851,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2369,Z6845,Z2369,Z2369⟩,⟨Z3205,Z7442,Z3205,Z3205⟩⟩,⟨⟨Z764,(R (R Z4776 u8 8) u72 72),Z764,Z764⟩,⟨(R u27 Z1554 27),Z6272,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u114 (R u82 Z2582 82) 114),(R (R Z7111 u44 44) u108 108),(R u114 (R u82 Z2582 82) 114),(R u114 (R u82 Z2582 82) 114)⟩,⟨Z3326,(R (R Z7671 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R (R Z7781 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u82 Z1031 82),(R Z5078 u36 36),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1848,(R Z6606 u104 104),Z1848,Z1848⟩,⟨(R u56 Z2868 56),(R (R Z7250 u44 44) u108 108),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z501,(R (R (R Z4012 u8 8) u36 36) u72 72),Z501,Z501⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5432 u86 86),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2169 u108 108),Z6758,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z3096,Z7357,Z3096,Z3096⟩⟩,⟨⟨Z675,Z4506,Z675,Z675⟩,⟨Z1470,Z6016,Z1470,Z1470⟩,⟨Z2401,(R (R Z6863 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3251,(R Z7467 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z784,(R (R (R Z4800 u8 8) u72 72) u86 86),Z784,Z784⟩,⟨(R u91 Z1596 91),Z6339,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2639,Z7132,Z2639,Z2639⟩,⟨Z3385,Z7696,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3475,Z7737,(R u1 Z10 1)⟩,⟨(R Z825 u72 72),(R (R Z4844 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1645,Z6517,Z1645,Z1645⟩,⟨Z2693,Z7160,Z2693,Z2693⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3826,(R Z7806 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z5125,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u101 Z1899 101),(R (R Z6650 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z560,Z4128,Z560,Z560⟩,⟨(R u82 Z1353 82),Z5596,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u101 Z2310 101),(R (R Z6786 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,(R (R Z7380 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z707,Z4708,Z707,Z707⟩,⟨Z1510,Z6154,Z1510,Z1510⟩,⟨Z2449,Z6883,Z2449,Z2449⟩,⟨Z3276,Z7488,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R (R Z7753 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u27 Z945 27),(R (R Z4874 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6546,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u56 Z2757 56),Z7184,(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3873,(R (R Z7824 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1180,Z5163,Z1180,Z1180⟩,⟨(R u37 Z1972 37),Z6694,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2949 57),Z7296,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4198,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1389 91),(R Z5754 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),Z6830,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,(R Z7426 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z747,(R (R Z4759 u8 8) u72 72),Z747,Z747⟩,⟨Z1536,Z6223,Z1536,Z1536⟩,⟨(R u121 Z2525 121),Z7065,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3306,Z7655,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3661,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1014,(R Z4992 u36 36),Z1014,Z1014⟩,⟨(R Z1787 u36 36),Z6580,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7232,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z475,(R (R Z3988 u8 8) u72 72),Z7840,Z475⟩,⟨(R u56 Z1205 56),(R (R Z5317 u36 36) u86 86),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2148,Z6744,Z2148,Z2148⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7340,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z650,(R Z4358 u86 86),Z650,Z650⟩,⟨(R u91 Z1423 91),Z5964,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2377,Z6850,Z2377,Z2377⟩,⟨Z3209,Z7447,Z3209,Z3209⟩⟩,⟨⟨Z770,(R (R Z4783 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1565 27),Z6280,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u114 (R u82 Z2587 82) 114),Z7115,(R u114 (R u82 Z2587 82) 114),(R u114 (R u82 Z2587 82) 114)⟩,⟨Z3351,Z7675,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3743,Z7786,Z141⟩,⟨Z1035,Z5086,Z1035,Z1035⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6618 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u56 Z2872 56),Z7254,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z508,(R (R Z4022 u8 8) u72 72),Z508,Z508⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5443 u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2207,Z6762,Z2207,Z2207⟩,⟨(R Z3102 u108 108),Z7361,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u6 Z679 6),Z4536,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1489,Z6026,Z1489,Z1489⟩,⟨Z2415,(R (R Z6867 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3259,(R (R Z7471 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z793,(R (R (R Z4806 u8 8) u72 72) u86 86),Z793,Z793⟩,⟨Z1620,(R Z6464 u104 104),Z1620,Z1620⟩,⟨Z2645,Z7136,Z2645,Z2645⟩,⟨Z3415,(R (R (R Z7705 u44 44) u104 104) u108 108),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u1 Z17 1)⟩,⟨(R Z829 u72 72),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1649,Z6521,Z1649,Z1649⟩,⟨(R u37 Z2706 37),Z7165,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3833,(R Z7811 u104 104),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u6 Z1111 6),Z5131,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R (R u101 Z1904 101) u103 103),Z6660,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u121 Z2935 121),Z7278,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z576,Z4142,Z576,Z576⟩,⟨(R u27 Z1371 27),(R Z5610 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2317 101),Z6790,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3174,Z7384,Z3174,Z3174⟩⟩,⟨⟨Z716,Z4728,Z716,Z716⟩,⟨Z1514,Z6162,Z1514,Z1514⟩,⟨(R Z2458 u44 44),Z7043,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3280,Z7640,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,Z7757,(R u65 Z33 65)⟩,⟨(R u91 Z970 91),(R (R Z4887 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6554,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u114 Z2796 114),Z7192,(R u114 Z2796 114),(R u114 Z2796 114)⟩⟩,⟨⟨Z429,Z3879,(R (R Z7828 u44 44) u108 108),Z429⟩,⟨Z1184,Z5176,Z1184,Z1184⟩,⟨(R u57 Z2067 57),Z6708,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2956 57),Z7301,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z618,Z4242,Z618,Z618⟩,⟨(R u91 Z1393 91),(R Z5771 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),Z6836,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3197,Z7430,Z3197,Z3197⟩⟩,⟨⟨Z754,(R (R Z4766 u8 8) u72 72),Z754,Z754⟩,⟨Z1545,Z6254,Z1545,Z1545⟩,⟨(R u114 Z2570 114),(R Z7074 u104 104),(R u114 Z2570 114),(R u114 Z2570 114)⟩,⟨Z3313,(R Z7661 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R Z7773 u104 104),(R u1 Z89 1)⟩,⟨(R u82 Z1019 82),(R Z5019 u36 36),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1801,Z6588,Z1801,Z1801⟩,⟨(R u56 Z2860 56),Z7236,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z483,(R (R Z3996 u8 8) u72 72),Z7844,Z483⟩,⟨(R u56 Z1214 56),(R Z5377 u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2161,Z6748,Z2161,Z2161⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7347,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,Z4420,Z666,Z666⟩,⟨(R u91 Z1427 91),Z5994,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2381,Z6854,Z2381,Z2381⟩,⟨Z3232,Z7451,Z3232,Z3232⟩⟩,⟨⟨Z774,(R (R Z4788 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1572 27),(R Z6318 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,Z7122,Z2600,Z2600⟩,⟨Z3372,Z7682,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z175,Z3752,Z7790,Z175⟩,⟨(R u21 Z1046 21),(R Z5091 u86 86),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6630 u44 44) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u56 Z2876 56),Z7259,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4040 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5457 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2217 u108 108),(R Z6771 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z3112 57),Z7366,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z684,Z4550,Z684,Z684⟩,⟨(R Z1498 u85 85),Z6128,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2429 u103 103),Z6871,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3264,Z7475,Z3264,Z3264⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4814 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1629,Z6480,Z1629,Z1629⟩,⟨(R u56 Z2654 56),(R Z7146 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3433,(R (R Z7715 u44 44) u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R Z7745 u104 104),(R u65 Z21 65)⟩,⟨(R u114 (R u82 Z913 82) 114),(R (R Z4858 u8 8) u72 72),(R u114 (R u82 Z913 82) 114),(R u114 (R u82 Z913 82) 114)⟩,⟨Z1653,Z6534,Z1653,Z1653⟩,⟨(R u101 Z2729 101),Z7172,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3859,(R Z7816 u104 104),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1152 21),Z5141,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z1957 u70 70) u104 104),Z6674,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R u121 Z2940 121),Z7282,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z592,Z4154,Z592,Z592⟩,⟨(R u91 Z1380 91),Z5675,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,(R Z6821 u104 104),Z2329,Z2329⟩,⟨Z3180,Z7389,Z3180,Z3180⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4751 u8 8) u72 72),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1518,Z6193,Z1518,Z1518⟩,⟨Z2471,Z7049,Z2471,Z2471⟩,⟨(R u56 Z3284 56),Z7646,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7761,(R u1 Z37 1)⟩,⟨(R u91 Z979 91),(R (R Z4902 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6563,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2808 56),Z7196,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3885,(R (R Z7832 u44 44) u108 108),(R u65 Z443 65)⟩,⟨(R Z1196 u85 85),Z5191,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2100 121),Z6732,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2976 121),Z7305,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z631,Z4280,Z631,Z631⟩,⟨(R u27 Z1398 27),(R Z5786 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2365,(R (R Z6841 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3201,Z7438,Z3201,Z3201⟩⟩,⟨⟨Z759,(R (R Z4770 u8 8) u72 72),Z759,Z759⟩,⟨(R Z1550 u86 86),(R Z6262 u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u114 Z2578 114),Z7079,(R u114 Z2578 114),(R u114 Z2578 114)⟩,⟨Z3317,(R (R Z7667 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R (R Z7777 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u82 Z1026 82),Z5066,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1814 u103 103),(R (R (R Z6601 u44 44) u104 104) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2864 56),Z7244,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z491,(R (R Z4004 u8 8) u72 72),Z7849,Z491⟩,⟨(R (R Z1248 u72 72) u86 86),Z5402,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2165 u108 108),Z6754,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R Z3073 u44 44),Z7353,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z671,Z4478,Z671,Z671⟩,⟨Z1446,Z6006,Z1446,Z1446⟩,⟨Z2388,(R Z6859 u104 104),Z2388,Z2388⟩,⟨Z3239,(R Z7462 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z778,(R (R Z4796 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1586 91),Z6328,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2626,Z7128,Z2626,Z2626⟩,⟨Z3378,Z7691,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z183,Z3758,(R (R (R Z7798 u44 44) u104 104) u108 108),Z183⟩,⟨(R u21 Z1055 21),(R Z5099 u86 86),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1883 37),(R (R Z6639 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2881 56),(R Z7266 u104 104),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4048 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1330,(R (R Z5468 u36 36) u86 86),Z1330,Z1330⟩,⟨Z2222,Z6775,Z2222,Z2222⟩,⟨(R u121 Z3137 121),(R Z7372 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u6 Z688 6),Z4612,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1502,Z6136,Z1502,Z1502⟩,⟨(R Z2434 u103 103),Z6875,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3268,Z7479,Z3268,Z3268⟩⟩,⟨⟨Z809,(R (R Z4827 u8 8) u72 72),Z809,Z809⟩,⟨Z1634,Z6494,Z1634,Z1634⟩,⟨(R u114 Z2676 114),(R Z7151 u104 104),(R u114 Z2676 114),(R u114 Z2676 114)⟩,⟨Z3443,Z7720,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R (R Z7734 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z819,(R (R (R Z4839 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨Z1642,(R (R Z6507 u44 44) u108 108),Z1642,Z1642⟩,⟨(R u114 Z2687 114),(R (R Z7156 u44 44) u108 108),(R u114 Z2687 114),(R u114 Z2687 114)⟩⟩,⟨⟨Z191,Z3787,(R Z7803 u104 104),Z191⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5115,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1892 101),(R (R Z6644 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2926 57),(R Z7271 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4094,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u82 Z1350 82),(R Z5493 u86 86),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u37 Z2291 37),Z6783,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3149 121),(R (R Z7377 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z701,Z4672,Z701,Z701⟩,⟨Z1507,Z6146,Z1507,Z1507⟩,⟨Z2443,Z6880,Z2443,Z2443⟩,⟨(R u56 Z3273 56),Z7485,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,(R (R Z7750 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R (R u82 Z930 82) u86 86),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,⟨Z1658,(R (R Z6542 u44 44) u108 108),Z1658,Z1658⟩,⟨(R Z2748 u85 85),(R Z7180 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z347 u72 72),Z3864,(R (R Z7821 u44 44) u108 108),(R Z347 u72 72)⟩,⟨(R u21 Z1164 21),(R Z5154 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1969 37),Z6689,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2945 121),Z7290,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z605,Z4184,Z605,Z605⟩,⟨(R u91 Z1385 91),Z5737,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2342,Z6826,Z2342,Z2342⟩,⟨Z3187,Z7395,Z3187,Z3187⟩⟩,⟨⟨Z733,(R (R Z4756 u8 8) u72 72),Z733,Z733⟩,⟨Z1530,(R (R Z6206 u44 44) u108 108),Z1530,Z1530⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7060 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3297,(R Z7652 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z7766,(R u65 Z63 65)⟩,⟨Z1006,(R Z4981 u36 36),Z1006,Z1006⟩,⟨Z1760,(R Z6572 u104 104),Z1760,Z1760⟩,⟨Z2845,Z7228,Z2845,Z2845⟩⟩,⟨⟨Z460,(R (R Z3982 u8 8) u72 72),Z7837,Z460⟩,⟨Z1201,Z5261,Z1201,Z1201⟩,⟨Z2117,(R (R Z6741 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7337,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z645,(R Z4326 u86 86),Z645,Z645⟩,⟨(R u27 Z1403 27),Z5852,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,Z6846,Z2371,Z2371⟩,⟨Z3206,Z7444,Z3206,Z3206⟩⟩,⟨⟨Z765,(R (R Z4777 u8 8) u72 72),Z765,Z765⟩,⟨(R u27 Z1558 27),Z6274,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u114 (R u82 Z2583 82) 114),Z7112,(R u114 (R u82 Z2583 82) 114),(R u114 (R u82 Z2583 82) 114)⟩,⟨Z3337,(R (R Z7672 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7783,(R u65 Z127 65)⟩,⟨Z1032,Z5081,Z1032,Z1032⟩,⟨Z1854,(R Z6610 u104 104),Z1854,Z1854⟩,⟨(R u56 Z2869 56),Z7251,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z504,(R (R Z4014 u8 8) u72 72),Z504,Z504⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z5433 u36 36) u86 86),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2170,Z6759,Z2170,Z2170⟩,⟨(R Z3099 u108 108),Z7358,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u6 Z676 6),Z4512,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1476,Z6018,Z1476,Z1476⟩,⟨Z2403,(R (R Z6864 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3252,(R (R Z7468 u44 44) u108 108),Z3252,Z3252⟩⟩,⟨⟨Z787,(R (R (R Z4801 u8 8) u72 72) u86 86),Z787,Z787⟩,⟨(R u91 Z1597 91),Z6452,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2641,Z7133,Z2641,Z2641⟩,⟨Z3386,(R (R Z7698 u44 44) u108 108),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3508,Z7738,(R u1 Z11 1)⟩,⟨Z826,(R (R Z4846 u8 8) u72 72),Z826,Z826⟩,⟨Z1646,Z6518,Z1646,Z1646⟩,⟨(R Z2698 u120 120),Z7161,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3828,(R Z7807 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1104 21),Z5127,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1901 101),(R (R Z6652 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z565,(R Z4130 u86 86),Z565,Z565⟩,⟨Z1356,Z5601,Z1356,Z1356⟩,⟨(R u101 Z2311 101),Z6787,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3166,(R (R Z7381 u44 44) u108 108),Z3166,Z3166⟩⟩,⟨⟨Z709,Z4722,Z709,Z709⟩,⟨Z1511,Z6156,Z1511,Z1511⟩,⟨Z2450,Z7038,Z2450,Z2450⟩,⟨Z3277,(R (R Z7636 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7754,(R u65 Z30 65)⟩,⟨(R u27 Z954 27),(R (R Z4876 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6548,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u56 Z2768 56),Z7185,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z352 u103 103),Z3874,(R (R Z7825 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1181,Z5165,Z1181,Z1181⟩,⟨(R u37 Z1973 37),Z6696,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2950 57),Z7298,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4206,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1390 91),(R Z5758 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),(R (R Z6832 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,(R (R Z7427 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z751,(R (R Z4760 u8 8) u72 72),Z751,Z751⟩,⟨Z1538,Z6224,Z1538,Z1538⟩,⟨(R u121 Z2529 121),Z7070,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3309,Z7656,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R Z7770 u104 104),(R u65 Z70 65)⟩,⟨(R Z1015 u18 18),(R Z5002 u36 36),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R Z1788 u36 36),Z6582,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7233,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z478,(R (R (R Z3990 u8 8) u72 72) u86 86),Z7841,Z478⟩,⟨(R u56 Z1208 56),Z5354,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2150,Z6745,Z2150,Z2150⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7341,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z656,(R Z4360 u86 86),Z656,Z656⟩,⟨(R u91 Z1424 91),Z5986,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2378,Z6851,Z2378,Z2378⟩,⟨Z3210,Z7448,Z3210,Z3210⟩⟩,⟨⟨Z771,(R (R (R Z4784 u8 8) u72 72) u86 86),Z771,Z771⟩,⟨(R u27 Z1566 27),Z6282,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u114 Z2588 114),Z7116,(R u114 Z2588 114),(R u114 Z2588 114)⟩,⟨Z3352,Z7676,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3746,Z7787,(R Z162 u8 8)⟩,⟨Z1040,(R Z5088 u86 86),Z1040,Z1040⟩,⟨(R Z1867 u104 104),(R Z6620 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 Z2873 56),Z7255,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z509,(R (R Z4024 u8 8) u72 72),Z509,Z509⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5444 u36 36) u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2209,Z6768,Z2209,Z2209⟩,⟨(R Z3103 u108 108),(R Z7362 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u6 Z680 6),Z4542,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R Z1494 u85 85),Z6102,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2418,(R (R Z6868 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3260,(R (R Z7472 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z796,(R (R (R Z4810 u8 8) u72 72) u86 86),Z796,Z796⟩,⟨Z1622,(R (R Z6466 u44 44) u108 108),Z1622,Z1622⟩,⟨Z2646,(R (R Z7138 u44 44) u108 108),Z2646,Z2646⟩,⟨Z3417,(R (R Z7712 u44 44) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R Z7742 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨Z830,(R (R Z4852 u8 8) u72 72),Z830,Z830⟩,⟨Z1650,Z6523,Z1650,Z1650⟩,⟨(R u37 Z2708 37),Z7167,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3841,(R Z7812 u104 104),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u6 Z1115 6),Z5135,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1936 101),Z6664,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2937 121),Z7279,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z579,Z4146,Z579,Z579⟩,⟨(R u27 Z1377 27),(R Z5615 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),Z6791,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3175,Z7385,Z3175,Z3175⟩⟩,⟨⟨(R Z718 u70 70),Z4730,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1515,Z6166,Z1515,Z1515⟩,⟨(R Z2461 u44 44),(R Z7045 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R u56 Z3281 56),Z7643,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7758,(R u65 Z34 65)⟩,⟨(R u91 Z971 91),(R (R Z4888 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6556,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2803 u86 86) u120 120),Z7193,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R (R Z7829 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1193,Z5177,Z1193,Z1193⟩,⟨(R u57 Z2076 57),Z6710,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2973 121),Z7302,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z621,Z4246,Z621,Z621⟩,⟨Z1394,(R Z5772 u36 36),Z1394,Z1394⟩,⟨Z2356,Z6837,Z2356,Z2356⟩,⟨Z3198,Z7432,Z3198,Z3198⟩⟩,⟨⟨Z755,(R (R Z4767 u8 8) u72 72),Z755,Z755⟩,⟨(R Z1547 u86 86),Z6256,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u114 (R u82 Z2571 82) 114),(R (R Z7075 u44 44) u108 108),(R u114 (R u82 Z2571 82) 114),(R u114 (R u82 Z2571 82) 114)⟩,⟨(R Z3314 u120 120),(R Z7662 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R Z7774 u104 104),(R u1 Z92 1)⟩,⟨Z1021,(R Z5020 u36 36),Z1021,Z1021⟩,⟨Z1811,Z6590,Z1811,Z1811⟩,⟨(R u56 Z2861 56),Z7238,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z484,(R (R Z3998 u8 8) u72 72),Z7845,Z484⟩,⟨(R u56 Z1216 56),(R Z5379 u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2162,Z6749,Z2162,Z2162⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7349,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,Z4468,Z668,Z668⟩,⟨(R u91 Z1428 91),Z5996,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2382,Z2382⟩,⟨Z3233,Z7452,Z3233,Z3233⟩⟩,⟨⟨Z775,(R (R (R Z4789 u8 8) u36 36) u72 72),Z775,Z775⟩,⟨(R u91 Z1580 91),(R Z6320 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2613,Z7124,Z2613,Z2613⟩,⟨Z3373,Z7683,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z176,Z3754,Z7791,Z176⟩,⟨(R u21 Z1049 21),(R (R Z5092 u36 36) u86 86),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u37 Z1879 37),(R (R Z6636 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2877 56),Z7261,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4042 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5462 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2219 u108 108),(R (R Z6772 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3118 57),Z7367,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u6 Z685 6),Z4552,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R Z1499 u85 85),Z6130,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2430 u103 103),Z6872,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3265,Z7476,Z3265,Z3265⟩⟩,⟨⟨Z804,(R (R Z4819 u8 8) u72 72),Z804,Z804⟩,⟨Z1630,Z6484,Z1630,Z1630⟩,⟨Z2656,(R Z7148 u104 104),Z2656,Z2656⟩,⟨Z3437,(R (R Z7716 u44 44) u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R Z7746 u104 104),(R u65 Z22 65)⟩,⟨(R u114 (R u82 Z918 82) 114),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u114 (R u82 Z918 82) 114),(R u114 (R u82 Z918 82) 114)⟩,⟨Z1654,Z6536,Z1654,Z1654⟩,⟨(R u101 Z2732 101),Z7173,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3860,(R Z7817 u104 104),(R (R Z322 u5 5) u8 8)⟩,⟨Z1158,Z5146,Z1158,Z1158⟩,⟨(R u37 Z1959 37),Z6678,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2941 121),Z7283,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z593,Z4156,Z593,Z593⟩,⟨(R u91 Z1381 91),Z5677,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2330,(R (R Z6822 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3181,Z7391,Z3181,Z3181⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4752 u8 8) u72 72),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1519,Z6195,Z1519,Z1519⟩,⟨Z2477,Z7050,Z2477,Z2477⟩,⟨Z3291,Z7647,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7762,(R u1 Z39 1)⟩,⟨(R u91 Z980 91),(R (R Z4903 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z6564,(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨(R u56 Z2810 56),Z7198,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3974 u8 8) u72 72),Z7833,(R u65 Z447 65)⟩,⟨(R Z1197 u85 85),Z5192,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2102 121),Z6733,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7332,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4296,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1399 27),Z5799,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2366,Z6842,Z2366,Z2366⟩,⟨Z3202,Z7439,Z3202,Z3202⟩⟩,⟨⟨Z760,(R (R Z4772 u8 8) u72 72),Z760,Z760⟩,⟨(R Z1551 u86 86),(R (R Z6266 u44 44) u108 108),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u114 Z2579 114),Z7080,(R u114 Z2579 114),(R u114 Z2579 114)⟩,⟨Z3319,(R (R Z7668 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3692,(R (R Z7778 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u82 Z1027 82),Z5072,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1815,(R (R (R Z6602 u44 44) u104 104) u108 108),Z1815,Z1815⟩,⟨(R u56 Z2865 56),Z7245,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z497,(R (R Z4006 u8 8) u72 72),Z7850,Z497⟩,⟨(R (R Z1249 u86 86) u120 120),Z5415,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R Z2166 u108 108),Z6755,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3074,(R Z7354 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z672,Z4480,Z672,Z672⟩,⟨Z1447,Z6008,Z1447,Z1447⟩,⟨Z2389,(R Z6860 u104 104),Z2389,Z2389⟩,⟨Z3245,(R Z7463 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z780,(R (R Z4797 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1590 91),Z6333,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2627,(R Z7129 u104 104),Z2627,Z2627⟩,⟨Z3380,Z7693,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z187,Z3760,(R (R (R Z7799 u44 44) u104 104) u108 108),Z187⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5100 u86 86),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1885 37),(R (R Z6640 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2884 56),(R Z7267 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4050,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1331 u18 18),(R (R Z5470 u36 36) u86 86),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2276,Z6776,Z2276,Z2276⟩,⟨(R u121 Z3138 121),(R Z7373 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u6 Z689 6),Z4616,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1503,(R Z6138 u104 104),Z1503,Z1503⟩,⟨Z2435,Z6876,Z2435,Z2435⟩,⟨(R u56 Z3269 56),Z7481,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z810,(R (R (R Z4828 u8 8) u36 36) u72 72),Z810,Z810⟩,⟨Z1635,Z6495,Z1635,Z1635⟩,⟨(R u114 Z2677 114),(R (R Z7152 u44 44) u108 108),(R u114 Z2677 114),(R u114 Z2677 114)⟩,⟨Z3446,Z7721,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3470,Z7735,(R u1 Z7 1)⟩,⟨Z822,(R (R Z4840 u8 8) u72 72),Z822,Z822⟩,⟨Z1643,(R (R Z6508 u44 44) u108 108),Z1643,Z1643⟩,⟨(R u114 Z2688 114),(R (R Z7157 u44 44) u108 108),(R u114 Z2688 114),(R u114 Z2688 114)⟩⟩,⟨⟨(R Z192 u72 72),Z3816,(R Z7804 u104 104),(R Z192 u72 72)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z5116,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u101 Z1893 101),(R (R Z6646 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2929 57),(R (R Z7272 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4122,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u82 Z1351 82),(R Z5507 u86 86),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u101 Z2304 101),Z6784,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3150 121),(R (R Z7378 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z703,Z4700,Z703,Z703⟩,⟨Z1508,Z6148,Z1508,Z1508⟩,⟨Z2444,Z6881,Z2444,Z2444⟩,⟨Z3274,Z7486,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R (R Z7751 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z936,(R (R (R Z4867 u8 8) u36 36) u72 72),Z936,Z936⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6543 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2753,(R (R Z7181 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3866,(R (R Z7822 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1167,(R Z5155 u36 36),Z1167,Z1167⟩,⟨(R u37 Z1970 37),Z6691,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2946,Z7291,Z2946,Z2946⟩⟩,⟨⟨Z608,Z4188,Z608,Z608⟩,⟨(R u91 Z1387 91),Z5750,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,Z6827,Z2345,Z2345⟩,⟨Z3188,Z7423,Z3188,Z3188⟩⟩,⟨⟨Z739,(R (R Z4757 u8 8) u72 72),Z739,Z739⟩,⟨Z1532,Z6218,Z1532,Z1532⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7061 u44 44) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3302,(R (R Z7653 u44 44) u108 108),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3645,Z7767,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1008,Z4984,Z1008,Z1008⟩,⟨Z1765,(R (R Z6574 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2850,(R Z7230 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z466,(R (R Z3984 u8 8) u72 72),Z7838,Z466⟩,⟨Z1202,Z5282,Z1202,Z1202⟩,⟨Z2135,Z6742,Z2135,Z2135⟩,⟨(R u121 Z2982 121),Z7338,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z647,(R (R Z4330 u36 36) u86 86),Z647,Z647⟩,⟨(R u27 Z1404 27),Z5958,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,Z6847,Z2374,Z2374⟩,⟨Z3207,(R Z7445 u104 104),Z3207,Z3207⟩⟩,⟨⟨Z766,(R (R Z4781 u8 8) u72 72),Z766,Z766⟩,⟨(R u27 Z1559 27),Z6276,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u114 (R u82 Z2585 82) 114),Z7113,(R u114 (R u82 Z2585 82) 114),(R u114 (R u82 Z2585 82) 114)⟩,⟨Z3339,Z7673,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7784,(R u65 Z129 65)⟩,⟨Z1033,Z5083,Z1033,Z1033⟩,⟨Z1860,(R Z6614 u104 104),Z1860,Z1860⟩,⟨(R u56 Z2870 56),Z7252,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z506,(R (R Z4016 u8 8) u72 72),Z506,Z506⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5436 u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2193 u44 44),Z6760,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3100,Z7359,Z3100,Z3100⟩⟩,⟨⟨Z677,Z4526,Z677,Z677⟩,⟨Z1477,Z6022,Z1477,Z1477⟩,⟨Z2406,(R (R Z6865 u44 44) u108 108),Z2406,Z2406⟩,⟨Z3257,(R (R Z7469 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z789,(R (R (R Z4802 u8 8) u72 72) u86 86),Z789,Z789⟩,⟨(R u91 Z1598 91),Z6454,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2642,Z7134,Z2642,Z2642⟩,⟨Z3390,Z7699,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,Z7739,(R u1 Z15 1)⟩,⟨(R Z827 u72 72),(R (R Z4847 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1647,Z6519,Z1647,Z1647⟩,⟨Z2700,Z7162,Z2700,Z2700⟩⟩,⟨⟨(R u6 Z264 6),Z3830,(R Z7808 u104 104),(R u6 Z264 6)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R Z5128 u36 36),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1902 101),Z6654,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2933 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z567,(R Z4131 u86 86),Z567,Z567⟩,⟨(R u27 Z1363 27),Z5606,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2313 101),Z6788,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3172,(R (R Z7382 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z710,Z4724,Z710,Z710⟩,⟨Z1512,Z6158,Z1512,Z1512⟩,⟨Z2451,Z7041,Z2451,Z2451⟩,⟨(R u56 Z3278 56),Z7637,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7755,(R u65 Z31 65)⟩,⟨(R u91 Z964 91),(R (R Z4882 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6550,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2778 u38 38) u50 50),Z7187,(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩⟩,⟨⟨Z406,Z3875,(R (R Z7826 u44 44) u108 108),Z406⟩,⟨Z1182,Z5171,Z1182,Z1182⟩,⟨(R u37 Z1974 37),Z6698,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2952 57),(R Z7299 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4210,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1391 91),(R Z5760 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),Z6833,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3195,Z7428,Z3195,Z3195⟩⟩,⟨⟨Z752,(R (R Z4761 u8 8) u72 72),Z752,Z752⟩,⟨Z1539,Z6226,Z1539,Z1539⟩,⟨(R u121 Z2532 121),Z7071,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R Z3311 u120 120),Z7658,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3665,(R Z7771 u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1016 82),Z5005,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1791,Z6584,Z1791,Z1791⟩,⟨(R (R Z2857 u103 103) u120 120),Z7234,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z480,(R (R (R Z3992 u8 8) u72 72) u86 86),Z7842,Z480⟩,⟨(R u56 Z1210 56),(R Z5373 u36 36),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2152,Z6746,Z2152,Z2152⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7343,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z660,(R Z4368 u86 86),Z660,Z660⟩,⟨(R u91 Z1425 91),Z5990,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2379,Z6852,Z2379,Z2379⟩,⟨Z3211,Z7449,Z3211,Z3211⟩⟩,⟨⟨Z772,(R (R Z4785 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1570 27),Z6304,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,Z7118,Z2594,Z2594⟩,⟨Z3353,Z7678,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3749,Z7788,(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1043 21),(R Z5089 u86 86),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z1868 u108 108),(R Z6624 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2874 56),Z7256,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z510,(R (R Z4032 u8 8) u72 72),Z510,Z510⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5452 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2211,Z6769,Z2211,Z2211⟩,⟨Z3105,(R (R Z7363 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z681,Z4544,Z681,Z681⟩,⟨(R Z1495 u85 85),Z6106,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2421,Z6869,Z2421,Z2421⟩,⟨Z3262,(R (R Z7473 u44 44) u108 108),Z3262,Z3262⟩⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4811 u8 8) u72 72) u86 86),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1626,Z6469,Z1626,Z1626⟩,⟨Z2647,Z7140,Z2647,Z2647⟩,⟨Z3420,(R (R Z7713 u44 44) u108 108),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R Z7743 u104 104),(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z4856 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1651,Z6524,Z1651,Z1651⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7168,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3854,(R Z7813 u104 104),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1148,Z5136,Z1148,Z1148⟩,⟨(R u101 Z1937 101),Z6668,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2938 121),Z7280,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4150 u36 36),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1378 91),(R Z5616 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),Z6792,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3178,Z7386,Z3178,Z3178⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4733 u8 8) u72 72),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1516,Z6170,Z1516,Z1516⟩,⟨Z2464,(R (R Z7046 u44 44) u108 108),Z2464,Z2464⟩,⟨(R u56 Z3282 56),(R Z7644 u104 104),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7759,Z35⟩,⟨(R u91 Z973 91),(R (R Z4895 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1712,Z6561,Z1712,Z1712⟩,⟨Z2806,(R Z7194 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R (R Z7830 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1194,Z5184,Z1194,Z1194⟩,⟨(R u121 Z2093 121),Z6712,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7303,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨Z622,Z4250,Z622,Z622⟩,⟨(R u27 Z1395 27),(R Z5773 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2358,Z6839,Z2358,Z2358⟩,⟨Z3199,Z7434,Z3199,Z3199⟩⟩,⟨⟨Z757,(R (R Z4768 u8 8) u72 72),Z757,Z757⟩,⟨(R Z1548 u86 86),Z6258,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u114 (R u82 Z2574 82) 114),Z7076,(R u114 (R u82 Z2574 82) 114),(R u114 (R u82 Z2574 82) 114)⟩,⟨(R Z3315 u120 120),(R Z7663 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R Z7775 u104 104),(R u1 Z101 1)⟩,⟨Z1022,Z5040,Z1022,Z1022⟩,⟨(R Z1812 u103 103),Z6592,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2862 56),(R (R Z7241 u44 44) u108 108),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z485,(R (R Z4000 u8 8) u72 72),Z7846,Z485⟩,⟨(R u56 Z1219 56),Z5400,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2163,Z6752,Z2163,Z2163⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7350,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,Z4470,Z669,Z669⟩,⟨(R u91 Z1429 91),(R (R Z6002 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2383,(R Z6857 u104 104),Z2383,Z2383⟩,⟨Z3234,(R (R Z7454 u44 44) u108 108),Z3234,Z3234⟩⟩,⟨⟨Z776,(R (R Z4792 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1584 91),(R (R Z6322 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,Z7125,Z2616,Z2616⟩,⟨Z3375,Z7688,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z181,Z3756,Z7793,Z181⟩,⟨(R u21 Z1051 21),(R Z5093 u86 86),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1880 37),(R (R Z6637 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2878 56),Z7264,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4044 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,(R (R Z5464 u36 36) u86 86),Z1307,Z1307⟩,⟨(R Z2220 u108 108),Z6773,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u6 Z686 6),(R Z4570 u36 36),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1500,Z6132,Z1500,Z1500⟩,⟨(R Z2432 u103 103),Z6873,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u56 Z3266 56),Z7477,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z806,(R (R Z4823 u8 8) u72 72),Z806,Z806⟩,⟨Z1631,Z6488,Z1631,Z1631⟩,⟨(R u56 Z2665 56),(R Z7149 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3439,(R (R Z7717 u44 44) u108 108),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R Z7747 u104 104),(R u65 Z23 65)⟩,⟨(R u114 (R u82 Z924 82) 114),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u114 (R u82 Z924 82) 114),(R u114 (R u82 Z924 82) 114)⟩,⟨Z1655,(R Z6538 u104 104),Z1655,Z1655⟩,⟨(R u101 Z2734 101),Z7177,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3861,(R (R Z7818 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),(R Z5148 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1960 37),Z6680,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2942 121),Z7286,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z596,Z4172,Z596,Z596⟩,⟨(R u91 Z1382 91),(R Z5708 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2333,Z6823,Z2333,Z2333⟩,⟨Z3182,Z7392,Z3182,Z3182⟩⟩,⟨⟨Z724,(R (R (R Z4753 u8 8) u72 72) u86 86),Z724,Z724⟩,⟨Z1520,Z6198,Z1520,Z1520⟩,⟨(R (R Z2482 u104 104) u108 108),Z7053,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3293,Z7648,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3637,Z7763,(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z982 91),(R Z4911 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1737 u38 38) u50 50),Z6566,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R u56 Z2811 56),Z7199,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3976 u8 8) u72 72),Z7834,(R u65 Z450 65)⟩,⟨(R Z1198 u85 85),Z5199,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2106 121),Z6737,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2978 121),Z7333,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4304,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1400 27),Z5800,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,Z6843,Z2367,Z2367⟩,⟨Z3203,Z7440,Z3203,Z3203⟩⟩,⟨⟨Z761,(R (R (R Z4774 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨(R Z1552 u86 86),(R (R Z6268 u44 44) u108 108),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u114 (R u82 Z2580 82) 114),Z7107,(R u114 (R u82 Z2580 82) 114),(R u114 (R u82 Z2580 82) 114)⟩,⟨Z3321,(R (R Z7669 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3696,(R (R Z7779 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u82 Z1028 82),(R Z5073 u86 86),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1817 u103 103),(R (R (R Z6603 u44 44) u104 104) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2866 56),Z7248,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z498,(R (R Z4008 u8 8) u72 72),Z7851,Z498⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z5417,(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R Z2167 u108 108),(R Z6756 u104 104),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R Z3075 u44 44),(R (R Z7355 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u6 Z673 6),Z4502,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u21 Z1449 21),Z6010,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2392,(R Z6861 u104 104),Z2392,Z2392⟩,⟨Z3246,(R Z7464 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z781,(R (R Z4798 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1591 91),Z6335,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2630,(R (R Z7130 u44 44) u108 108),Z2630,Z2630⟩,⟨Z3382,Z7694,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3762,(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z188 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5103,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6641 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u57 Z2915 57),(R Z7268 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4052,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u82 Z1344 82),(R (R Z5472 u36 36) u86 86),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u37 Z2278 37),Z6777,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3142 121),(R Z7374 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u6 Z691 6),Z4662,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1504,(R Z6140 u104 104),Z1504,Z1504⟩,⟨Z2437,Z6877,Z2437,Z2437⟩,⟨Z3270,Z7482,Z3270,Z3270⟩⟩,⟨⟨Z813,(R (R Z4831 u8 8) u72 72),Z813,Z813⟩,⟨Z1636,Z6496,Z1636,Z1636⟩,⟨Z2681,(R (R Z7153 u44 44) u108 108),Z2681,Z2681⟩,⟨Z3447,Z7727,Z3447,Z3447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36044 ok36044)
