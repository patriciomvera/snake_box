import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s29292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 900814493943431196) (lf 1417261) (lf 1417261)) (node (lf 1695943) (lf 990900775847247923) (lf 1695943) (lf 1695943)) (node (lf 13503584176538450182222) (lf 122059079008326) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1188972293469052934) (lf 963877532842246168) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 103916265447589) (lf 123156577386536) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869851) (lf 1044909887320309768) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 990900775847247914) (lf 2023639) (lf 2023639))) (node (node (lf 85231410240267290920763402) (lf 1135014320964337722) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723570860061) (lf 138551351017536) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338141) (lf 8707601870102859120652) (lf 6510338141) (lf 6510338141)) (lf 141304358887647)) (node (node (lf 1335331) (lf 92369177608216) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 1153019920293822476) (lf 581699) (lf 581699)) (node (lf 127008828350631) (lf 891790796242894862) (lf 127008828350631) (lf 127008828350631)) (lf 3277083))) (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 7315234829) (lf 1135017067730141212) (lf 7315234829) (lf 7315234829)) (node (lf 14698586323) (lf 7231754255613330292744) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 140753058660456) (lf 1007733) (lf 1007733))) (node (node (lf 1171595) (lf 963856091493089308) (lf 1171595) (lf 1171595)) (node (lf 1564823) (lf 9297996777246626889772) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 8117459179931387346952) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 8781695117560772362300) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241361947) (lf 1008922877850550356) (lf 6241361947) (lf 6241361947)) (node (lf 103916399665309) (lf 123159530176596) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772459235) (lf 7305793435686459179020) (lf 15772459235) (lf 15772459235)) (lf 70927023611969)) (node (node (lf 99517413499043) (lf 9297942723055982067736) (lf 99517413499043) (lf 99517413499043)) (node (lf 954873085387358340) (lf 13289021510) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608659625) (lf 9445723835731228196878) (lf 128108608659625) (lf 128108608659625)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 3154468879) (lf 9371720695450234617886) (lf 3154468879) (lf 3154468879)) (node (lf 1098999269653364932) (lf 8781289765007005958152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056371) (lf 8707854079378573721626) (lf 2056371) (lf 2056371))) (node (node (lf 10671480967) (lf 878307491728326696) (lf 10671480967) (lf 10671480967)) (node (lf 12416622745) (lf 123156845821996) (lf 12416622745) (lf 12416622745)) (node (lf 1008927827197329564) (lf 9445777875628221857800) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658288700) (lf 8781695121958818873412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 1117015865977405536) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697948) (lf 806221308240166920) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307766132963) (lf 8781641047976964751372) (lf 130307766132963) (lf 130307766132963)) (lf 141303956119745)) (node (node (lf 6912548903) (lf 1117002668952191000) (lf 6912548903) (lf 6912548903)) (node (lf 13490512069) (lf 84665818234906) (lf 13490512069) (lf 13490512069)) (node (lf 8255283307) (lf 108862657576996) (lf 8255283307) (lf 8255283307)) (lf 3391803))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (node (lf 167128854790184) (lf 95668786282536) (lf 167128854790184) (lf 167128854790184)) (node (lf 8120885333) (lf 8117261021547782684680) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 8191345250811324891172) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 109962840858670) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 7084387492795500675124) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862875) (lf 120955675049996) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664527037) (lf 8781650099156684619868) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581552427150) (lf 7084252369413516525592) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325151) (lf 990866690986631176) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041039229124) (lf 120955809267726) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293449)) (node (node (lf 7046766601) (lf 6198817663272125448220) (lf 7046766601) (lf 7046766601)) (node (lf 1794255) (lf 135805658841130) (lf 1794255) (lf 1794255)) (node (lf 1639370194860933164) (lf 107764756545596) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3293511)))) (node (node (node (node (lf 90119) (lf 3211615) (lf 90119) (lf 90119)) (node (lf 7315234859) (lf 6862999529118679597084) (lf 7315234859) (lf 7315234859)) (node (lf 14966972615) (lf 1153030368271532102) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 140750776959046) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 13490004103) (lf 1035935126880305176) (lf 13490004103) (lf 13490004103)) (node (lf 1098979476296319140) (lf 136350717116456) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846135515) (lf 7231970428395444469768) (lf 16846135515) (lf 16846135515)) (node (lf 141303956283625) (lf 1062970465587003434) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85232590957989897410068490) (lf 1008913531800387648) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738221912093) (lf 1035945575461994582) (lf 35738221912093) (lf 35738221912093)) (node (lf 794717) (lf 882782497342308364) (lf 794717) (lf 794717)) (lf 140203773386943)) (node (node (lf 15235063971) (lf 900814493674995736) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 16577052686) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 1062927584633110542) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277089))) (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 8559919828922833928200) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 7231862351899992031258) (lf 811059) (lf 811059))) (node (node (lf 1206988890263601156) (lf 13087506460) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 2023575) (lf 105564659515436) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441811996) (lf 8781541966586139164680) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816731) (lf 8707755023276515573828) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241361933) (lf 1117009268907638868) (lf 6241361933) (lf 6241361933)) (node (lf 106115557138605) (lf 123159664394326) (lf 106115557138605) (lf 106115557138605)) (node (lf 8634112179769926238370) (lf 8707745985290935238668) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926620958785)) (node (node (lf 125905692598437) (lf 7084387477402337886232) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504854511682) (lf 16577691740) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899593) (lf 9445795893325266255886) (lf 136904835899593) (lf 136904835899593)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 123155906297886) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 9127149576) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 882795691481841700) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7600842271574514024582) (lf 13087604776) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 78074720927756) (lf 1826911) (lf 1826911)) (node (lf 141304224768221) (lf 8191345269503022563398) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 4228112399) (lf 1117019164512288870) (lf 4228112399) (lf 4228112399)) (node (lf 4228341807) (lf 9127780360) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681061) (lf 8781650055176219508748) (lf 130307497681061) (lf 130307497681061)) (lf 1157564758855778496)) (node (node (lf 15503532199) (lf 8265096191712208519192) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 846775147242684452) (lf 13490512009) (lf 13490512009)) (node (lf 7181459499) (lf 129753378816036) (lf 7181459499) (lf 7181459499)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3211649) (lf 11208302727) (lf 11208302727)) (node (lf 434227) (lf 8265006128515753967656) (lf 434227) (lf 434227)) (node (lf 8120885273) (lf 738665108498317320) (lf 8120885273) (lf 8120885273)) (node (lf 16980549845) (lf 8781650068370359042084) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429708439) (lf 878304193998700596) (lf 14429708439) (lf 14429708439)) (node (lf 1126003273486450842) (lf 13423247412) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699612375) (lf 130851279847436) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131196) (lf 8781713149551467921500) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4362330137) (lf 6346391613663047041048) (lf 4362330137) (lf 4362330137)) (node (lf 8657575997) (lf 1112511162878771208) (lf 8657575997) (lf 8657575997)) (node (lf 9003074083391570215076) (lf 130851414065166) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244301)) (node (node (lf 128104447385737) (lf 900806797361922076) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925315) (lf 1071960072789655603) (lf 1925315) (lf 1925315)) (node (lf 139104127639781) (lf 127555966140476) (lf 139104127639781) (lf 139104127639781)) (lf 3244363)))) (node (node (node (node (lf 548883) (lf 3342687) (lf 548883) (lf 548883)) (node (lf 33538124898317) (lf 900822190524940316) (lf 33538124898317) (lf 33538124898317)) (node (lf 14966972559) (lf 1153049059969204328) (lf 14966972559) (lf 14966972559)) (node (lf 140203773485231) (lf 130856648556636) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13490135177) (lf 711654512359882780) (lf 13490135177) (lf 13490135177)) (node (lf 1564857) (lf 7895990184446622285868) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 8781496930589865377800) (lf 14967070875) (lf 14967070875)) (node (lf 9445854497302812360888) (lf 1071984262045827114) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6862900449933387776138) (lf 13087801408) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570810909) (lf 1117015866312949856) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490653) (lf 1062926485121482764) (lf 141302345490653) (lf 141302345490653)) (lf 9445881518900173848766)) (node (node (lf 55528357437477) (lf 94568200896536) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459212463387459588) (lf 1153057303823384590) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500755045) (lf 8191237152325639897102) (lf 66527500755045) (lf 66527500755045)) (lf 3227941))) (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (node (lf 103365704188044) (lf 136349911810076) (lf 103365704188044) (lf 103365704188044)) (node (lf 5704933445) (lf 6051171642093026263048) (lf 5704933445) (lf 5704933445)) (node (lf 2007251) (lf 7305793443383040573466) (lf 2007251) (lf 2007251))) (node (node (lf 11610988677) (lf 864777999202385950) (lf 11610988677) (lf 11610988677)) (node (lf 3825639449) (lf 963880282963492908) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766869) (lf 8781641045777941495816) (lf 139103053766869) (lf 139103053766869)) (node (lf 9372081034554964132026) (lf 8560280149878373056580) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506572230797) (lf 1035945575126450262) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472877) (lf 139653010145376) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930430971941) (lf 8191246158425383026700) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002337)) (node (node (lf 125906229502117) (lf 8265006119719660945432) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 16577790056) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 108861986488346) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473717))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 130853629116558) (lf 6420241649148895789096) (lf 130853629116558) (lf 130853629116558)) (node (lf 103367511432038389123694614) (lf 120955406614536) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 7305757420083579682852) (lf 8121131061) (lf 8121131061))) (node (node (lf 1155209) (lf 878307491996762156) (lf 1155209) (lf 1155209)) (node (lf 9150449853405299277976) (lf 900825490267832366) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364451359) (lf 7305550241306580729868) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067049149) (lf 8560289158177139441734) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 105014032031887) (lf 16644595832) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 738665109102297096) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 9445795892225754628108) (lf 130307766132901) (lf 130307766132901)) (lf 3252619)) (node (node (lf 15503581351) (lf 8265105198911463276568) (lf 15503581351) (lf 15503581351)) (node (lf 128106595131529) (lf 999889283538378788) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 13153894442) (lf 16846266603) (lf 16846266603)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 878288798956634136) (lf 13355835527) (lf 13355835527)) (node (lf 1482931) (lf 13423149096) (lf 1482931) (lf 1482931)) (node (lf 8120967193) (lf 8191093033839028895752) (lf 8120967193) (lf 8120967193)) (node (lf 16443416757) (lf 1044938474622779434) (lf 16443416757) (lf 16443416757))) (node (node (lf 1677910025) (lf 1026927929504596020) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026797) (lf 1135017069743407162) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265145767599913156766) (lf 8191048000041778364428) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872510601273245884) (lf 9445804944504986124382) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6509797401) (lf 8264852997332330070040) (lf 6509797401) (lf 6509797401)) (node (lf 106115624304824) (lf 1153057303420731400) (lf 106115624304824) (lf 106115624304824)) (node (lf 108203214782563847118798886) (lf 6936714440123032567822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162383)) (node (node (lf 1044928033423917192) (lf 86871887822876) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1053962173398139018) (lf 1112511166905303108) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 138554371817700) (lf 108864805060676) (lf 138554371817700) (lf 138554371817700)) (lf 3162451)))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 1138821) (lf 1138821)) (node (lf 3020201997) (lf 8265006121918684200988) (lf 3020201997) (lf 3020201997)) (node (lf 15034073288) (lf 5682227753418909384712) (lf 15034073288) (lf 15034073288)) (node (lf 1144045712696983726) (lf 130856782774366) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 122891) (lf 109961632899100) (lf 122891) (lf 122891)) (node (lf 1564851) (lf 6862999537914772619308) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 8560172030501967134728) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 8117459208518689669180) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618172539877081226) (lf 138551888011388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187757) (lf 16913072252) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040483) (lf 7305757406889440149516) (lf 6913040483) (lf 6913040483)) (lf 70927023841377)) (node (node (lf 88255274378863047984037892) (lf 900815593186639896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 12617932860) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621353597059760168) (lf 8117459183229922230286) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763625100) (lf 8264898036627138740254) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7852433477) (lf 7305550239107557474312) (lf 7852433477) (lf 7852433477)) (node (lf 2023635) (lf 8781532969282489057306) (lf 2023635) (lf 2023635))) (node (node (lf 9961448981879698046982) (lf 1008913529518686238) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8120639529) (lf 9150539918246993887276) (lf 8120639529) (lf 8120639529)) (node (lf 123709890928797) (lf 8781650052977196253192) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492541) (lf 8560289157077627813956) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 120956816408716) (lf 1026943873429831776) (lf 120956816408716) (lf 120956816408716)) (node (lf 139100905971869) (lf 138555109113976) (lf 139100905971869) (lf 139100905971869)) (node (lf 107598678076773038304280612) (lf 9445624755439914237964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304358772929)) (node (node (lf 8412490009117514285188) (lf 954873082366558232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 17180917811) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020815994978472) (lf 129752707727386) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 4362461229) (lf 8412490009113151242280) (lf 4362461229) (lf 4362461229)) (node (lf 1108007568553951382) (lf 130851011411976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564565) (lf 8707745998485074772004) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161240211) (lf 1026927928967725100) (lf 14161240211) (lf 14161240211)) (node (lf 67623924883483) (lf 1008916279371497518) (lf 67623924883483) (lf 67623924883483)) (node (lf 105785658228184424664186910) (lf 9395585036) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 141304224653533) (lf 8781695123058330501190) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 855771350710796430) (lf 1135043458626453624) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325087) (lf 98415417835528) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079493) (lf 9529802766) (lf 134706081079493) (lf 134706081079493)) (lf 3178761)) (node (node (lf 2751766537) (lf 9150593950447406153752) (lf 2751766537) (lf 2751766537)) (node (lf 876623) (lf 103358119960618) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 15570108458) (lf 1941613) (lf 1941613)) (lf 3162439))) (node (node (node (lf 1122313) (lf 864774700667502616) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 9150539916047970631720) (lf 1482805) (lf 1482805)) (node (lf 1549304248956272664) (lf 882780298319052808) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 974935) (lf 1044942872669356074) (lf 974935) (lf 974935))) (node (node (lf 12349284502) (lf 878307492936286266) (lf 12349284502) (lf 12349284502)) (node (lf 33539064504349) (lf 123158187999296) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371950412022486253726) (lf 7231862344203410636812) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711704186634747966)) (node (node (lf 1297089471254331416) (lf 900812294651707416) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 140750441922744) (lf 1112496869495832588) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407277777095) (lf 8191093037137563779086) (lf 131407277777095) (lf 131407277777095)) (lf 3293455)) (node (node (lf 90068884478223274941366282) (lf 92369446043676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302181903) (lf 1112518863486812228) (lf 5302181903) (lf 5302181903)) (node (lf 138554371768492) (lf 129755526299716) (lf 138554371768492) (lf 138554371768492)) (lf 3277145))))) (node (node (node (node (node (lf 155653) (lf 3293533) (lf 155653) (lf 155653)) (node (lf 3020251173) (lf 94568469331996) (lf 3020251173) (lf 3020251173)) (node (lf 1827023) (lf 990900777659367494) (lf 1827023) (lf 1827023)) (node (lf 13503584176538450182190) (lf 127556637229126) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1188972293469052932) (lf 1008889888743620632) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 134702859460773) (lf 9150593959243499175976) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087579) (lf 1062924286098227208) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 999907975236206634) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 109964048818240) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221977645) (lf 139650862661696) (lf 35738221977645) (lf 35738221977645)) (node (lf 794719) (lf 8781388846397831544844) (lf 794719) (lf 794719)) (lf 141304358887615)) (node (node (lf 2885984291) (lf 9150341748868272947224) (lf 2885984291) (lf 2885984291)) (node (lf 680003) (lf 1153057303689166860) (lf 680003) (lf 680003)) (node (lf 131407143297191) (lf 990869989521440782) (lf 131407143297191) (lf 131407143297191)) (lf 3178785))) (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 116558702215196) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 7305541231908302716936) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 130857722298476) (lf 958563) (lf 958563))) (node (node (lf 1269899) (lf 1008892087766876188) (lf 1269899) (lf 1269899)) (node (lf 2023615) (lf 900825490133614636) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 8191246156226359771144) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599003) (lf 8117459212916736180292) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025421) (lf 1026937276360065108) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399599773) (lf 9150593983432754987092) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 8117450174931155845132) (lf 15369789603) (lf 15369789603)) (lf 70926889590881)) (node (node (lf 125905692565667) (lf 7084360455804573614104) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 16577511494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 8560289127390813863950) (lf 136904835915977) (lf 136904835915977)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3473779) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 8265006123018195828766) (lf 7449468971) (lf 7449468971)) (node (lf 120960574963908) (lf 9445372551661757775880) (lf 120960574963908) (lf 120960574963908)) (node (lf 1859795) (lf 8560289133987883630618) (lf 1859795) (lf 1859795))) (node (node (lf 11745222791) (lf 963877533915988008) (lf 11745222791) (lf 11745222791)) (node (lf 16711622837) (lf 9150593961442522431532) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232520860) (lf 8781713103371979554824) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 9445777908613570691140) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2080595983) (lf 1135030264486920288) (lf 2080595983) (lf 2080595983)) (node (lf 9298010295745849426076) (lf 1112466082901360648) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108474425541) (lf 9445723834631716569100) (lf 128108474425541) (lf 128108474425541)) (lf 1157564759124410592)) (node (node (lf 11342766243) (lf 1135017067461705752) (lf 11342766243) (lf 11342766243)) (node (lf 128106595147973) (lf 846761396367941658) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 120957285662756) (lf 7315742763) (lf 7315742763)) (lf 3195197))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 167130062766124) (lf 900825489865179176) (lf 167130062766124) (lf 167130062766124)) (node (lf 5839167513) (lf 8191047997842755108872) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 8707854084876131860516) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429659287) (lf 1008913530592428078) (lf 14429659287) (lf 14429659287)) (node (lf 855787295844221082) (lf 900822192135553076) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862871) (lf 122055186694156) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664395965) (lf 9445732885811436437596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2080612377) (lf 900805697581842456) (lf 2080612377) (lf 2080612377)) (node (lf 1581121) (lf 990866692798906376) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229092) (lf 122055320911886) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326217)) (node (node (lf 89464347826474012186542088) (lf 6420178592157042720796) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925327) (lf 882808893070671932) (lf 1925327) (lf 1925327)) (node (lf 1639378441399517228) (lf 108864268189756) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3342663)))) (node (node (node (node (lf 155655) (lf 3244383) (lf 155655) (lf 155655)) (node (lf 33538124898341) (lf 7084360458003596869660) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714439) (lf 1153057307581481030) (lf 16040714439) (lf 16040714439)) (node (lf 110621361574202983892762670) (lf 122060555403356) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11342520453) (lf 13087473688) (lf 11342520453) (lf 11342520453)) (node (lf 1098981675319574692) (lf 9372080988917983051816) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832853147) (lf 7305757404690416893960) (lf 14832853147) (lf 14832853147)) (node (lf 136905641238713) (lf 1071977664975962154) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87421711769747) (lf 1026927930309902400) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311917) (lf 14362935382) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838173) (lf 891789696731267084) (lf 8657838173) (lf 8657838173)) (lf 9445881521099734106334)) (node (node (lf 1017911383462019235) (lf 7822194189957278826520) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1859779) (lf 98415820488718) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266164902) (lf 7231970431693979353102) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293473))) (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 9371954881531346681884) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 8781280757807751200776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 8191093043734633545754) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1206988891270258698) (lf 1116978478823964700) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9076653869361316282518) (lf 9150449846254446313516) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890978005) (lf 8191345235418162102280) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 8781541999571487998020) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241624093) (lf 1135023667417153620) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138589) (lf 9150593984532266614870) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876069) (lf 8781532961585907662860) (lf 1876069) (lf 1876069)) (lf 14167680482238421270592)) (node (node (lf 125906229469349) (lf 102264782405656) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664488512300269574) (lf 14898937907) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899561) (lf 90170288537626) (lf 136904835899561) (lf 136904835899561)) (lf 3326257))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 131404458745999) (lf 9150593953745941037086) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283844) (lf 103363220307976) (lf 134155184283844) (lf 134155184283844)) (node (lf 2007157) (lf 990882084149346340) (lf 2007157) (lf 2007157))) (node (node (lf 9597722761) (lf 878300894926897196) (lf 9597722761) (lf 9597722761)) (node (lf 12416524441) (lf 136350985551916) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 6051171644292049518604) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768189) (lf 8707854103567829532742) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6375596047) (lf 1135033563021803622) (lf 6375596047) (lf 6375596047)) (node (lf 8523341871) (lf 16577003528) (lf 8523341871) (lf 8523341871)) (node (lf 125909316706469) (lf 9445732841830971326476) (lf 125909316706469) (lf 125909316706469)) (lf 1157563659344150720)) (node (node (lf 11745419427) (lf 8412670144302153367576) (lf 11745419427) (lf 11745419427)) (node (lf 128106595147913) (lf 882803944261713956) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255266859) (lf 130852890460196) (lf 8255266859) (lf 8255266859)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3309953) (lf 13355786375) (lf 13355786375)) (node (lf 483379) (lf 9150449844055423057960) (lf 483379) (lf 483379)) (node (lf 8120967253) (lf 6936714436824497684488) (lf 8120967253) (lf 8120967253)) (node (lf 16980549813) (lf 9445804912619148918820) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 878307492533633076) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 1135017069340753972) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245099679) (lf 140746884644876) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345000124) (lf 9445795936206219739228) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509813785) (lf 7084261376612771282968) (lf 6509813785) (lf 6509813785)) (node (lf 1056833) (lf 1044933528968298504) (lf 1056833) (lf 1056833)) (node (lf 9003074085041038983332) (lf 140747018862606) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260685)) (node (node (lf 128105521160329) (lf 7822131141761518780444) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925339) (lf 891820490371940420) (lf 1925339) (lf 1925339)) (node (lf 130307900350637) (lf 129754989428796) (lf 130307900350637) (lf 130307900350637)) (lf 3260747)))) (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (node (lf 59927477723179) (lf 8264979100320919928860) (lf 59927477723179) (lf 59927477723179)) (node (lf 16040714383) (lf 1153057309863182440) (lf 16040714383) (lf 16040714383)) (node (lf 140203773452463) (lf 140752253354076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13490266249) (lf 878300893853155356) (lf 13490266249) (lf 13490266249)) (node (lf 1515687) (lf 8264925065921484406828) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 7305793433487435923464) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 1153052355081388074) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043492070650799079562) (lf 1135014321366990912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 95507501207548606221221916) (lf 15302459492) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 17248821471) (lf 1071933684510441484) (lf 17248821471) (lf 17248821471)) (lf 9408965512754617893054)) (node (node (lf 55528894308389) (lf 9150359763266782461976) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459221259480481796) (lf 417834) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 57731273498665) (lf 8560172033800502018062) (lf 57731273498665) (lf 57731273498665)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129754989961380) (lf 138548935098396) (lf 129754989961380) (lf 129754989961380)) (node (lf 51132995625029) (lf 639585916695986184) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007219) (lf 8117450182627737239578) (lf 2007219) (lf 2007219))) (node (node (lf 11611119757) (lf 878307491057238046) (lf 11611119757) (lf 11611119757)) (node (lf 8120639541) (lf 13423181868) (lf 8120639541) (lf 8120639541)) (node (lf 121510733455517) (lf 9445723832432693313544) (lf 121510733455517) (lf 121510733455517)) (node (lf 2072701) (lf 8707854102468317904964) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 14362435670) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 126459138850916) (lf 139101174472861) (lf 139101174472861)) (node (lf 57731139018789) (lf 8560181039900245147660) (lf 57731139018789) (lf 57731139018789)) (lf 141304359002305)) (node (node (lf 125905692565637) (lf 105563317338136) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497927) (lf 15839158380) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425576) (lf 120956614574106) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522869))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 130854635823246) (lf 900814494748737576) (lf 130854635823246) (lf 130854635823246)) (node (lf 122609976631495) (lf 122054918258696) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 8117414159328276348964) (lf 8389566565) (lf 8389566565))) (node (node (lf 9530605704) (lf 109964250415148) (lf 9530605704) (lf 9530605704)) (node (lf 1531963) (lf 7822284274044454305838) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 8559928838321111941132) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 8707863110767084290118) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218076303) (lf 16912572540) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 806234502379896840) (lf 12953575583) (lf 12953575583)) (node (lf 134705812644037) (lf 9445804899425009385484) (lf 134705812644037) (lf 134705812644037)) (lf 3318163)) (node (node (lf 15503515783) (lf 117657945423896) (lf 15503515783) (lf 15503515783)) (node (lf 15638012041) (lf 1071946878650048548) (lf 15638012041) (lf 15638012041)) (node (lf 16040943843) (lf 13288128554) (lf 16040943843) (lf 16040943843)) (lf 3260741))) (node (node (node (lf 13355901063) (lf 878296495538143256) (lf 13355901063) (lf 13355901063)) (node (lf 1532083) (lf 7896161319033439420456) (lf 1532083) (lf 1532083)) (node (lf 1549304248956272724) (lf 8781388844198808289288) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 991351) (lf 1062952873400696874) (lf 991351) (lf 991351))) (node (node (lf 204809) (lf 1035935128759353396) (lf 204809) (lf 204809)) (node (lf 35738222026781) (lf 1008916280579457088) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161194654) (lf 8559982881516640485388) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2089087) (lf 9445795942803289505896) (lf 2089087) (lf 2089087))) (node (node (lf 6510092317) (lf 86871619387416) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151800) (lf 12013633548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108203214755541699262988326) (lf 7231862345302922264590) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211535)) (node (node (lf 1044936279962468488) (lf 9150296715071022415900) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 1044942877702815812) (lf 1695823) (lf 1695823)) (node (lf 130307833233580) (lf 120959433146436) (lf 130307833233580) (lf 130307833233580)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 7315234853) (lf 105563585773596) (lf 7315234853) (lf 7315234853)) (node (lf 5839167571) (lf 6051162634893771505672) (lf 5839167571) (lf 5839167571)) (node (lf 1076488969238724782) (lf 140752387571806) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 221195) (lf 109964250284060) (lf 221195) (lf 221195)) (node (lf 1466535) (lf 7084360466799689891884) (lf 1466535) (lf 1466535)) (node (lf 68725987057749) (lf 8707745983091911983112) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 8560181066288524214332) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 138551888470140) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 17047289982) (lf 106115557187741) (lf 106115557187741)) (node (lf 7181475939) (lf 8117414146134136815628) (lf 7181475939) (lf 7181475939)) (lf 70927023841345)) (node (node (lf 95119098552483) (lf 7822203197156533583896) (lf 95119098552483) (lf 95119098552483)) (node (lf 125907571875973) (lf 13154803780) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621361843598295080) (lf 8191246159524894654478) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 6420241643651337650206) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 8117206978352254140424) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023603) (lf 9445615755937240875034) (lf 2023603) (lf 2023603))) (node (node (lf 9961593097067773902854) (lf 13087522846) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8120639513) (lf 8265105209906579554348) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218653) (lf 9445732839631948070920) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 8707863109667572662340) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 120958896808090) (lf 1035951072684589152) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100905906333) (lf 139654620758136) (lf 139100905906333) (lf 139100905906333)) (node (lf 107598382910851810972958756) (lf 8191345237617185357836) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 141304224751841)) (node (node (lf 8412526037914533249156) (lf 963880281621315608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 17181335680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 130852219371546) (lf 1925227) (lf 1925227)) (lf 3473719))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 4362461225) (lf 94569274638376) (lf 4362461225) (lf 4362461225)) (node (lf 1108003719927611542) (lf 140746616209416) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564533) (lf 8781532974780047196196) (lf 7852564533) (lf 7852564533))) (node (node (lf 945853788618670227) (lf 13087637548) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124558541550665754) (lf 13423198254) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 103363488743436) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653501) (lf 9445777909713082318918) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999886538786652302) (lf 5829873772398985314328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325179) (lf 846751500763291656) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 103363622961166) (lf 134706081079461) (lf 134706081079461)) (lf 3211529)) (node (node (lf 7046766629) (lf 125354526933016) (lf 7046766629) (lf 7046766629)) (node (lf 876635) (lf 107764152565802) (lf 876635) (lf 876635)) (node (lf 68726792478821) (lf 15838576682) (lf 68726792478821) (lf 68726792478821)) (lf 3211591))) (node (node (node (lf 9740061028098481635332) (lf 878307490654584856) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 93091568025198314593337380) (lf 8265105207707556298792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248956256280) (lf 891787497708011528) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2040055) (lf 1062957271447273514) (lf 2040055) (lf 2040055))) (node (node (lf 101165338640520) (lf 109963646165050) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860085) (lf 125357211287616) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 7305649320498383061004) (lf 1843297) (lf 1843297)) (lf 115457138711704186634616894)) (node (node (lf 1297089473536049180) (lf 7822176175558769311768) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 140750441906360) (lf 999897532962947084) (lf 140750441906360) (lf 140750441906360)) (node (lf 131407277777063) (lf 8707601871202370748430) (lf 131407277777063) (lf 131407277777063)) (lf 3326223)) (node (node (lf 90068884532267570048622602) (lf 6641602571436743295004) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1112519962998456388) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 130855037943876) (lf 1957999) (lf 1957999)) (lf 3178845))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 286725) (lf 286725)) (node (lf 4094009387) (lf 7084333436405832597532) (lf 4094009387) (lf 4094009387)) (node (lf 1958095) (lf 1112510067527876678) (lf 1958095) (lf 1958095)) (node (lf 13503516619794991923246) (lf 129755660517446) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268778631) (lf 1008913529116033048) (lf 10268778631) (lf 10268778631)) (node (lf 9002857885867424759972) (lf 125355600674856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967087323) (lf 1071931485487185928) (lf 14967087323) (lf 14967087323)) (node (lf 8658034793) (lf 1062958370958917674) (lf 8658034793) (lf 8658034793))) (node (node (lf 85232590957989897477251082) (lf 954870336271843392) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738221977629) (lf 14228717652) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838175) (lf 9445471633052583362572) (lf 8657838175) (lf 8657838175)) (lf 141304358756543)) (node (node (lf 2886000675) (lf 6420241640352802766872) (lf 2886000675) (lf 2886000675)) (node (lf 1614019) (lf 9529876494) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266394310) (lf 999877188910399502) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211553))) (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 8265105201110486532124) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 8117197971152999383048) (lf 14698602707) (lf 14698602707)) (node (lf 1007715) (lf 140753327095916) (lf 1007715) (lf 1007715))) (node (node (lf 1155085) (lf 1008913529384468508) (lf 1155085) (lf 1155085)) (node (lf 1368215) (lf 7896071249239915102252) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 8560181037701221892104) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980598971) (lf 8191246189211708604484) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069837) (lf 14228676692) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021037) (lf 138552693194836) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 8191237151226128269324) (lf 15772475619) (lf 15772475619)) (lf 70926889590849)) (node (node (lf 99517413531813) (lf 900818891721572376) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276495052932) (lf 14764703795) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835915945) (lf 8707863079980758712334) (lf 136904835915945) (lf 136904835915945)) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3539315) (lf 11074084997) (lf 11074084997)) (node (lf 7449468943) (lf 954873082769211422) (lf 7449468943) (lf 7449468943)) (node (lf 134155184283858) (lf 84671522357256) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859763) (lf 8781650062872800903194) (lf 1859763) (lf 1859763))) (node (node (lf 11745353871) (lf 1026927928699289640) (lf 11745353871) (lf 11745353871)) (node (lf 12953526441) (lf 9371954890327439704108) (lf 12953526441) (lf 12953526441)) (node (lf 1135028616763703452) (lf 9445795890026731372552) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792886373586534460) (lf 8781713136357328388164) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6375596059) (lf 15302418532) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808193998979228) (lf 9127223304) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108474425509) (lf 8560289126291302236172) (lf 128108474425509) (lf 128108474425509)) (lf 1157564759124410560)) (node (node (lf 11745435815) (lf 1144024266716463128) (lf 11745435815) (lf 11745435815)) (node (lf 110514274869385) (lf 882803943590625306) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960547) (lf 122056797306916) (lf 7449960547) (lf 7449960547)) (lf 3277117))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 167130062749736) (lf 7822284270745919422504) (lf 167130062749736) (lf 167130062749736)) (node (lf 8120967255) (lf 8559982879317617229832) (lf 8120967255) (lf 8120967255)) (node (lf 16712114357) (lf 8781641061171104284708) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546515) (lf 13087653934) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065261234) (lf 9297996781644673400884) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025162911) (lf 127552744914956) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104127525053) (lf 8707908158857985982556) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362330141) (lf 8264843990133075312664) (lf 4362330141) (lf 4362330141)) (node (lf 532541) (lf 999873890375589896) (lf 532541) (lf 532541)) (node (lf 8707908163813707907236) (lf 127552879132686) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178765)) (node (node (lf 128104447402149) (lf 6862900449926877265948) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695883) (lf 990895278289027123) (lf 1695883) (lf 1695883)) (node (lf 13429788191944845590572) (lf 120958896275516) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162443)))) (node (node (node (node (lf 286727) (lf 3277151) (lf 286727) (lf 286727)) (node (lf 24741897609229) (lf 900818891990007836) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165199) (lf 999920075568562268) (lf 13893165199) (lf 13893165199)) (node (lf 140203773485287) (lf 127558113624156) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 13490004101) (lf 1116976279800709144) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730989123072213014) (lf 7084333445201925619756) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 8117414143935113560072) (lf 14967070931) (lf 14967070931)) (node (lf 141303956185273) (lf 1153042459476590634) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102815008792731) (lf 1035935129564659776) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661785629) (lf 1117010368754810966) (lf 33538661785629) (lf 33538661785629)) (node (lf 1056865) (lf 999876089398771724) (lf 1056865) (lf 1056865)) (lf 9445881521099734106302)) (node (node (lf 1351717) (lf 7895981166252251250712) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 135799215833102) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 7305757407988951777294) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326241))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 125354795368476) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 9445363544462503018504) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 7231970438291049119770) (lf 2056437) (lf 2056437))) (node (node (lf 9887652997285959254020) (lf 1135014318951071772) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1515577) (lf 9298023798844391161900) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 8560280116893024223240) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 9445624786226239815748) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 1008923977362178134) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 136354475212896) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162520133) (lf 9445615748240659480588) (lf 59930162520133) (lf 59930162520133)) (lf 14167680482238152835136)) (node (node (lf 125905424130181) (lf 900825488791437336) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736546106338197510) (lf 14899634270) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474212521) (lf 10335109146) (lf 128108474212521) (lf 128108474212521)) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 104465350049934) (lf 125354929586206) (lf 104465350049934) (lf 104465350049934)) (node (lf 1761367) (lf 107761266884616) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 1062939679261016100) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171597) (lf 878304193461829676) (lf 1171597) (lf 1171597)) (node (lf 16711622825) (lf 138550008840236) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 639588115719241740) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 8781641079862801956934) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52228882915343) (lf 1144040762276560998) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 693629112828510216) (lf 8523341855) (lf 8523341855)) (node (lf 134706081112293) (lf 8707908114877520871436) (lf 134706081112293) (lf 134706081112293)) (lf 3162371)) (node (node (lf 15503515811) (lf 116558433779736) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 1112496871106445348) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 140748495257636) (lf 16040960235) (lf 16040960235)) (lf 3178821))) (node (node (node (lf 10134610055) (lf 702645114081869848) (lf 10134610055) (lf 10134610055)) (node (lf 417827) (lf 9298023796645367906344) (lf 417827) (lf 417827)) (node (lf 6510256153) (lf 7305649318299359805448) (lf 6510256153) (lf 6510256153)) (node (lf 16443547861) (lf 882808885621522474) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 109963243511860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 9298023806540972556346) (lf 1548349) (lf 1548349)) (node (lf 140202699579551) (lf 7231817308207136849932) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513899808129212) (lf 9445804943405474496604) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6510092319) (lf 900806797093486616) (lf 6510092319) (lf 6510092319)) (node (lf 141300197744829) (lf 1112516660436992008) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892455) (lf 7231817309306648477710) (lf 1892455) (lf 1892455)) (lf 3293453)) (node (node (lf 828755251310133384) (lf 7895918118056491204636) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794187) (lf 1112497972765573188) (lf 1794187) (lf 1794187)) (node (lf 139104127639725) (lf 130854501072956) (lf 139104127639725) (lf 139104127639725)) (lf 3293515)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 900825489059872796) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843407) (lf 1153057310265835630) (lf 1843407) (lf 1843407)) (node (lf 140203773255855) (lf 127558247841886) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7379454317793297612932) (lf 878304192388087836) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515671) (lf 95669054717996) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 8117450172732132589576) (lf 16846119067) (lf 16846119067)) (node (lf 1121531563521933496) (lf 8117450201319434911804) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618172539944263818) (lf 117661167083606) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 95509714830349899516968988) (lf 15436677222) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17248821469) (lf 1152998479011069964) (lf 17248821469) (lf 17248821469)) (lf 2105473)) (node (node (lf 55528894341157) (lf 6641611576436974796824) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565910645915652) (lf 2023466) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500754985) (lf 8707745986390446866446) (lf 66527500754985) (lf 66527500754985)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 129753983254668) (lf 139648446742556) (lf 129753983254668) (lf 129753983254668)) (node (lf 6241820741) (lf 6936615357632695353352) (lf 6241820741) (lf 6241820741)) (node (lf 2056439) (lf 8191237158922709663770) (lf 2056439) (lf 2056439))) (node (node (lf 774704907278172292) (lf 109961767116830) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362543145) (lf 1117002670294368300) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766813) (lf 8560289124092278980616) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732019261) (lf 8781641078763290329156) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121508719730829) (lf 14362894422) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 136354743648356) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745918533) (lf 8707754992490189996044) (lf 64328745918533) (lf 64328745918533)) (lf 141304358969569)) (node (node (lf 6641602578041397330052) (lf 9150449835259330035736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 15973376110) (lf 127008023044231) (lf 127008023044231)) (node (lf 1049465172316979368) (lf 122056126218266) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 7822194198753371848744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 127552476479496) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 7305793448880598712356) (lf 8389566549) (lf 8389566549))) (node (node (lf 5570256915) (lf 954870334929666092) (lf 5570256915) (lf 5570256915)) (node (lf 33539064422427) (lf 8265006131814288850990) (lf 33539064422427) (lf 33539064422427)) (node (lf 105785658228184424664186958) (lf 84671790792716) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719069) (lf 8781650087062056714310) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218043535) (lf 16913031292) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 1112479277041090568) (lf 17114341567) (lf 17114341567)) (node (lf 134705812644005) (lf 84671925010446) (lf 134705812644005) (lf 134705812644005)) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 9150548914451132366872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044945627757707400) (lf 1153019921904435236) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846282987) (lf 14764703786) (lf 16846282987) (lf 16846282987)) (lf 3293509))) (node (node (node (lf 13356032135) (lf 878297595049787416) (lf 13356032135) (lf 13356032135)) (node (lf 1466531) (lf 8265096200508301541416) (lf 1466531) (lf 1466531)) (node (lf 1549291054145634328) (lf 9445471630853560107016) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1040503) (lf 990899676335603754) (lf 1040503) (lf 1040503))) (node (node (lf 466969) (lf 13087703092) (lf 466969) (lf 466969)) (node (lf 68723839311931) (lf 13423345728) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161129118) (lf 8707556834106585333772) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023726687) (lf 9445804950002544263272) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6510092313) (lf 6346436649659320827928) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620231151800) (lf 16577036300) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777123) (lf 7305649321597894688782) (lf 131407277777123) (lf 131407277777123)) (lf 3244303)) (node (node (lf 1044936279962452104) (lf 9371657643955939688476) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6375989319) (lf 1112516664463523908) (lf 6375989319) (lf 6375989319)) (node (lf 138554371817644) (lf 122058944790596) (lf 138554371817644) (lf 138554371817644)) (lf 3211609)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 4094009357) (lf 9150449837458353291292) (lf 4094009357) (lf 4094009357)) (node (lf 102157552558725185994768402) (lf 630578717441228808) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1144045712696787118) (lf 129757942218856) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 352267) (lf 954848892238331932) (lf 352267) (lf 352267)) (node (lf 1466519) (lf 9297969755648862617644) (lf 1466519) (lf 1466519)) (node (lf 53332555767837) (lf 8781532959386884407304) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 8560280145480326545468) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378253) (lf 963886881576763476) (lf 1946378253) (lf 1946378253)) (node (lf 139101174472891) (lf 8265105231896812109908) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181492323) (lf 8560136003903971360780) (lf 7181492323) (lf 7181492323)) (lf 70927023808609)) (node (node (lf 99517145063587) (lf 8264925054926368129048) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377182341) (lf 16577495108) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835916005) (lf 8560181040999756775438) (lf 136904835916005) (lf 136904835916005)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 7895981169550786134046) (lf 3154468903) (lf 3154468903)) (node (lf 121510330785989) (lf 8190993954647226564616) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056419) (lf 8191345245313766752282) (lf 2056419) (lf 2056419))) (node (node (lf 9961593105863866925062) (lf 878296496611885096) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953526453) (lf 117659287601196) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 8707908112678497615880) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419804) (lf 8781650085962545086532) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990895282651873420) (lf 15033983072) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7084401006900703232156) (lf 139654889193596) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 107598678058756990325784612) (lf 8560280119092047478796) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 141304224751809)) (node (node (lf 8412526040113556504708) (lf 1008916277895102488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 17180917879) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 140747824168986) (lf 7449976939) (lf 7449976939)) (lf 3522871))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 4362444841) (lf 9150359772062875484200) (lf 4362444841) (lf 4362444841)) (node (lf 1108007568553853078) (lf 6936669400828223897608) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852433461) (lf 9445615761434799013924) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893331) (lf 1116999921515298860) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124557991190806554) (lf 8265096203806836424750) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 105785658228184424395685918) (lf 107761535320076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224522429) (lf 8560289170271767347292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999903581552459926) (lf 6346382606463792283672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 891811141637423112) (lf 12819226783) (lf 12819226783)) (node (lf 130307497435301) (lf 107761669537806) (lf 130307497435301) (lf 130307497435301)) (lf 3227913)) (node (node (lf 57727112224777) (lf 126454038577176) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063621130) (lf 135802839924778) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68726792429613) (lf 15972810794) (lf 68726792429613) (lf 68726792429613)) (lf 3227975))) (node (node (node (lf 1188963496369373188) (lf 954846693215076376) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11363716799950966136882) (lf 9150548923247225389096) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 990866690986557448) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 1071964470836232234) (lf 2089207) (lf 2089207))) (node (node (lf 101165338640520) (lf 1035935129162006586) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064438813) (lf 126456722931776) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338141) (lf 8117306059743079727116) (lf 6510338141) (lf 6510338141)) (lf 141304358985967)) (node (node (lf 1297089473536049176) (lf 7895963151853741735960) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1597507) (lf 1071955127001006092) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 846754799298101262) (lf 128108608413863) (lf 128108608413863)) (lf 3162395)) (node (node (lf 90068884532266470469812234) (lf 6862963500321660567580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6375989263) (lf 1153029268759904324) (lf 6375989263) (lf 6375989263)) (node (lf 61030076833839) (lf 140750642741316) (lf 61030076833839) (lf 61030076833839)) (lf 3195229))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 548869) (lf 548869)) (node (lf 3020251149) (lf 95667980976156) (lf 3020251149) (lf 3020251149)) (node (lf 1695887) (lf 1112516664597741638) (lf 1695887) (lf 1695887)) (node (lf 13503584176538449985582) (lf 130855172161606) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 11342520455) (lf 1026927927625547800) (lf 11342520455) (lf 11342520455)) (node (lf 1098981675520925874) (lf 126455112319016) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832853203) (lf 1152996279987814408) (lf 14832853203) (lf 14832853203)) (node (lf 113643749955258445950943288) (lf 999920069864292394) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85232590957988797898440714) (lf 1008911878976176192) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311925) (lf 1008923977697722454) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838173) (lf 846753699786473484) (lf 8657838173) (lf 8657838173)) (lf 140204578824383)) (node (node (lf 11208532131) (lf 7084324427007554584600) (lf 11208532131) (lf 11208532131)) (node (lf 1630403) (lf 12013649934) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394278) (lf 1044913185855193102) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244321))) (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 9371909845535072895004) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 8190984947447971807240) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 140753461313646) (lf 811091) (lf 811091))) (node (node (lf 1206980094170578948) (lf 10470121500) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023591) (lf 8265006130714777223212) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 8707754990291166740488) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816747) (lf 8560181070686570725444) (lf 17114816747) (lf 17114816747))) (node (node (lf 4093878285) (lf 1117009265149542484) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021021) (lf 139652204838996) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 8560172032700990390284) (lf 15504007331) (lf 15504007331)) (lf 70926889394241)) (node (node (lf 95119098552453) (lf 98966247473176) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 14765416540) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 8781695092272004923406) (lf 128108608430249) (lf 128108608430249)) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810447) (lf 13423067166) (lf 61026049810447) (lf 61026049810447)) (node (lf 134154714497220) (lf 90169080578056) (lf 134154714497220) (lf 134154714497220)) (node (lf 1728691) (lf 846766893926006820) (lf 1728691) (lf 1728691))) (node (node (lf 13892968591) (lf 11274838056) (lf 13892968591) (lf 13892968591)) (node (lf 12953526425) (lf 8486529189186280128556) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232471708) (lf 9445804897225986129928) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224768237) (lf 9445804930211334963268) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2080563215) (lf 15436636262) (lf 2080563215) (lf 2080563215)) (node (lf 8523358271) (lf 12013600776) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681093) (lf 8707863078881247084556) (lf 130307497681093) (lf 130307497681093)) (lf 1157564759124213952)) (node (node (lf 11342766215) (lf 7896161310237346398232) (lf 11342766215) (lf 11342766215)) (node (lf 15638012103) (lf 90163376373796) (lf 15638012103) (lf 15638012103)) (node (lf 7449960491) (lf 127554355527716) (lf 7449960491) (lf 7449960491)) (lf 3309885))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 7896071247040891846696) (lf 1466419) (lf 1466419)) (node (lf 6510272537) (lf 8781343808202534502408) (lf 6510272537) (lf 6510272537)) (node (lf 16980549861) (lf 8707863092075386617892) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 9298023803242437673012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862863) (lf 129751768203276) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445872513900345131228) (lf 9445777921807710224476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509813789) (lf 85772107743256) (lf 6509813789) (lf 6509813789)) (node (lf 8657575997) (lf 999897532694511624) (lf 8657575997) (lf 8657575997)) (node (lf 9003056068993060733092) (lf 129751902421006) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195149)) (node (node (lf 128105521160357) (lf 7084261378811794538524) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794243) (lf 990895284127760444) (lf 1794243) (lf 1794243)) (node (lf 1639378441399468076) (lf 122058407919676) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 59926403964965) (lf 7084387479601361141788) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040845519) (lf 1044956071842349148) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 129757136912476) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11342651529) (lf 1116999920173121560) (lf 11342651529) (lf 11342651529)) (node (lf 1515699) (lf 900815594528817196) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 8560136001704948105224) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284712) (lf 1071978764487606314) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120407194837147) (lf 12886040640) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570810925) (lf 15034024032) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321437) (lf 1044912086343565324) (lf 15101321437) (lf 15101321437)) (lf 9445881521099733975230)) (node (node (lf 29140078370853) (lf 8264916047727113371672) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459221260487139394) (lf 1153019920428040206) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 8560136005003482988558) (lf 1908841) (lf 1908841)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 126454307012636) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241820755) (lf 78074452492296) (lf 6241820755) (lf 6241820755)) (node (lf 2007267) (lf 8560136011600552755226) (lf 2007267) (lf 2007267))) (node (node (lf 10537246853) (lf 783713205909569566) (lf 10537246853) (lf 10537246853)) (node (lf 3825639465) (lf 9371810775139363586092) (lf 3825639465) (lf 3825639465)) (node (lf 123709890977949) (lf 8707854069482969071624) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 8191345268403510935620) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186381) (lf 1026938375871692886) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557073053) (lf 138553498501216) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930430971973) (lf 8117459182130410602508) (lf 59930430971973) (lf 59930430971973)) (lf 141304359002361)) (node (node (lf 99517413499013) (lf 7822284261949826400280) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 15570722920) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835670185) (lf 107762474844186) (lf 136904835670185) (lf 136904835670185)) (lf 3391797))) (node (node (node (lf 882795696314450053) (lf 3449251) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 130854635823270) (lf 136350046027806) (lf 130854635823270) (lf 130854635823270)) (node (lf 6376054855) (lf 108860778528776) (lf 6376054855) (lf 6376054855)) (node (lf 8121131109) (lf 7231970443788607258660) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171593) (lf 864785695783780396) (lf 1171593) (lf 1171593)) (node (lf 16711622809) (lf 139649520484396) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701855) (lf 7231763265011608305676) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 9445723866517553774662) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 87421577519247) (lf 16644137080) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 806229004821676040) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132933) (lf 9445777877827245113356) (lf 130307766132933) (lf 130307766132933)) (lf 3227907)) (node (node (lf 11745419399) (lf 9150539907251877609496) (lf 11745419399) (lf 11745419399)) (node (lf 13490495625) (lf 990882084149420068) (lf 13490495625) (lf 13490495625)) (node (lf 15906726115) (lf 12616957994) (lf 15906726115) (lf 15906726115)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 711652313336627224) (lf 11208351879) (lf 11208351879)) (node (lf 417811) (lf 9371810772940340330536) (lf 417811) (lf 417811)) (node (lf 8120868889) (lf 8117306057544056471560) (lf 8120868889) (lf 8120868889)) (node (lf 16443547829) (lf 990895278289027114) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 963877534721294388) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 13423296570) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194702) (lf 7305604284502109274124) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9335178535360133824700) (lf 8707908159957497610334) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362313753) (lf 7822131139562495524888) (lf 4362313753) (lf 4362313753)) (node (lf 141300197728441) (lf 1153019920025387016) (lf 141300197728441) (lf 141300197728441)) (node (lf 61029942616135) (lf 738668407033200654) (lf 61029942616135) (lf 61029942616135)) (lf 3326221)) (node (node (lf 1044936279962468516) (lf 8264852999531353325596) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925259) (lf 999906881429028932) (lf 1925259) (lf 1925259)) (node (lf 139104127590573) (lf 140750105870396) (lf 139104127590573) (lf 139104127590573)) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 4094009381) (lf 7896071240443822080028) (lf 4094009381) (lf 4094009381)) (node (lf 1843401) (lf 76974940848136) (lf 1843401) (lf 1843401)) (node (lf 1144045712696983758) (lf 129757271130206) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 106507) (lf 864776899690758172) (lf 106507) (lf 106507)) (node (lf 2023609) (lf 9150368781461153497132) (lf 2023609) (lf 2023609)) (node (lf 9224371956933029675162) (lf 8191237149027105013768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 8560172059089269456956) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 1638595) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187765) (lf 16644636792) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589668572) (lf 7231970430594467725324) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841401)) (node (node (lf 88253503491431971867082756) (lf 7084333434206809341976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377215173) (lf 12616958003) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738601) (lf 8781532962685419290638) (lf 66527500738601) (lf 66527500738601)) (lf 3457321))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 129754989961356) (lf 7084306415907579953182) (lf 129754989961356) (lf 129754989961356)) (node (lf 7852499029) (lf 7231763262812585050120) (lf 7852499029) (lf 7852499029)) (node (lf 2023651) (lf 8560172040397571784730) (lf 2023651) (lf 2023651))) (node (node (lf 1171471) (lf 1008893187278503966) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 8265096202707324796972) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218709) (lf 8707863076682223829000) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492573) (lf 9445723865418042146884) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 103364630364300) (lf 1117010368419266646) (lf 103364630364300) (lf 103364630364300)) (node (lf 139100905971885) (lf 136354877866086) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162274341) (lf 8781541968785162420236) (lf 59930162274341) (lf 59930162274341)) (lf 141304358969537)) (node (node (lf 8412526040113757855906) (lf 9298023787849274884120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489772093634) (lf 16577839214) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129196200) (lf 127553684439066) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 3154485289) (lf 8264916056523206393896) (lf 3154485289) (lf 3154485289)) (node (lf 1108007568553951430) (lf 129751499767816) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566517) (lf 8191237164420267802660) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 1008913530458210348) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 954873083842953262) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 90169349013516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719037) (lf 8707908146763358076998) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122608365592719) (lf 17047249022) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 74770213584904) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 90169483231246) (lf 128108474179749) (lf 128108474179749)) (lf 3383707)) (node (node (lf 1384489) (lf 123155503644696) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 1153057305299779620) (lf 745551) (lf 745551)) (node (lf 1126030764565946594) (lf 14898937898) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 878300893584719896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466515) (lf 116559507521576) (lf 1466515) (lf 1466515)) (node (lf 1549304248285167640) (lf 846751500763217928) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 974951) (lf 999906875724562474) (lf 974951) (lf 974951))) (node (node (lf 10268885128) (lf 1135014320561684532) (lf 10268885128) (lf 10268885128)) (node (lf 33539064504365) (lf 116561118134336) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918370892693662) (lf 738667307521572876) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023726655)) (node (node (lf 1297071879068287000) (lf 7084306412609045069848) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 140750441922748) (lf 882803942651101196) (lf 140750441922748) (lf 140750441922748)) (node (lf 128108608643271) (lf 8117306060842591354894) (lf 128108608643271) (lf 128108608643271)) (lf 3260687)) (node (node (lf 90067113590792198824411146) (lf 7084306414808068325404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1062957276212330564) (lf 7449731143) (lf 7449731143)) (node (lf 1135037413930598572) (lf 127556503011396) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3227993)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 7315365933) (lf 13423050780) (lf 7315365933) (lf 7315365933)) (node (lf 14430150867) (lf 6936606350433440595976) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712428351662) (lf 130857453863016) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1155211) (lf 954870333855924252) (lf 1155211) (lf 1155211)) (node (lf 1564839) (lf 7084387488397454164012) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 9445615746041636225032) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114833147) (lf 8781641074365243818044) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878299) (lf 1008922874092453972) (lf 4093878299) (lf 4093878299)) (node (lf 103916399665325) (lf 9150548947436481200212) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 8781496932788888633356) (lf 15504023779) (lf 15504023779)) (lf 70927023808577)) (node (node (lf 125905424130211) (lf 95667712540696) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276696404162) (lf 13288128563) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608659657) (lf 8560280120191559106574) (lf 128108608659657) (lf 128108608659657)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 8264916051025648255006) (lf 4228243499) (lf 4228243499)) (node (lf 134705007206597) (lf 8559928836122088685576) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056403) (lf 8560280126788628873242) (lf 2056403) (lf 2056403))) (node (node (lf 9961593105864873598986) (lf 878300894658461736) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416622761) (lf 9371909854331165917228) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520916) (lf 8781695088973470040072) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658419772) (lf 8707908145663846449220) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120958896808076) (lf 1117015862219309152) (lf 120958896808076) (lf 120958896808076)) (node (lf 9298023808194401697964) (lf 135802302988339) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 107598678076773038304034852) (lf 8707854071681992327180) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 141304224555201)) (node (node (lf 8412526040113757855876) (lf 13423018008) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 738675004706947098) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742819) (lf 107763145932836) (lf 7315742819) (lf 7315742819)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3539325) (lf 4764852231) (lf 4764852231)) (node (lf 1369129474180087848) (lf 8264925063722461151272) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6510272597) (lf 7305604282303086018568) (lf 6510272597) (lf 6510272597)) (node (lf 16980582645) (lf 8117459195324550135844) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671562903) (lf 1135014320024813612) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 123156980039726) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 108861046964236) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527069) (lf 8707863122861712195676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581552459918) (lf 6420169582758764707864) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325167) (lf 1112497968739041288) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 108861181181966) (lf 134705543946405) (lf 134705543946405)) (lf 3260681)) (node (node (lf 3825541129) (lf 136349643374616) (lf 3825541129) (lf 3825541129)) (node (lf 1695939) (lf 120952453488682) (lf 1695939) (lf 1695939)) (node (lf 1639378441399517284) (lf 17180917802) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260743))) (node (node (node (lf 1188972292462395396) (lf 954870333587488792) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11363716797751741530148) (lf 8412724196293774934056) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376104027) (lf 999873890375516168) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 1153029265336860714) (lf 2023655) (lf 2023655))) (node (node (lf 12349284488) (lf 13087752250) (lf 12349284488) (lf 12349284488)) (node (lf 68723570860077) (lf 136352327729216) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329693) (lf 8191093036038052151308) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985951)) (node (node (lf 1297089473536032792) (lf 8264898033328603856920) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 565315) (lf 1112519959240359948) (lf 565315) (lf 565315)) (node (lf 131407143526599) (lf 882783596853936142) (lf 131407143526599) (lf 131407143526599)) (lf 3195163)) (node (node (lf 90068884532267569981440010) (lf 7084324429206577840156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731087) (lf 1153057307447263300) (lf 7449731087) (lf 7449731087)) (node (lf 69826438291503) (lf 120959567364166) (lf 69826438291503) (lf 69826438291503)) (lf 3244381))))))
set_option maxRecDepth 524288 in
private def p29292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9cc17348b789de0d7445b50438f1205da820c293049d40fe1b28262a07b03346b4481f909e207a3d5c7c90f5540ee20f8648a0730784792483f907e18aa81bc0250371285e2348a16a06b00fc2978750a0671424252503186d640be20b8af4a05b0784815c0f301013fe60a2850301e605e23aec7471ff21872041c8470eba02060418001010140a61e68418a04f10d47d250259e060b1c811c2a106e14086132901f8eba211c3d34fab9e7e14bc7d54fa3870a3e8c25f501d887e10f4807501b8a062a9a80cc0df1e05405e3b5878902fd3e8e21f843d202126a63408fa288b713bc34080e908b5268e4d182fb13511fce42787f2a02b071412750138f9e1e12172c27305c91df63be88530f051e363e4878ca023403c1f84fa18d023e82807c5d50ba61922806c36502f5402e15e83709efb12147f48f7d09e9402601783f0a00f1c2427a50058e021872801c6a505c940061c586489fff140c079817e8f8721543e14ffd858e0dc227fc4ff094d3fee7a188249ff308ec1b182628f8b20d43e24ff7843e087469a476f8f921dba7fac6fd0c391e2641a87889fe71e9413147998f32214c3d14ff190aa1ff27f7c81f109e219a7f6c68108b53fae24284f49fd31214380851109e93f9e33486e89fcb00dc0544fe387b23f6a7f0c6810cfa13e27efc6810cfa13ba322c29b0c8a161a411c82307253f7601b807e8f0320d43c046d7808e0252365c6cb0dae19227edcfd501513f6635d8227025a178c78580aa9faf09dc13a80329fab3c2c2f14fd383b2065a7e8c36f05553d2601b81e11e913f3e2bc83c307751ea640787a8805300a400d80b49f9b3c2c2f0482b901e20aa27bc2cb01f913ce27b83e109e53f2e1f183eb09e13f2607384589edf19f41ad8f6e8e1f19f43874fc7864a1a94374494f859a07ca171c27305c5243e487894e9f8b060c78447718ee2214c3ac47ef8fde0f72171c35905c51a4e33d8692889719ec2254fc38ed23f0603f8fbf908e1d7234bc67b0d2d3ef63b9882790aa209a790c67b1e413eee1678f209eff0f9420c809f0142024406948b781d20562437c86f120e22dc441486f9efe21bc43c4f7f82ea3dfa7dcc0df01f10b6e13582da90c70a54148815890c3218c4304fb7837608d27dac67b059a1a427d9c483029a040a7d8c2a106f13ebe7cd80a89f5b1dcc3e7c8550f9d3eae7ac83929f53198c7b34fa79e1e1d927d2c37f1f3b00fc7ce80a6889716bc2254fa381d23e8620f845a9f3f0dfc0548f9d87223e6e3b787c90fad3e6615281589f2f1f7442387748f7f218c3df486f82da21ba45bc16902ea22da7cac1251b5d3e4e0e485889f23337408e8dae9f1f04746dd4f8d8a8219227c5c15f04f93db633d8f6c9f1318fc3754f8786be186a3d9c66b05111d563aa87b284fb09a413e4f858cfa1a7c3854f838146027c7c18ce3023a36d27c1c0a30142052c0a28d5492a709c419682bd0cd60a1a487c9530e4a243a3cbc83b0f2d2136427884c9f03199c3754f7f82d622c2145c27105153df634f86e89ef709c415e828682bf1ebc425415b82b60a840af4f798ece3dde42a87849eeb0d541bc4821907620827b9c67b0cc23dc41498690907b19ec33282c30d211d5e3ab883d0c553dc628f85888f5f216c3d74f6f8d561c3a3dac7570f6a0a3240dc86310353db632f86909ed719bc14440ed81da0aaa7b4c2730cfa1aac324428584e20a12144c2710511094e34f870c84a3094414f82529317264c235898a83ab061c0ea4f67883e111a378c48b02251bb6378862d0dd93d9613986a505d13d8e34080e3083e11627b0c67b0cc227527afc27305c529f633d8f5e94d719a43774a678cf629f2532c67f039a149c2c3456b94d6299c2308a648acb18b431f844486f71594317856a81ff10d46b040f781fe0a5407b437786f60a441bb4f5f859a198c34a4b3995fe2ce438d8b3a9ebb19b42b04f5b8e720d5438748238faa16643a9c75310453d6641487d1908e1f427abc29f06e53d5616486968feb1f3c42a87f49ea7012c1d143bb870e0eea7a7c67b08970b3434b4443888618c422549d98e02144c30e83eb09dd07d60e4858a83e307c414981f493ab0b3434a49cf9e9e273c4ea845f13b13d46167869694fb0b3c34a4a799ea229f4541845f14f13d467a88a7b08c229d27a8c46508d629ca7a7c9c713a211844e449c788ca11ac4e34f4d83a2147c2c34f4b8cc21a3a7a4c0a91e8f09847a2c76710aa1e920fcc09d03f13d0e42987989e830dfc297803b07251d4605487690ea21f441c94f3f8a5e178279ec76b1e7720d44004f3986fe14dc02083928f3f1d4c3cf4f378b9a0fc279ac7d50f27203c3c94f33891a1922798c5cd0be51e6e42a879a9e5f017c796c24501793cae05e8f0d9e1a1e6a794c49107e13c2601e8f090153025c0544f2780820764792c05900fd3c8e2e3824303f13c8632f8692817b026405e4f1f859a07b278ec85b107d1f6642987d89e37170c2f04f198f32214c3b24f1780be02f278ac09d017a0f640fc4f138eca3c4642987709e1f214c3be4f0d90aa1dca785c82b101e1db2784c1990ed21e4642387909e0f19fc0e482aa9e0b104c06441ad833e06b40194f03858e03f2780c67d0c263bfe0e8858c966f2cdc2c98a889dfb07242c34efb816608e277cc0e308b13bde0cd81a70065) (ReplayFast.packedGroup 6 0x44863ee87fea23f113c1d5509d8b8e060c84e511d812e081c2e38fe50ede1fba88dd06b0c9217441f851198542094a2a2c0a1082617342a88544a22f14ac1c951158fca2022889c38507e14446851877100f5443e1618692a1ff157482d4fdda1fe3f72886c2c3050d442e1d68f971e2d15162a29104a21317a41f8510789261922882c5f120bf1b7c366906b20be1922881c3571075440683180a6a1ff418c7f250fd8ece02b287dc00d075943e636c85f09a0f1db43b2879f1e22341a87bc00d017943d601e8183015a3c6433c50f3a1d243c63b98767015543be3898746a1db01342ae83a49f1b15347c650eb8a3e161a3f4c539102e1fa2874c2411e2d439e39786ea90430f8c2f9428d90420a32872cf1903f1438e03682aaa1c3107c22c50a387fe428a86fc481020d42d623f90b4a1bb1dbc05350db8eca029a86cc53307250b9e1ab82e6a1af135c86ac80d0fbd434e33486eaa1a31f643ac50cf807643363e89096a197108c06d50c9848202e2863c7d10721431638084eea18708ec0fc50c19e2202ea85fc7810eee02ea85ec42d072142ee35985e4a173060c0fc50b78af20eda85ac4fd09493ca62078f28a16719b42b150b1885a0e92857c06b006542b635b85e2a15709048558773017942ae3cd80990b8609043f2801303f142a63ac87d907553cae1208f2b1fd1429685281f8a14f1fec25250a58f421fba851c0531e5942861f586168a8b06242a2509f886a0e5284ec24703f1426e20680710476032284cc03f212f10d41c8509587b6129a849c54b0abe1922848cf0f0902040c00887b8a11f15bc1d6508d875a422e30287e1906e1f82844c05300f9421e01b80a6a06b00fc1c85027889e3c8a803c053017540161108fe4a007102c1dc45458a8a15d42944ff5881a01c40644fe98b8609040fd4fcf8d560d6c1724843848a3c5a0a6c14d10863ece00580ba9f4b16f412286069f3b15e41dd4f7d80e220d2791c05f0755341e05e800d03f1207640e88150d81208e1bf882293b3103c7be49c7812e3e72435c21f1a0d216e04b902690b30dfc81a4855812e3e92429c40f13b11d461bf8750909f17547fa4847881e4012422c40f200d210e04d8fb2908319c4223468788e2271a0fbc09d03ed07f604e81fc8ae719dc2b945718cee15c21c8c37f072107fe04e81fe83f702740fd4679813a3c8a1cac37f07290e3e1bf838e87270dfc1c942dd84d60b72228c67908a119ce33986868df719d437d46f98cea1be2084c09b0211040604d8100820f026c0834105813604121d4c38107510ebe1c083ae875b0e041d6483f8b222c5a081c09b020502fe04c80be84f709a413d427f84d209fa05cc099017102ee04c80ba87570e041d540a7812e029a055c097015502b604b80ac907709cc801483588163f3a3f5c40f1fd11f2642787ea8f6f213c3db47a18f921e823cac7c90f291dee3e4877a8fcb21543f2478f90aa1e3a40bc83b102d20be42d883e902b216c42c480f90b620523e0c85b0f81201e407886a8f8f203c3e347f9906a1fe200ac84700291fde42387f68fbb211c3ee441d90a610723dcc8530f711d36429874c8fe3214c41747ed90a6201a315c8450c551fae420862a8fd3210c315441d8fe210721eec7eb07b91f9e3f483dc8fcb1f9c1ee47bb8fda0f723dcc7e507b90a363dd828c8f6f1ee4146474f8f6e0a3200ac74f00291d363a68014a10b028c050815a9e2f0fe404c8f16a0ff011c1d14fbb8cf63eea7c9c67f1f253f262138fc884a719f41294f738b3a3dca7b8c67f1ee13d6e33e8f5a8de3028c3784f518cf63d427a5c67b1e953d5633d8f5493ab19ec4ea4f4d8cfe3d320fac67f03e9045605181148223028c08841178146045a08cc0a302310efe1c383be876f0e1c1db4f0581423c12064c0a101911c2e33e870a85d709cc17542e984e60ba2389c67d0e251c3633e870c8227028c089442b871210aa05ac09f01691a5633d86948d2319ec348468f8cf61a3a388c67d0e21036e13b80da850f09c414345898cfe162277fc67f1dfd163633f858c8b0b19fc2c24efd8cfe3bf22c3c67f0b0d162e33f858a877b0e1c1de43b9870e0ee2294c38b0a510e7e1c2839e874b0e141d243a3870a0e8a0c5c27503153be63408ef888af1a0422b44598d02116222ec68108b93d861c2907e8c8b18ec32245ab8b563d827a9c3851ea5420e21684c0901b20d440650818f9e1d6a83fc04d087e157c1d2507d88160fc2835c48920d520de4078836a0f7150c2a98648a0f31bd43034751807e089429b875080cf019c03482aaa0ef16f430350759eb217823b1c7c90ec541ce33386e8a0e31aec2534fdd80b23f72837c0f30a1205fa78ec059209506fe146862b1e3a1eda0dbc1bf003a06da836c421092d053e0a782aaa0d7121c32447cb807e1d423dec28d0f961ef23bfc8550efd3dde16283708ffb129c0bf8f770ff941a62dc85b70a3e1632833c237037d0e861c283a09a0f0884683506583c20202831c75b0ecf21543b35061835207c282fc38907e141761b58dee9ce708841038e72a0b70e1402683a2a0b300dc81c4d078412341a400c801106a1f4a82bc48509814156354870ea0a700dc0f080a91e8a0992828c291049d413e7a28262a09b1d9c42a875b209703cc03e5049819a33a2823cfed09e5411628584a685cf)) (q (ReplayFast.packedGroup 6 0x49e60718feca4ef0a8414880fca4eb10541dc5009a012045a8adc01722b5479601681ba9543113454fc3f91e452a760418768953312dc33486e693ff04d405a49fd9fda479422c49fb88b21a1a0c3c18707ce0fb4022806900650c368498309809a0e9217ec309061a0bf457047bb8f760be44fd82ef13fd0be63dd82f305f22a6a3ddc9fd15320c1454f42f585ea2ab454e82ef15410bd617a8a9f05f62a6a17ac2f5060e2a62070c09d0f75037607080dd006549ce01d807ca4e300fc054526f83b62a120a6cf0f1e220ff40a6526d83b6076462a526b8a8241aa934d0811e493e7601f8f9ca4cf039c01952658afe0efa588c67105112c3636a866d098d2c1e02980b8937b2c1c58689bd08ca2702586c46908ce2c42583cb07137611c45865263851e1a52578c31105f22bc2930cdc91bf244cc673525f99ca37dc92ec2211f3d46ae32891aa90bf1d5442f4a2f8b2a28ba3dfc7bf10ad3e7e01f8f9ea4b70fac1f092598cfe19f430b4b2b80a601fa591c07307752c7e1f383ed053a01dc7eb4b1d87d60f8439b8616939f098c8f78f168d0f273c3438b1d08ce118c5914b1d963e11b4595468788de1a1c2348b1c80cf019c04a525794e22c4c2cb8b16a4ab101420c52538442178a928c14109e146fe8df876a9f673ecc081524f824a1204081524d9e7a1292925c05f0759492608e82210155491e01f92109fab3f54056517787ea113c8bb5245872220042525243840e07da920c76d0ef202a400080baa47f170c0fe523d80b20eaa91dc125247300fc053483b802e008c2458131022e1bc405a84c306b20c9441d46f98b5e2752351c4910229072e0198fd703960aaa350c6a10d460fc21a5c34b0df148de00b8025037948d612181fa87970f2c0358f14a46700f429891f68f970dfc3e552318d321be2917c62d0c62138c22c82a10e1d48b62e685f4a4571a7c38744ff88fe13fa914c485081e0fc2913c001014d48061c09200a44b0d84389522387c63f2c27783610e1948862e685f0a29317348a483f08f631e5c3d8521f890a47e290ec3eb0be5486e24584c0a4331b643a5521787d6130290ac5112189484e01b92118252029a907c48b022d431620790c4a18343043ac520d87ba3cec251520b8cf616ca894c5f90be61a848945195a16a11fc8ca520987d617c2903c6430bad48162e885cf240710fc21e86488f2b083c2e185310bc247ec3ca882ca403423c2de87e69f8b08347e251ff83ba083478451fd8db212fa8fdc183033147e620884f0a3ef17848facf0b015147ce24087e4a3e3059413151ef9e221e8a8f6c3870a46147c01983bd077610247e451eb8a22130a8f4c2411e223d0c796800d2361479e2048f62a36b0e1c8da51e588120eea7d5c37f1f55478e78891c2a3c312440b051df8076425a795c20907f23caa8eec5cd0c39476e3bd87ee9f5b00ec1fc90071f5a0e4a8aac66f22a947660cc91d7801a01fa793c03b1e4d45a611d9168a35b10d48d651d58f7247028e9c0392151474622784d69e6b3cd40cc517b841245ea8e7c03b239b10d48198801072146ee3b1807e9e4f46ec79351cb8a3e19228e4c48f091a465a3ddc5c30412178441587baa38f010429b8394a38b170c3dc51c380be0fe405d47e78fba1f9a8e0c7fb206546fe79d9032a37b40cc3fd87ff1e1e1f440818003072146ee3ad85370f9e0e4a8dcc77b229945560d88284a27703cc8aa43d187a244ea8dbc4d7089a0ee28dac40b202146ce12280bea363170c10481f8a35f170c0fc5143822e450c08951ada35a0e42796c3ff1e5946b640090b4a3570acc33951a9854a093a355c4c3098219a4350864886b71aac1ad870ca34f122c0b08359022d469640a86bea347086c8bf51a18ff21f7a8cfc41f088946762b285d6a33701d42c383b6a333125424991978a8e156432451959e760f728c9c773104e45fa8c8d0b5229a1dec402518f906e1de28c6c45f075511862308982a3170fe48c4c143200d45560299154a06710d48195187839a149c0c551858a6e45fa8c1c76f01594606074845ca2ff16f42f047f587221fd423a50a7890245942808f0f214d45f63338562a2f7170c79f517987f61ee28bbc11d0906051426b880910161dfc3ee810300160eaa8bad12f015945ce1ab82e4938f04a44e35171801a19e28b7c46302f145b62138fec94af096c52b5087a10e3c72854cf1d00b20fd422790a8a2d7121425f50878eb61d9c8435169828203228b3c29102b945960a284830205458e2e381f8a2c301b403782aaa11f0fdc847414f82a2053a8afd12b07e14576029904ca17f12040a190bf0205271e1c089c6a2b700940dd5159a0c63c728abcf0d017d41f61c3907ca2ab052c281914d22a705e48a8c7890eed453e3ac8f11229b0ff40a580baa2970d641725149871644128a3c05f07f2050c08e914581763c4c0534f298b9a028c794514386b220ea844c0f32111450601f852f1f3b44bc0534f1588163e7216bc24103063c520dfc2d705b206fa89fc22d009202d283ec5cd20f944f610c80a8a21f1994887513b8a9e41fa896d12d1e2d44e62279134a26f113c584c56f1611271e21a89c6a26b0fdc2b783a8a26700fc10c8533226302a4897cf9b072544b63b98767015144ae2e891298b9e1922893c66f0515449636c85f4a2470eb411d856d0c35) (ReplayFast.packedGroup 6 0x18620afd31902be46aa88fc3f5223d4c7e07180f88c2b184430a83f0a63b1a7436042b98c9e165c15c8672a637198c37c53198ca209ea98bc2bd262b19ac14253138e7a0b2479053118cbe1a3a987c69d05b51c461af8710a61b1c6c37dc6990df54c2e1ab82eaa6130d5c30e41fb9e863c3c0fd81f707b6003c0834815902a212a8abc3ff22ae4272965c3ff25954ae624092b91f4e02aa983c329046d4c162958f9ca1fb00dc87e4f15878e3c52981c66526051ede02d805d0f6d21be842886ea6070b0c34a530185861994142512387f2448a3e2c7c50ed53dee3388f7aa5ff3efc03d52fd8dca17d297dc215015943ce10390f2a5f30e1c1c49278a5df03ac1d98fa08fc71cbc790477b8fc61dec9774f4584ca3d1405552f79f2e423a05dc0bb09ad20463bd8810a5eb0cbc1bb52f3817e47bc13151d188fe4742978c12901554bbe8748e7aa5db098415a8262a5d704d496b52e9826202d2973c1830cf144f601e913ca5cb1b8c32452df890a100c96f52e380e200ca970c28103ce06d296fc50f09e94b76851824525b747bc13052d780924b5a96cc365025641ba96bc229016948d62e39234a5ab3efc81552d3854a07b2968c18b00654b2e96580bca59f017c84752cd87d200ca860d0c100f940de00b9036a5971de441b8606a593009453283baa58f0fdc1d6508b87ee422c1d652c58c0a1e863d08838a58710041e4806b07754b0628f8584a1a3440403d40bb90221dec05d4f2580b23c94868908ea57f3d1c05552bd8256403295dc0711e294ae609281029e7b3cf405552b7848202f295ac55b0a921922959c40107a94ac60e085190ae54026051849505c24022791c3f91e454abe1e3841909c642da956c207015149462a8822d1e61448e02f8f110fb2448c05e51b9a04e017c8dc87e2a36f12040908102a10f049c056504987820e7a7f1c47f0fda3c44280914d029601448db4f238fb23c4402f8f230176113492843ad80b20eb21f9c1d900fd010e02183f320923f8c62c83cf0832143c8434fe380863f8c2878e1920920fd470383c1254f03cc03c92a581ee26fa81ec22101513f8e82483f31fc633a420c83c120793f8e82483f3006e3f8c05387691f7e10641e08f1d1c0d4a7e1b5927e9fc7010c08d811d024e36ec6f6848b09861acc3728e231bba08547f15049808637ec8248e0707ea3864242850f253e33a401f92a518b20164825875b0ece1f3c05383912107046c84152a5a092381c1fc80cf1ad14a7e824903d9c0e0fe481e50499bf6010c9528c59007603cc94f8ce92092387c0f080810eb61d7c3e787891e8243647118dcb227e033408d8135026235a46f68dbb06ca050c0bb5049878e010c1f98419019a143c824529fa54a31640798dfb01ee4a7c1e389bea53f03cc70f803b03c202043ad8767253e02a2952c0cf07920fcc0218d6907fa38642878418a10f033c824ce1907fa35a2021ce110086381c1fc8d69019e033462c8ce91f9b00dc09490868087010c70c83fd1ad2033c0218e1907fa35a47e69048a547107c86ec0e908b13f367e68c591c2200dc09490dd085a010c70c90b51c213f360218e191f9a384294dc5510bf13f3662c83fd1ad23f34711929b18b201c41f983c121fe0e7c1dd8dcb0a8e153c70f85871dfa0774152829301f6466e07989789f9b4a8c01a83d9233637ec1e0839f009601342958ce91b9608940948fcd0159466e1fe919b1ad14a8e1fe8d690a0e4a6e6fd919ba09210d401b83910fa63cec4e5c1292169141e1e083a0808738442838e232336010c4e58ce925364a8c1d08dfaa54710d492e529b878237ec21a929a9397010c71180d118b2272c1e383c11c3e37ec7a08435254d272e1d08dfb086a4a8a021ce23254a13ec2898e270d6e4ab467480430096012462c80f71bf6372c07984350a6e4a8c4e583c706f54ab601a83d7255704a4954c4a721bb437440252a5a54a10d46fd83c125514a9671192ab0086012c02492a5078e4a8a952ce231b9637ec8e387d30ff24a9470f52ab99d24aac6e5804d1bf64a6e94d8f9ea557063495483c90782013a954c3f30831466e2838e231c220fcc1ec842d08860f0495483b908a6111433683a31ea600d40268ce91b9608948cd92332052387a8cdc4fb23354aa622183c10aca141c7118e1107e601ac62c84190a2603dc7138a9901e62ed635b89c28a0f2ed46fd8ddd1c22110c21a850707920f1c62c8e1f00760e44953c7d30ff24a9662c80f70a1203cc4e4847b0a261a147134507886a0fcc5db8e270a0e4a8c0688ce9007e081c8cd52a398b203dc07989b8a49b0364215519b87ae04a49264bb78a2610625dacddd1c220fcc5da8bb7078243fc6e5841909f64a8c2a7919aa5470f5c7a983a3073e33a401a842d02520834926d24d0159466e1c38547239215648cd8453225611141f880190741466e8cd9274a54319a4222529f840e37724c8c0f313214a767d380a6a53708546ee52998db617e294bc4850a2247f294ac12925274934055521b8262486a948c08f09ed4a3e0a98118a51b1bd4300528b840a39ea509c2d514254a2607b8686a50f024407b5261a4c23872942c04b07492b0e1fb83aa956f2b0c2378ab6a50700ec8445281816608da93fc50d02fd0dd61aa8374a4fb047491c527b80e210341dc50b7881642da1bac2c706e9))) (q (q (ReplayFast.packedGroup 6 0x3fec8d8435786ae093a0fdc20503f52f3e2e38bcea137098c0a0909a805b00b40da5163823e40325a6c40d1699445e4158f1aa13f3f240194f1b84123c6a252c48109493f4e3c98fa79f7e4cd25f2cbe50bcd129609084a497d3086c2e18be89f370dac282817a83ab053c06281d497d32fa45e94f198af607525f4cffb2171135e0a2848309ad2f961328bdf904e1e920fdc365023e0b5413181fb0f452f66098811589160452133c09b04cd2f4e29b821b0bc12f4635583f0979f090c3024bc786a60dc25e1c36b04c92f06371906a977f019403883d4973f04740948db2972f09c413a81bc9727029c08b80d922552e162408125094d2d960a98f0516b7008c08c4b5187d617d25a6c67f0d0201c41df4b3f824e37923e2c0ad1f360e423dcc435174d1d360c18f348bef19fc1df43d98306458a137c5f107d612fa136c3f72479099e24187b883ef11fc2e391788213016484741078906051408240a784ee09cc08b4015a572101c0538015040209bc135826d007e0dfc04b80a90eda1d943b4879f0f8e3c3c3a687d100a2041c5cf81f71e320f6c11d80c9028204241ec9117080e028491d8267167e2f0c5f4848b22910f661358107173e0f6c00a8201007e02a43b28f0f04de0dfc04b826d0e9a0144203876d0f3e07dc11d80c902820424067879304560f645a68fd3177d0f6605386e5020e2e7c2dd8b930be1041e00a8201007e02a43b687930bee080411587c4814f00fc00a820101521da43e8876d0f8e029c5f280cf23be48ec5ad40a7807e0dfc04b826d04de005410080a90eca1d34028876b0f121fb43b6879f0f26101c135822b170a3e9c3e28b9f0cf207dc1ec83db0b7608ec06780c90282029c0a981071fa62d32053c23b16a23f4c5e98bd10a02029c30e4b5182522d445b293570a02096c0bd47c5819e1f125c2c015040200fc054876d0f262f3c7e9937e96af10d47cf47c5978e3f4c5ab45f78bee2f62053c6f309b5005600a80a7170917de01f87c4820f2f3c7d38bbe814f2f049bc909f1782101c050803f172e029c3b687c7247600fc05387651e1e09bc133826b167e2f7c2fb86cd0dbe40041f8847d0916041c5e14b979782049c5cb509f978200fc5f2936b014e1da43e8909f007e029c3b687c7247617cc5efc5bb173e2f625e0cbdf0a564dec7ce8b9317822e7c2dd92fc978304745e04b938a561b9401f9353085a0e543eb876f17254dee9be8bdf97be1b942fc4bdf807e4dec3b487d1072210d45ef8b9f0b7617ca9bfc0cf16c1441e24a9106a6f314ac01f83930fae1dbc9bc537d8a5600fc897937b807e4ab49238bdea6f34de40544b9f84d609b401f8207173e4ab29bcc21d040e2f625f2c03f17ca1f1610e923b0f8a02a223dc68508f50a1e3358286a6ef007c01881b4a6eb19bc14253738c5a18f42b353718d0203a4155433f867e04341a2536f8db648aa905c67f24154db619681b6a6d7049c0948be4a0f30fec83c53698cce159a986c1291f394ae600a8b84a55f1acc2fc4f3580823cd2919c401255d47b631b91eca17f048485f50918136424216bc20305ad455e1239156a373049495c42fd87f246e217cc2fd05f1089611292329e57017c79550a78242429a87ac20721e9436601d904a9fb3025c7ec4fd380723f4a0afc2b302bd409e1fc9026a10f00dc8434b1f85362c7a20ec03921b10e0e1c1841c9fd308247f44347868e4c32925c3f924954ac62c992b0a6cf100c5db52658816499283ad0750725055e208815706be03227bdc32b1ef54c5e1969316a6c7012c1d04b1185822c427e4c6811f91490e1f185f49e3309ac13685c703f92eae14381b690bb1e5c42e4ba5870e0fc25cfcf1903f92ba61b58262802b4d8c5d29243168a00545cf83c908022ba2577c35104a92ba613582690832143c28a8bab1772052c1b58a47205e2bbc5748359057a0de29b2c6e526a52e4e9568b92802b00fc1bf809904de09b402f8014a4870dfc01f809904de09b40298015802a1e749215363a1321f543cf9243a4862e4a9b0c47f09ad4d5609491bfa37e491a84fc52b213d48ee10e9354a1bf19bc2b04fa7824a48ec7d3826f04d6437a7c3cf870c2d4d7e28f85a11df9490e135826d0482490a841d035210648e29aec04b01694d6e1e2907ea6b30f3c83f4fd384da09a47e9535784da09a401e8196a6ab09ac134812706ca0c4a939c05924e5461610d9184a6a7122c09984c4a5ef140c22783f509ad3cbe02f83f925ee3cba9a8c55103714d3e3178661269b16342da534b88020ee29a4c7910f394d1e21a90b4a68b12b41f850cfa19e1da29a1c42d1f3d1a0e23c81d70d0616e28a6c05322994d0623f84a690b704a442d51ff830614cc8ff46c18eae215c360533f84422162800c38920014b5696a8768a67b1f5c99dc7631e39453e029914f209546ee0f091bb1e814ce611685f6a66f198c347533580f600340cc5011870a10f42559010a0c70f342abc55720b5416601b905920c640f2999c38108fe0fd43dc533180b2447a997c3cd0a9e0e8a996c0590eca1f6488f532b87fa3f8a994c047078a0e8279acf3507254c9e0ec820300a600e416b807e8177052c1fe850108fe02ea992c42d20690b5e3ac8f110eb61e6c16b51bba3761f5a991c41f08ad4c8623f9178a6330864056461f864a440a30cc61f07c6) (ReplayFast.packedGroup 6 0x51e613a8271009208b40da53cb840e4f2a971c0a104ea09dc1c392e2a8ef1734914547585360a3c0f9827504e215740dd54738db608c2a38c67904861e663cc8260a8df01340dd47c98a9e17c2217c42f0f9147be8f7825ea8cf01341159466a8db0d9446849e38166278a053c12f014d083e786820ea8d751ac0b58163143151ae4d8816712c128160598a04a8d347bc81f53ab809608b4a3351e184e609dc9d540a785320a7413982770222478405351e3a3c61d92a33c27504e215740de54658786510a857c27504ee0e1c857545d82625172a31c13328b9518625c945ca8bf08bc05a545d8916029aa2dc0b3027d4efe89486df0bf14b46038840d070e02849df83bb1f9215f496853a18a9a446a8b2cf0b22fd427e038840d070e028484f4011823a004284fd3bf2592427a85dc52b217612fa008cf0f274200448b253e582564f92a2cc74b0e8e1a3438282aa8aaf0f0c2ab52078c7e481a292c5250b0d515e3b58f3b0a1212a2935c54d24d507d60fa92c114ca06e2a2ac11d1c65514e1f084c4a88b0844a22533d8a564cf41c954518ed2513e7df90d8a89b054c064544b8f3e46ba8fcc49102a647e2a24c6d904dd511e36c85f8a6ff12149bf5445a2b2421aa17d42f098d510e2a7839e96b72d6c06454418fbe203426a541b8922054c089520187ee48028c1d18310591f9e1c0847f0fce4cc22efc6b70bbd4f9635d84a8a1f719ac14548338b7a0fdc302883110661e6c3ee90fb235d137622784dca58b20942f05091a1221fea52cc5c7258a0f6246cc53114b1202e465819311b1040e404880b0efe1f74a0d8102a6d3084c9f24d1d87160fa42fa93690be52b2621a8ce0958f047c68e4a59958e29642ca8ac8a87f17d42fc85cf0acd50f628191769c8304a47204f898c623e2259fc129167d50ee06f815ca8732c144df846f162d50de37293baa86b139422c54338dba4eea972c6d125c9175e31785d6a86317a425f542f891604daa16c129023a3182a15cb17162a165453841fd8cda1104082c6430acd04060808105001e0f6c0fe54298252383aa13d1e1022d509621a8e0ea847049c6f55083a7a2143c3b287cd210550861fc90c0a83f10d4706541d863604629a5c06b07924d2aa0dc00b223d506606c8446839f072c0e782aaa60b04a46f245cb8b961fa2959c5f916a24c142614ba5a5662e941ea53d18806143c9e854178cbe1baaa0ac3eb09894f2e2e393caa8270ff4860530582364c1282bc50f20ad390608e8e40a8231f5c3b1904aa81f1b1c324540d824e37b2a05c14b238550261aa861ca80f0d640b054058266045c1929352a80719fc33d85b6a79700fc9e5540185520a5c07c53ff84e209d40da53fd824e312a9fdc42d22d54fe60948c50a7ef049c0948c8ca7eb14543a353f3a7721a4c2dc41dd83ba47ea9f8cf210d26198c26253ef878e10049dc53a584e24e929f6c7d70ec643629f5c7d90ec94fa609986f09e3301bc78c53e7801a43629f2c2d5247e003c0805349a69247ea9f1c5bd1f554f8635987c4a7bf1ae49c0538fa71e477a8fad1f50bc11ece2bc90b71646185c7c384590c7e1c3a19ec7b306790ef603583bca7bb18fc37353db96da2dac15545df8b7a177a9ecc5370a5e371a860c05321814f5e33e8618a7ab09c4139833ca7a710d46ff53d1890a3c8a898c52b22614f3e1d88686a79b19ec33e8748a3eb00fc8fa53cb87fe091c683cd0701514f268838118a1ef02a43b687650f3e3c4487b91aea78f1dd43ee9026a71f4e3c3e653c58ece1f3c84153c3852603ea9e0c51524a94efe03883b8a77b04a48224f9b823a05147cd50458d6e41123e2c03f097e130c216811b0f8919de33a86770c014eee245813309854ee628a8418980b2d34602516b8a1e45aa54ec1d9153a44f2301d2b1068e180a9dbc50314bd45be22f916ea76b04740bc53418a024d025b2c49116c94ece2de8f3e84cf0fd413353b183c23c9294ec11d253a4ea29d7c36b02fd4eb61c58189006528b62cb8a2ca757122c08c53a9823a45929d3c6670ad10a0614082d09e8f3d1c81e53a5857a0aaa3e5c52b0f954e8e10c82071c994e861fd8266a4d300ec7a081e124d14e7e2de8604a73b11340a09360a737171c6415399843e1aec2f350a58486171c0c190a48e9b14cc101874ca38b02748e2539786a20dca9cac351049d4e3e3ec9330a2c716f4990477d823e4e3c3be9162a72719e43cc9114a3af16f41fb87e49e6b00ec79c8537043607643eb8f350ec6475a9c8c481239d0ba635682e8a71f0b54083538d8fae1d8c8154197a3ae065a8f5c6dd23d54e2e0ec902aa713062429453878b8608242f141f7813a07da9c2c36522294cd60799334a3d712148f5472b86d61bd43955383843e1aec9c0c5bd0bc54dfe28884bea6fb4bac62551158486081413150758b7a41d226bc09b0906445426b537b866a06ea8dbc0031e1e46da9bcc45d0d0d46a615091a8a6d73d0c8d8535786a60cbc1b85335886a1fd295cc7010a221d22828c29320a141d60208537043641d291ec27104ea06ea91dc003236d46f62dd85e2a2f715bc5e7474f854a0a4c07c423f853e057211ec23d047e1d3a52fc44f09ad096612e825914bd40fe10f903ea2c705148b1420f8b86083c85c4ffb8a5e170c1048ffb000a41d28bcc435090204848de4ffba2f6)) (q (ReplayFast.packedGroup 6 0x82467b52cd87de4b32783c5b91e0e16c2a81c48b090e036aa13d4ed06f14c0642b931c811f023c07e4e9d9bd608146884e3f891612fa41fc83f162538b6716812b023e38ca716ce95024238b2717c35302b9228e45188aa946b28cc38b8a349147227423588a2902b19945d593008d7b205435e4b37877a0ee42058a64958f2cdc5638cf2966f04740938e2e966b19ec33e8742950b2a1471781211d392a16095811f1c7d28be5188a2f13f128961a98a2502b128ae18483d4907f20fc58a4a2781223c0a2cbc59712a12896a1381108b2f165c46449f5950a2cdc59a44a18942127c490459394e2164c58a44d3869e0b92266c9f5099a28942698a2a899b133c2668a2693eb27bc4f684cb13e9071e1d88fec8387071c0e152d385964a4404792d2a2434d1c890911eaa0342041ca5227806e489a86bc14b0a0211fc86b4fcb87d613e47e5861106be144c38652f7a5ee2012814c513205113fe35b84fea8634814a189284a82700ec854510b8296504a54fc3f9153e442c22683eb2189420e2429082a9ff3e1c91554fd891653c28d6c03f025246b2a7dc03b225e3f92a7cc68f1e96197c2f85017a42604a480b54f7829646ca361c1a50d85070e0e18032a9d3148c01954d18d4e1c2aa07c4850db24a5c261842d29d1424e849830d0c9219c40de5183807e460c9d94f378142104c79b51a585924fc2328c65123564694425419780721e943d3878f1f7e065a52fca5f22561b4c2a685f894bf17cc2fa854d0a82503a03dc03900f5120e24194d118dd120e0ed81d91959040e2818483028a0fd40818a5ea9eb190c31e84968bcb3fc441385e483bb00e40ee47e787ea1f9aa79c62d0c7a15a23a0c7410a2d53c61c394f09667052c0a18e42950b2ccc5428591150d2cce2cb8595166553c620083f0876b3f2401983b501d61172a77c07901f953b614f829103d946ee01d91baa117171c8454f979f2e43a28afc3852392457a414c82922fd53ae8e485eb222553a608d8854a9cf17342079112a9cb187430b81d10b1151d6226805101753f8e1fe81291fc5053608e814ca87749dca1d414d829a1d9493e4f8b806e42a259ec50f15c3100c20c4ac58cd23d9a3dfc24b1e091b162118421022d10763ad87cf08390b6e34e86bf0f7e0b6a361c2bf2629162e1d8858b054a3e82310c6c30c421b1255fc271057e0aaa55dc30f05fe2b82520c407083128fe3288f8b235528f651e8abb147e134c5624a3d957e28f42658a40957f13342678abe95cb0bc4185830315c92ce6a3a8b39167a2c0a88dc3850a8e446aa71c047078a01ac04a54b1a96253860ec94d183c2371aa58cc8f03b631aa739c21d1ce551d637994b09e330134a3a4d1d870a34720f2c1e51e31099e1c082669f4b0ffc7d252e784064b9a8b6c54929a10ac60938b9884d7197415840e781ce45b20dfc26b037d1aae1f586aaa157082485554df8d4e0fc2388cadf0e222cc2a6ec7730ece44f2a6dc1e101054bfe0ec80371e1344f47848769001a4bfa949c509252546de0a18509086a12048199245236e1feaa6ccf792471489e8ae92129fc73f8c05d8765244d535e2169190a9ab090468354d3807e451a885c05f0e02103c30e8617047615b48854c77840e31da1f9c03907e54e862a093a0a9a306242bf93c2a99f190c2b154cd845a17ca0ccc21b0331422e2b782432115532e7c3824ca993185c7c39054a98f012c99754c584023e7a929c5bd24a5515e21a812928ae491aa61c6430c5e1112a60c3cd24a952fe3b89064a97b0f1c92a51b387fe46ca93fc36b01e649fa821d0430eed52ee03980d7077203a437854b9876e2c9e59190e0964b0a841264af7964a2bdc38d8b26a74708849d152cfa59e1f842b785bd07ee18129bdd37b037152de1af870c9f2b3e546f954b595923372a59c6471fd952c659c94b1167b1c7c59e54b18e2e2c0259ec725167952be14e864708b152b61fc92dba5b602f28f7c24123de4adaa27d44f0ee946464e581292322201400092f78ede484286ad11f21aa4bda1b4c52b250905fe1b4817ea1ef088412090f6a91f17441f1806b2652523c20f83b8a95704fc35141ff9e1a07faa54c22f13fd529e7888f2ca94b0a4c29254a3a40a444aa50c01700ea43ac1d1549f8cc61a52a4ec15309e9472e246848f07d6103c380922d0be6185c36991caa823477c01d80532821523604f9363203b4074a46549b845e4ef636d922ca15b0884978876d0ed620ac79d90ad07b64ef2a4cc51324a9525e1048241215a2f7e5ef8ae8a2b34d6c85993288fd300dc2edd1592079146e28d85db0d361fa2a4ac0370159524e09792d68a4f07342938588a12b050c8e145e5a12a1792852c2032149435e1fe844f21ae2a7aa48c663233d283e16486610e821a4a158c2b104fd282e3238633088128262ae93588f77048c6aa42f98f760be45078a0905e2282a507c30305ee283a9e1c5cf0a51432e15293c28217039408590caa91f465c9ad49a9890a43144d487eaa91b0e14914548b9c1a04a467244e789ce13841f854898aba521e02681b8a90b1b6491650c180a6050c85f800321814ebe28593aea907109c07380daa903198c349547f840e4bc2a3cc071081a0eea13ac29b051e51e413a855103e551f6002867884eb09d4138822d227e02bc0de547b888e12fa3a6c1db0e99) (ReplayFast.packedGroup 6 0x6ba459d4c5035d226e6de8201035e49c43b487d1264a04740d788b31c260f9c7d684c1082e226a7d6d5a507ce0cec25f88b9882e245a459c275093204e4acb889e82d705ac45c817511653ce67c685f0982b07242c64b918cd606ea484c27519d5146e2a8823084eb0fa400f851b04ea24441bb822f28be0ccc2fa42758a3609d4117890884eb146c0d7801f121252a413a83e9070a0e2468e85f30bea199c2248a252b2e2352512c25d122e24062d688c884eb242428d80cd01a209d4ad183872aae302c60a8c131e5e2e4228dc0d11202289428d89109773014ca2790e8944b0fa41f38031003e0ddc96b822906560c6c1999377037a0b141bc82a305320d54aa886b10aaa40023f2c2c5284d146e7128901031a03440d783651bde4b5ca4992eb0236033462d837d070e382402c92691ad62ee45de8dbd1c2602641fc90950286120486090bf0ee63eb40ba80d51fe21f9429a851b094d24261b28dee920303440d78dcd1c4a14dc79c87d5222e3cd464342f185e2234417b88ea85e30bc417788ca82d705ac0b4890885ff240446588f705fe23a2480ca25119a0c3c4804a2585ee0bec46f48bb803e00bc05a88a902c605bc45d891106323ec451255a59bde0ddc1b28910ab470fa42a894cc982b0fa41ef9259182956861108e24ab3f0e1c704559d88da11bc5414929924224a41c4838708e2119443f92791239566e1c28442ab33199c2b05597886a384aa99c4352a6506be1c28dfc834306840d780329f630a547d851a1a34211d207dc29d051e03eaacac5cd080a1872ac9c20704863d22ac8c55119c9563eac685849a37346c093812b19c15636202958baaea3dc430b558987ea0eb2ac3c48f2569365e73e8d96ab0b12b425d9142959f08746f74acb95962b3c38e8ac0ab071cbc7b6829104a5560614f85891f0d53a61c594e88b27164c589555d80d6074c2c450ab87fa11fc8554f4784424b6c12280011e8d52761e190b6a11b0fdc84653938d3e197c39786e8a60b12f48694ab984524d724c5c98b08da11c455c4d1ba60a4e4c68d485f89221044a4e47b18cda557215bc2b703c61ec413546218c42217c13d543581d250d2abfc34f06f155f6a6190b2811f0b2c04746c3866e1b0aabdc18f02bd037e15e832906e1023e06f808eaaf3121426150599c1a338462890591bfd45868b080c8aaef0af41948372978f218c5e355758c2e074430e53938256336a95bc5270b120e2c01950f78b9a185a7a2c8630d290d9e1b3820527253c3636385f08c470d940938f448a7f088412090f70b86001400081f91e1a4ada29dc53b0c4614fa9a4d34925cd47ee02091fa9cfb09041228e7ca747034467bccf7274634441018d0099ef4e8c67b5573808e0e82ab8c5cd08264964800906b1e6d55be9d08f36aadb08ac2fc51ed807e40f2392cb2d165e1c9457c43eda65210f421f935b00d60f1402383e107da1224ab390af23da1922ab5cf4b266e0e927d7c42d1f5d208e2998822aad310f45e8d06b17a1559e340867f076d55968cb85f0a1034204832556388020f1c20c556183e225e297fc21925fd557e835843d201e444a0b0c29505220582aaec3971ecd4e8624383ed07c24e82a73d1c929cd556e2428511135212faaacc2bd058a06eaaabc3e9045e555636785f4aaa71b1c36990008b3b167430b46cf8d9e1b848004f77a9da3dda52cc20314b12cae0ec803916553f9e3508fe6aaa30a7c14881f2a26300fc37292fd0be2080489851fb8a6647ea86ec5c304123eaa275c4eb21b941e61a981608c131bd483c860907b615b426a844d0779553e2e694f8aa9b1244089554b8b7a0892a8ec2212a394b7610d81d925b9552690290f8aa8f0b140e281ecaa8b100c1f855438266483aaa0c403091a0fc2a98c54d2a6217d2a07c511281d54fe1e090fea3770ff412286f50c11446e02991ba9ff709047fd4a89887a446a2c1cf4b0d0a2a2203ac0750b060eeaa9ec56f14b3090c52c48338ade090c419553b882612caa9cc7a10cf154de334842108891e663cc92e69657014c59587711e59037606e80f8896712e425984bd1f45404621f9010a2b34d6428f9158aa6b0f341d1547d840e51f49565533807e04942409244aa631b3c324552fa75a1922886c35f0d3e48ac12986eb28ee1ba240ac72f24551b5e16188148ccb011c0e186d685c71994886410d821a0b8a933c66505860a22075c0eb24cd27f620f89fca67344fc2ae90ed240a12f499c4369885a0da2a96c401079210627d7c52b1f5d4a3e25b844084ef09cc13b8491251d54ae20b8686a1ab11fc86a52638c66498aa94c58913e9549e0688274aa4b00dc7ed5523806e4ec29f1c03f27c554862809360aa3f0f04a3c551d8b7a1784412882d1e221dbc7968001015145968b28fe4a5b709141ff92daaa3706341194a3f856628fa0cbc311032d54663d48bc2aa2f3c6c7de92b6aa2b0f047a95513809a48f29edc75b0ece4ab285cc79b21712d4ea70829b05320a3c14e93db03b62d4a107c241041e43a28afc55922bd544659787171661543e10482211a113ebe01f8faf072954361c4838509861122a1fd43f06f5542e1a88378a8ab5154691550986aa1c3aa83c3550e6e0de2a82d50519b933565cf8cd519c1525e2e1949699ab048466a4cf7843633daa82c1291be53a261038e8899ef)))) (q (q (q (ReplayFast.packedGroup 6 0x24744408abb10fd247648e8abb08ce248248ec92d08da247249bcf75166e24b423889369eeb2214447846511013c9e1f3838907be0e1c22b8f0d9fda03a427a4b9380f20f5259bc46908ce250255dc46308be22121a5c5ff069526a679380f11225246e4aa83e9070a17d446d837b17ae063447a830f02bd23c61f592228cbb1744786427d8cba09f2462c3892a8122fe9d59338917b01ac59b48bb86162aea409c3f5276d1ed620190288f6700fc1c942498592541a0f2c24903c91eb61e7957289d710942754075881601d2078c6b301e11bde9e6945883ab03040ea467588161eca32ac09d214914e6a019068883704848db42b78a2226a2157c38123ad09d61f58b9281e306bc07888b904e906460c888c5117e065445e40f191e20b24078950712ad09ee0d4837a81e303c40d786f3117509a614f829306f103c60d78031003e23c47ba8f6d124a443c13488f70cba3d54507858f01e2246a134c1af1eea3db4492865511e200c400f8f55141e163c48b80f18896168c0dd81af12aa1bcc1ef83e90c2e19d434c88f5128a23244a38269055e064c28c81c101e24be449a841b0eae1eb4409827b0d7214e2078c8f5055e09a433a888b04d60adc6e587ad0dee03c43da4f7592aa1c6449e4f6d870a0e245b84da1870a0e243388448998b3eb46e84b9197222442091cde11b5e048c66e4c11870a0e242234bfb857e0a223aac11b07ce0e141c4875510821312220c669070a0e242204bd787160e1486f4bd5927a1ca44a840cb835e0dac0654b9192ae1c8449e40cb819624425c0c38517023962337c66f0ad12e061048e4896e3198c22348bb92a2255c38b8954903324f44a8880b88d624923c6c71d12a10d4e018801f0cce2e4213fc351281106d63c687ee81970d8c1f38385005e0ddc0da92f50632045c13f8379058e22a46088f9104520e144458dbf03b222ec0658c4c84ff0fa41c2802707be09fa0dac3e9070a009c1ef81b506f209fe1a8835506a618745ea41b586c6304446d81b504ae23920dac377003e06d401892e105220a4c13f880b019a0932405ccf711b50d0e1c2880a836b0ddc1c2802707be0d0c1978333036a0b145c041b584fe06d42ee83851bf1177646d8597928a17744aa42838b2e25120dac38b070a00c400f837b0ac20a0c0da434390322f5c1c2802707be0d0c5b88b8186f2542c1a98b8117ab46344724b7187160e1c14982c50b12234a1a1c83d05923db4abf8342903322a413f8385005e0f9c18c811717ae3e4496b8dbf1bf20dec29889449017543c6fc47559f2a337232dc669088d09fe13f8bfa8a770d44820950a84ff0fa413f85f10a9a23c41c4853b0eaa196c9478f8c8cb7196c1bb475591e21b3e14c83788d63090c472465b87d217d418c83e71eea1ac229dc3e90bea23c41c283df052e0a3c8008377065e08bc8048f91115109fe4788cc503ae09fc4058da111e24c5c662838511b623d412b818f11ca2f2c5e686cf272d09fe478931311e20cc45ea8cc503ae17bc5b885d907160f7c1c385b324d216348ee8351272e55dc15688f5128a064c32d853b10321d5413f5269998a075c2f788f1070a0d54abb9269128a23d40c98dbe91e33c9c488480b8062007c9a841919016063c0c888f09eaf3d5c947c385173949a6018801f0aa206ea7abc3851eae3782662cf27198a24428e1c669251d46360648d969cfb0d841294d979b2e39f41218d7e9e4f0dac0d74cc597f60fa41f3838911920b146628f2706e60a8c14c8355069e470a793d18d17f623246628f2706320b141f483e707120de414c835523871ac479c518d91920b14897c2a306f13c9e1f485f4998b23241628bfb198a0dcc19883e9070a17cc2a88f271eaf2e6c3674f27870a2f345ee8ef38406236a662c2a3053233126d0c297051e3316367837698232324162891097f72dc45ebc3851bed2f561498f5697030fa41c583df070e5602459c8b312a12dc62c783e929f2254434281ae914b19f434f90008937126c4524909870a0e1c5f6856f17f5234e4a8894711671654464489b9192064c47a4275927a25543918950835f06bc4698e2504ea00fc44d83e90be614ac897827511660fa444d85f30aa217d401f913d01522f545eb86cf159d09d645988d3113609d41f48b81170635442f985f50aa21b3c6828def1a2a082c48448b3916609d45b88c2d0076353c4698d5117062e04acf889b07d20e241ef83872762354c798958b0bea347434f92b496e3234c44d83e916e230446098ef32aaa36825b8c8b3007e567c44d83e9198a17cc2fa852b07261f5c3b7876324e240e45678b7116de1b3a662c8b311a6567c66281e12b423f72469d59f116609d41c2918d1a5a30b401d933d04ea4634acf88b3185a0e146968f271a0a016401d889b0062007c0dc81d700fe1d6c3e78391085a234c1048d1491a7226c00f8031037222cc4698417089603dc4c588d6a31b088444d88da91670e1c4598e08a22f081c01f824122593eb61fc853e9e47081468a4ee38efe1e6c9b44da1959e242644d89091bdd22ce45c88b292130ddca3648b392120f9c1c283df019e24f4281850911663adc6d08ee3007e3c8c3b292ad1d1922ce48480cf070a37f41f393c50ee61f6c6b583f900be470c8c6816710a9226e13a8ceb2b4a0f9c017889b116610b4a0288b32b2e) (ReplayFast.packedGroup 6 0x18cc9ff85688d9f1f8c43886cf0402245c07880cb0e2a23242d6891b12a121c648b890106091f8e3678201122e03c406583e9070a17d446485ad17e62fd4aa947b981e20e145e5820b17b51e360788f568d9f080436482f18b1e03c406583e907160e141c483df116617d468e86670db606ac36792591282554c3998f6905e22f8a367c0f1019640a42c789171212554c14793688d93163c100891707d20f9c1c2802b094211260498ba482d70e241c386cf24f205ac438888502da21ea1bec7e312210dd607880cb070a0e2433484490d9240020d7c1bb11d63952078c8b90f1a0df40d780f113520e1c48b874b2636024c2d78a2b06e91bfe37f8fed053a40023c6c7b901ee1e323dcc78d0122245a3c6c1af07120e1c3dc80f113521e3443b8fed0d1224b414e900108ae1bfc443c5130e8d21de445893508ce245c20b893c8fc7096c47247b986fa00c400f878d260606ec1bac02b07d20f9c1c28917174a0344048841706fa06bc2f8837527b249821bac37d01e20dd4443437d86fa1ee43c6c1af01e21b5e4d489170d4b105c3a5437d922e0df40d780f113520fa41f38385071200ac1c38417174a1d2c04886610d2a0a547f6887e86fb0e243368385088d06561f384c32b3503c60d788b906fa0f9c1c280f10986110a078c3e9035e0df43f1866d0be222e435286d701e2245c3c6874306aa10b408d885510ee177400f803110ee06f444f836f115a340467b819111ba235c04981ed08e2432c0ca48ad870a007c4ff8442913f0e1c7fe84411f4224da43bc32f25011f8e608837c8f1b3db41be46d7835e2552367c389070e13b422b46a587ce3dec2618da08d3f0cbca2d437d86fa158648b841710310df60d7837d0e6e0b241aa922289430e145eb449d870a4ddc1bd88e68937126c49588ad093a250a24dc4a10936227a1bec8b906fa245a220c29520450df69438f2710fd0bce1c5838712423e4c14141af85e6245c20b81af0cd220621bac93902ea242a0cac87710e6065444341af85e6245c20b8389070e06bc47188a5053a3fb41ba83d301f624da1bac389070e0a747f683e907ce0e14015837c835f06bc1798917082e0fa41f3838500561ccc793837506fb2e94048893686eb0bcc48b83d3082e06bc3998f27126e289c93b928f1ff906be1798917082e06bc5ea878d06ea1b3c452437586fa0bcc48b8417035e2f543c686690dc60dd21bec2f3122e105c220928710150c161c583852b310bce989865f236e0bcc0d788b917210bce179865f0cf60e2c1c483df0e761b743658419051e45d434a42f38d3e1cec1ef830527260f9c79384ef06fa0bcc6f3893d12ae132c49a42f38d4a22a448882f311fd0df632f869f0e760f7c20c86f90fc60f9c18293931e4e13bc2b086a506fa470c36b437d860a1acc1be8031003e0e1c0dd889303220bc47238deb1ca2379c729809d0b860fd421a847f09fa48323f1c65f060a1a7c39d83df08321584352867b003e1b24474918d051e1a542d7923d0fc6224c0c882f117911f8e32f869f0e760f9c1c2838912251ee62d489168d3f0c149c981af11724ce2182c8b923ba1a7c18287e311d10c1618281af23ba2f54367906910310c168ee869f0cfa46341c583890e661b6436995531ed2110449482f10f72237c182890492531b648ee867d0e5e1b6caa9844117ce10d449451dda6a21b1c36991dd11d20a3c34a93510d8e477447483df08321b648bac3d3051e0a7407e9174a3bb0f7c9a884190db64c9436c83e70712238c9cb83d31e4e110427791dd2aa60aa478189faa72f4d4481483df08321b6c82093972aa60a3c9b488d3175d4e5e86f88e2a6d3024c0f95351835e1e3499c81ae8ac30e2c1c285a90ac11a9613986a511d14cf642f8136a6734c4c5c851dd851e0dc247cc11f1b7523a633d865f20012336198837685e30bc447c88cd11d10dd61ba880a912b0e2c1c293a691270cec9404305860a224c17988e8860b0c1417788949227111c260435386a608ca475c89b1289237e19d945a9197093430d430b87ce0f7c37f84ee86070c0c48991dd11d50c0e18588f70606237a185c30b11952f5e1bd8bd726ed04be097945ea64b0a8c14c9552a5f30a4c14f8370a51f0e2c1c4829d05521b2a934cce704123362367c28f0d9d44b6122803f2259239e0c88dc68f1b1e344ab48e397aa1d240d7487591c6239c2388874a4470de44d4518d87160e248c651dd84f20c3c46551c787ce471a8ebc293057e14e28e3c66d2a193d668e38f5917a5470e19a9280a36f22943f1c28f0fc5223e1c58387111d4636138866b0c91233618188cca1cf1a7c32f90e6a2eb3c9c220887e8c3f187c47f4bd597aa24428aac64f0b2219ca86fc29705460dc23c6c78d127942961c2838923850dd63998374a0d319a4452418f91ea063c46d504187160e1c4a085848bff255c2ff8946a0530a9c14d9552a01324ec23289309f2b32f464786bb195906c60d8866e9eeb0fa42f891550be92aee01f9174860f255447a8307122125061f4801f0056009c1ef802f070e2476aba92b70c2d2346078871507160e1c47a895102be163c7c9891c8cdf0e2c1c2866e9197234418388ca925b19ec33e87449243254448ec9470b222512447c1c90b4e1622440c295054a07ca405c929101611bc236894090172214405888e90ff)) (q (ReplayFast.packedGroup 6 0x3c4065838b07120644138866b262e1b2c14282f3058242941a1887311aa11bc46e419181be007c01881b903220c0c17684d311b506be06f80f101960e2c1c2838704521284141827d032a2fd424e85dd0b0a410437e918c832b02d44a340df922e0e2c1c2841701be0f4c04881951eba202a0cac0df019e245c06883d3012603c41c28387050609f47538d271b263eb473c40df816a037c4a48917082e24ec1c48387201211c493c888881bf245c07880cb082e0e2c1c380df1e02238c156874281bf245c07880cb07be19fc06f841707d20e2c1c382f1016622a40d78195053e1634381861c835f02cc066867f122e105c07880cb07d20f9c1c5838507be00bc1c3828f05261634423884f02c2400408981af0e96130c1b78e2c835f245c447867f01e2032c1c583890d960d4a0cac917082e223c0d788a9032a0bfc49e837d02e6230217fc33106e1065648b8417032a1582178c0f101960e1401383df16ee308406980c9103203cc1ba888b20321d2a0d7c91701e2032c1ef8417004e02cc06980c926ae224c3a540df816a0bfc48b841701e2032c1f4838507120f7c1c383051926037c0d789490c2e1c0422b9008835f03c41c3838517d62fb40528917082e032c1c58389035e1d2c3658236835f029410080f1070a0e1c1b181af20a63a9a0d7c917111e105c018801f0b3e0bc47db40df84023f943b6882b122e105c05a80f101960e2c1c283871d56494c4a386b30b0a16343a581af053e037a182c201060a0e140788c4c860b245c20b80b500b23f9401b87650ed21f647df83af166e01f217fc917082e080407880cb07ce0e141c38ea9193601641828d2905fe0eb496383af07ea3b1422690c51d750c161c2838701e23aa40668d950ef6492a17fd3eb1fc906be48b80f1070a00c400f8387128e223c2cf81ae85e709c407880cb06721d2a178c3850712210440c427d81e20e141798ebe84f70e1418f426b80b2063e01b8fc3292902d605a826b031e245c07880cb070a0e245cd8df7173a554c52f841707d217c42a680f101960f9c1c283890e9651ec34f40b581e20e1405a8df884d70bfc2c7891705e222cc0cbc09320c1063e05a80f101960fa41c28b9b173a37e4aa98197031d06c61f486690cda17c20cbd287122d063e0cb85f0816b063c2ec80b501e2032c38a838b070a254446d81b111ea0acc13d88b32356212c3d7826b112a15a4336892504fa255447a82ed06223bec454426b8bb2063c4a880b511b606c413d88b31192070413588f501e2032c38a91ab1092218440d852b031a15540af83050d66179c41687ab060e24441be82ef0c3d0c1e2b680f101961c541b1873304c6255c2ff834b0c4a15c2182c8f5122e03c4065838b0712255417d88ff1ed20ae620b874284d723d407880cb0e2a46ac42587af10a21e5c46482b307160e14182837b1eba0634492815f03c609ac176830700f24094445427b922e0e142d6827a855b3c9c19883511ffa24da0d2c3e7097e1a7a0cbc917082e471c405418f86560bfc48b80f101961c542ee8951128a193c28c818f0a7a203c42582b9235619cc46488f5055a0aec04981a503da432c445418f865625542ee818f05fe17642b680f107ce0e140c682390166065c2d98e9711721aec2618eb0832f0cac2ee818f0bb2063411c80b31152255405a891701e2032c1f3838503ae024c45c874b127a130c1b1849f1d2a32540cb82648657063c17f85d9016a15b407880cb0e2a0e144a8894511b61464327832b0b6623245f988b90572214440b853d031a23ac98b83398cd62294471432b8c9e03c406587150d8623d48d58851102e546c29e4229922e0fa41f38385005611220c7c2ff0452063a18fca0b103108a607880cb05da02d438a895111b60cdc51f88f4831f15b417f818f031a03c406583e7070a00bc2ee8229063e22e43a5832f022e130c71b8eb1024222a218fc91701e2032c18c86a4845317742d989170126176407883e9070a0f7c36b82c52a8e07b430d82a5046a22e406692911b2e21d20c7c2ed05fe15b448b80f107d20e141ef818f1b8e16cc0498229057e07b40e2861b1cb61ac4724422981e2032c38a8228831f177417682ff016a15b407880cb0e2a063c2d981a5045323444ac815f11ed063e2ee8229122e03c41c283871d4e349c0c781d701263f7464c418f845203c41f38031003e00bc0dd937b063e045c3aa88a8816b080405a818f0656165c19c44d381e20e1410d821f1c9d0d0e078821b17010ce61c280f11bf10cae05a8201031e03c4065838b070a0e241958bf717f21b2c9458dea8657080407883850062007c10f820904360c0c5cb81bd067239b2181c0f101960e2c1c283891796393c5e686ca85ff15b4490418f87d217ca05ac20107d202d42fa80b50d9e075c10080f101960e1400f83890d8e063c45993ff0aa22fd495a418f8f1a03c406586db0d8e08041c283891a3a1ee47c68297179a4c540c740b58d9e0bfc18181d704024ddc3f18339122e03c4065801f068602d419586a4868703c41a14339840203c4065838b070a007c1c486cb06722fe405a8b79042a2f72181c2010d9e075c17f93770402075c2508257144a2394488835120150bfe10086c90d9e0e1444a94f30cde21c4176830309a60bfa438c0f101961c544a8957b11e91f8e1c58385003e) (ReplayFast.packedGroup 6 0x5ea471c36b0a162be246fc36b04c645a40bd48dd82524a4a46dd5190ed9235e9b994f5092e18c42b348d5a9c2076c60d48d39ee22302468c1ef01bd2326048868691871cc491548c1a996186a445c22d111522e634288b3965a22b620b8b169153028c8cc8310914b0ddc24d8aa2913f43b4a9b85f09137346c50148958e02144c27a4893851e0a6c0f993fe911f0a7c7b88f8691171574798488984563cc2442c55d109121fe10e8c7690971d6c3b3884a839f073c8b0487b840e312215ec875057921de29f8dd090eb1d9c3cd947c8a530624294487382523842438c21d040e39ba428d1171bb9212e9568e7490931b94ab64841887a43b2419c4852945206600d91e48d3b174434e48178b9e4e220dec1bd11022afa407c193256d202e21284568fc74b9c68647b994b234423d9c20101551b0e3618daa8f5f081c63447998a561eca3cbc48906211dee3bd8c468f1b493c0a084f28ef70f446e4475588ae121c25f47398ce211121f3c84307ce1dca39bc6d30be11bfe1038e488a23173442340298262122ca1b84c30bda00a48a142f18a220bc236bc4c1098619a4367d41922851b26384861c8d87372c6e483531b8914a62e985288d6312142078fdf20391a7e0f0869e8d4b0bb41b2837714c5040610281008d43403c188469f83b6311a080c14305aa047c08043038a5e0c0a335c40f0cd51a7624783108cdf1044a26425784ae2b52335c48f0baa0c421b4c36927c919966a28d4707a2309a328c22b2531193e9c28de68c4b4b646f5461f988a524c625461585fa338a129c2a9054605647f041a1882617341be925904a649ac0d045ffa5ce336229ec53d21d117760a18db88b5b173487c41d38b9a074c209925887bf1e6c1ef4597894239222b8c79b1b0e4b9c6d3456981e626fa2b0c48508220c422aac0e70231154e1ed85e28a7b080c12090b90ee5146623f91db2815139e27a937109dd134e421824528d1128612191b0893f4b9c6ec449d8aea4f0a24dc36520b9112620792591e660c421f8c79b25ce32021f4c12b024231721f3c79b25ce343a1efd2e718910ed604d91f283431b942f8401f803e06821d7c01f22110eb600f8bd0871f007c7f3438b803e4d121c4c01f2a890e1e00f8664839f007c0e740eb803e03aa1c2c01f2219037600f80dc8387007c0e1437d803e3cda1bac01f07690d4e00f8f288697007c2734343803e51da19cc01f0c290cae00f8fd68653007c350431f803e48a20e5c01f039506b600f81ac8623007c1f8430b803e3bda019c01f00650c1e248941d2a990c16115929a860710d41c7420b84164272129c01f1e6e4e8412942ff83261622179c43f0aa64a12178c2b7098109561ae8f9904a90b061048832857b20c45e742b9803e3d8420980a107460e842a5953b202255a20e9c01f0b9a3cdc209809f28ee074c9d085750be243e4a7f90f6855b1b74aad42858cfe4f5a141c3550e6648aa13ec487087a493213dc4852429094e118921c845304b483841d3803e173420980a12ade44120e6c24303b2080c3cc41b1837206dc0c486710c9105a63388bfa82cb51ac0b6816902ca25920d7c66d207506969a592c326b21eb49af8f6329c5065e25c84b70689065602f83f9217e000c8a34193803e07340e9803283231cbc129416ba8563d3492b40f1803e4154a6f870e81bf495c7b8942a8197113c1fa84d4816b32fc0ed8c72806304748789094805f10041e083b929420eda015d0b30745009e0508250803f22e405a8027122e03c4065802b0b521a240b5802f003e00c449a893d070a0e2422f88411249007e05a80f1070a007c1c3827117d648f45f78bcb089e037a017c16b004e19ec07880cb061600bc800416b804e19ec07880cb07120e1c22b86ff1e4d00ae01380f1019600ac793873702d500ae1c2802700560e245b8887e816b009c48b8385070e024c2d783d48063009c33d891701e2032c1c28031003e0e1c2d486890376400418580b51caa395c2278934816b03c406580270d12245c2d483850712037c22380b481bf23bc4978193118502d644d893908be248a017c027122e03c41c28031003e09c414786330d2a1be42d481bb11d62f2a015c91707d20f9c1c2802b01222e92013c02f004e1b5a017c02701be02d43c6802f121a0644138827311e60bbc47e4191816a00bc45c893b01be03c406586d307ce0e141ef9553114a1a047ef894d1262132c5f8402f81be03c406586d9122e19fcaa9841704f5009e07880cb004e037c36d86d90e7e437c13d9552804f037c48b83e9032217d42f881af04520654013819711a5009e0c883e901be03c406585f1035e08a42fa87390cfa0f9c1c58385003e00ac013802f070e161495b86fd053640040d884bf034a126c6f9419583220fa406f80f1019617c40d782290bea1ce433e83e707160e141c38bf3032a161437e9001036212fc75881a5093508a606f85d9016a245c07880cb0e2a0e2c1c4858f0a9a167c7b48949129623cc47e869d05f619420d7c2bd07d217d41948f748323245c07882b90195037e05a891701be223c4a340df81be02d40d789170b3e251a06fc0df01e20e14018801f037206442ee8e591de639ea0c8c0df003e00c40dc81af241603c4065838b070a0e240c88bf71cb21b2c6f58e7b0416236a0c8c0df035e482c00f80310372))) (q (q (ReplayFast.packedGroup 6 0x31762488310982b060c10194708f5f08643d74a5794ae2a9a5cbcb97048a09047484c1181e62b925fdc701108e18641f583b121892fe667b823529c207c452d4bf79bb6081c6734bf5a35203225f9c579081642dc5918458906b103c41a47a186ca1e825c0d27d02862e025f8c11d18892fbe84d8176944b07148b043e987d2323408f8c60935710244d548358e02185a360c03b26690836106818321ca49c2340c377093626ca1e1c835293a0f0c00b80210d020e8480e8a2485b30b6436049ab9ece0ee2177c9a713660bbc4d54bed8c1a0efa5f3c14322a646225f2c0391b952b0658b8ac1137d1e36998844f234108fe152823e8bef1314a2985f720d51e0621690ec8c033f2422c849302250f761c08481012e16f41ee8781055e20c43ed856f240244d4300800b089a1bcc3c64be38ece1dfc91d921097bb12649fc420b991e371c1058c809797559c5ea46ad8d5a2f2a5eac55917a92f5e1e194650a9e52442dc491785ca1ab448b43b5876a1f6a3e4d2a10f912f5689588a897a3006c1d14bcf87863d4c2a19363013e5274512866b035d2f366ca913f1ae52f2e3578310951b46147de91b2940b28145464bc9a706091441687ab207d2e960ed853117c9016e02d8d988fc735243f18cfe93fb47143b292fa87b70f1403583bd13fa4ca2096cfd907b604b25cec23712552e5e6c382431b4d2e461288235151d016e765903d0eca3c443b688370f52300402d8eca9617088458580a897033c4c8d94b799fee37ac1108d1890d721ac7398e9c8c0f1bd43034b0b8eda2c2c3b2479583b61e52578caf11ba12dc612082451d152cee5788e8480b7300c02d4901824a46e4001890080b7016c766492987724b244944b37a1760e92598c3b10c2d2ade02383d1078a4ca49ad806b0ab2111420f8ab707ca0ee22c2d2c10b0a530c1d24b2f807a4c62578c24507fe171c10388751a0e1dcc5784b2da3c602aa593c03b229d2c46000912096171ea441b8f1100b51b3e098848b24361b3c2614b038b7a3d62367c6d50d9d01de14e829b00ee0caa57ed517104a00349b54af180023cb2576c43523211f9e2e1809d0fcd2bae3a583550e85109e2128427022d039609882e117b2483c1a080e520f12b9e1228ada95cb03dc4c04ae381e631620ccc1db0a620662567d27b273a3fd2560c46916152356a7088d4956f01ac211841f117a00ca114c077006504b60968f3d04512a8e31894ce94d714c49374a6388fe13f435d84a294bf11fc46e4a3f8b6230542dc4a2da65a4012515c1611f712046408936082d32c440b48094944b0f0c2bc840b164e5272146c565035d0706197874a80b708842de824507fe54747a38f2d1f4a210c8d992ed0c0a0704958805b069a0a32510d30314fa06ea377c6ef14d6157c1d24a1d8cfe19ec2d84a178ab217c2508c03d25512836121820710ea3fca505c6f51605281e7cd8f7924f9262e01f92aa928b534438586a9062124de1bb849b15f1181e12185c70c0e4b9a3d0c21d209e49c2303c7a10c0d24ae4c589369157197c4a2892a8e53173c2c6471d91561c74394872116751c764558b030e3a2bfa4fcc5ed0621096657a8259162d27ce1f58489090e4ad42f84717962e2c6c38b8b18922f245c7af80a306211b2699b90ec8497104c12586c8923f0ba448f41d387c253220d0c1d30341037e2c780de82d7163c0b540b5a9c202d2161c2c323ad26a6101953c907b3d2c41e48898aa222220d7c681035d12762a0849c902f152440b460987f618224acc5412a61255e026909292ab147cac746218cae1882311c21d0c452546050953a870f0faca18406980d20e1a4a6d1592585252e1f18fca92930f14a474947aa121872142c2a7054609341424945a21e3c840f381b69287071430c4941858a4da249fc297054e07ca12cc71f1635095e12c825714d11ce639c8818927b173404f84489277115c34348c18526230230ec27f0c3924e62438446926f2adc4c74935926a36440a18e34926b052c0a28d6c860f054c1834931aa222cb2497caf915820974540448d891a561a41ec83d1e9e06da496ca2914621ca450d492b907a3ed40db471b96622cbc38d8af8805b006c0164929a90600ca180c961142e287217dc2fb15e22b8c1808aea924b286c4fc825b140d247e7e793091ebd220e4508e2085f7288450882fb141911be48f893f08de220a491c36101e124866f78acf1e451efe0a887be8bef1a042fb461daaea093430e48bb95fe164457e48ab96622cb438f8af8914327e45168a3090db256c4f5846f13e50bde45588a108d221b217ac92105ea22ec57382f715d924861b18ae505e9246e3b880bc922f1abc17249138dc21922488c36124551cde39b9106921b1d3460e490ba5aa4842411c041104524260a1814b1b6923de3b58f3b0f121d943f6812902960ff447b89ca920b1e143c1877f1e223eca480c00b228923fe7e794aa91fb08641018d0a91ef45bca9048f5852a23ce33086948dff086437f48ef846217e20f7c0751ec6538c0f7829508b1235646a8c28886f4dcc447870f2b1510be21b842e8f771eec6ad48eb89160df23bec5030ef904163368105088d23a611792fc8a8b17c47d784be834315140d0455b86fa12242d685490ab655c22e5c0eb08b917262e485ca91cf168c34344498cd61122472c36b0a16) (ReplayFast.packedGroup 6 0xbb4145823326ba12f40a3824506ca085c05e80f51b71051e0808245134226141878994820303cc62340f585da050c08f89e3178e281205ec24518ee0d9412283ff0b7a087c269826325e61e943d187a70296050c0a48147104e1f0c78887f10fee179c05e8fa50cee181435c86b50df6017443288670f82207c3f982dd0ae6189c31484510f6e03d423b84750566059c1894083810604042fd80d101ee10241288d590486267a080c20b01a207ec975849f020204c489f87dd191e320465e836523d21e8c88a4101a5d61f746478c65028646cc3b9877f0f360404640449fa5d6326474b90a306ca1de43d491151cf10fc61b28143023e0fc20fdc0d104164bac02481fb02624ba489f8201093e1f743dc8c56893f17ec6cb8e351912326c63b8c7883f74bac24f82450fba312c0fd8c448ae308144c241fb83f6312224fce3518990fc682191b2841717ec068820b1b2a09141f890a30ef21ea424f92eb180e3a6c45f903f1dad127e9758bb1117e38742698de887e34bac5b68c8f194a22fc2698cbc841703442fd8d95048a4bac7978e3516be322c45f8ca7207e1e8c8f48c7a810717ec04180d107e2371c61f81d901e6082c04043f181a207c41f881db01ee2604204c0f3185d0fc606881f1186203cca708ae4841715c43ad4083841603440418dc716561024640809f0b8e080c29e9157194a052c0a18cb507e23192204cb2b193232f45468b030296050c2168cb518ca143c90d40838812020c60a8c488813020c62343f18a1e00a4204408381e6538404190a287cf1e6c24f420b8bf603441f38d9507e2371c595804b2952329442187730f36082a1f8c8e1182a3cbc5958c7a87cf03442fd8d9507ce371c1f88ca525ba3b5a1f8cdc71656371c42183f10ee50f9e47083e71e5e2cac65348e19e5e3702457c053123643623eec0530fb9208e1e880d2804f009c670425588020eeca5c80170a0d009e12a802701a51bd628186f488f7143423d47e3854a161c59147dda89e428a396cd392152352a1cace471a610e262e5868685eb2ce417a8dee804f332401383d30bf6094457340458a2a50ca013ccc9008a17ec1c4934b25862994128802706ea028c8428245115e019e0a58394804f0f242009567258617ec01380668deb0dac34286f50e590e2666f8f2f19c9009e2fd8027048a2382033c4850c8a0e242928293053e07243a780668f7316f47d58f3f0002529c41247118d664fea12ac25501a513766c88c28877b0f34a214395828633c212accc9077a0f4c1ff8b3d04aa100496193b90ada0e5426e94f70ee61de43cd883725ce46ec68a44dd94b234321cacd0515b233fa12ac3bd0f720f4c1e88b3d04aa4ee4594824507fe0e546988d3902960dac47e92f284ab2cf4594824507fe17ec12a83951a6234e428186f5082a1c421cac2450bf63c5c3b987750f361f7481387e284ab0f8c1f085150db2449487c84bf040214ac21683951a62052c2818a4925e62b7c12a8365286e34621cacf17139e1dcc3bb83630f9e20343a386f3072a052c28184dc872b349402083948f730ef4411824507fe0f4c2fd84012586369c9dc856d13522a843dc4ad9a9ee463c8dd47b987fe1ee2550c5bd043618144188839104e1eac5e98ae91a5926a612283ff1a0234142de860510721eac9d18ae8904709141de83d30bf6208c4d484850806143c9dc8aa1172235441b5850d15e62bbc56c4b91848a086c5c88d211a722f7c8c24aa199f62a8468049a9965226a469a8da11a8d26a610d8b911a62348429b89a89723086c2de824500be3c5c26989cf25961dcc1b1836b0de6209c5e98d171a5a1b749fa4b2999f6368467f4823877a0f4c03c87ad26b214ac41193b9192a0f4c9dc8245172234d45948d509723091410d85fb172132561228cfb1a0a2ca61b593a3139d208e201932319ae100c2c78b291a6a1994227850310452ca610d89a91a62083c68649a9a32653da411c41516510ef62fd83bd1996334c0ed89a901ba4b0c667856d104526a66698cd107ee26a466643e783b6086c64a800125b50ef61f383bd19ca335c0ed8c1519be4b0c2b688231a110ef61f385fb01ba0ef264ac1db048a086c64a43e79e5e0f9c6e34e498a1e55e2723cd45259e351a71ad0a301e652fa041c0830ee937162879057071e55e26d5d0572af219a47b38d1c9b4f0f3459e81a49a3b34742784da1a78e210a550c5bd048a017c42192cb0eea1bcc3ee8aa109dd3656200809f009600bc1e08507259210f40758b3d08b10376961932926b64d7c28f80dd29c5364660a8c1c992b4b6c130800d192a1e92204c409090a0c426b6d515005e012c283828da9860a3268ece7d09dd344612292cf19cd295e2a8865094770dac506425784ae295a0e0c6db0381278e4f18a3a95df542c1498aee9203122c4804c958f1e0662400c8010605324e21a847498ef40fc8f487a2920304c4261442f885e219a45ec14327690f960a1890087b70f2c4a643bd99f634cc60a8d0a81bb0f1402388bd01ba4c7c07182930b0e0f6a06ec06b077a0ee487583e501b924a6050840d1252427a45ed2c923ce22f2635d2f118d6341a60ac1db182931ae00290e481bb0a4c06e4afd84822bf478d4c69991e14c46354929a8f224a47a6866e95275274a5783c294af295c549425d840209749ae811b20dd)) (q (ReplayFast.packedGroup 6 0x26404180bd0aa244fc11692eb0bf2511c06884bb097a126c1bb80f715aa2b4c23689968133009c1f8816101a23142013c3f1013202dc01393cb170236b41f880b7004e02649e5824500b605846248dd509a6373ca1b84fb0a2a143c25283ff29ee36843bc87771ba620dc40683c90c11134e12287a0894b377c9e58cea87ff375c9e58ce287e302641c68499088610d412285fb016e09442848add082e2b5a0ffce2b2266390a02ec37f23a9016e02d80d100b9016e02d816118ad017602d8ce700b602649e58dda80b7016c068809900b602dc0ff84990106163c02e8161014a4df405e405d8b7a09141ff8365043e134c81f92f30f4a1e8c0a58149104e3c443f885e327be45fc796939f1f4a14b402e86fb1fde15ca0ffc05b01a207fc0b08c5083ff016c04c85bd02c20ffc28484351792129458180d10c3e311a02dc0990b7a09141ff80b700b61264013803f23da54741108f470f423f6c89683f10eda14d49cf8fa50f524ac434c8ae91039016e04c824502c20ffc2fd80b70b2e009c01f8221225a0fc402d81fe8b2f02641c684430943142421a83e79642105c582405b80b64e7c2b692c2872b143c975813105bb1b3c313409985ba02640b080d118990b861e9841885bb02645788cdc83f70f4c9dc409981320b74068809900964cbc0fd42dd8132034404c82dd03f705842fd8c55168e3cbc0fd8c4e85bb026402595350a5605841ff8c5715fa31220fdcd951ad9026605b809910460b7450481fb016e026416e882305c228246e08e03182a374a16ec2e1016e0264411816105ba313a170c0b70132208c2fd80dd01a507ee79788431b8e0f9c3b94099816e22fc9ac87ad0a5619b40fd80270932111420f934b01320b841ff8afd1a163cbc6874099917e1eb49ac866d016e07ec0138499088a107c9a580990a56418c3da8ce7016e009c66f88430ee6209c8bf85df043634120fdc099117e4d6429583cf0bf654740fd839501ba12847978b3d1dc912861e78b3d1d950e5645f809926b214aca8e81610bf60e5470288430ee61e6c831877b25ce376a1cac7ad26b219b49a58da708a611120fdd3590a5654743d6866d0932111420f934b03f6128459d41fb82c2418c70288430ee61d9c0fd4099917e4d6429581610bf602dc0d28099004e547470288430ee61d9c1ca84a19e5e38721cad06303f744f43bd4099917e17ec0d293590a56091428481fb01320e54250844f19bd026645f93590a5617ec0d281fb07fe163c83185970b7a337c42180990ee633fc41391a28b2f14240b086651a6a113c25041fb8b2e54740fd8ed31cce3cbc8318eee8f57011c9a58da70519165e0948509029653dc8c884a10eee1e248b744a187fe052c40894f687e320c441c88370ece1eac92091f10155082e2018c5c82c31f741ff80f30416238485187750eee3efc3c49089006a12840b0913f0b2e37cc97581311bc20fc46d7459781e6430496c8de1025e36ba0b0c0f302c2082c6df44a1a1461de43d4824511c2082c25085971bf237cc975903f1bc1165e07980790a1203dc33b44a1a1461dd47df9089000a1dcc3cd80f302c2082c2cb8e5884bb1f0c4e4420b81e6128440f94c71c6a05846e3825d0416383240fc4a1103e38d485187751f7e422401a932f19c9128647084a120c6082c71a8e0d04bb428c3ba8fbf2112001407980810eee1e243b9879b1c6a097433c8dd88943238402580f3103e219471a90a302c21dcc3ba87771b8e209c3cd8fbf0f1254d484480810a56001447e8e630942392a47ec25d0cf245fc72648e180f222fe05b80d290cb02dc24c80bc903f01e405b8803814a034a3f9c85b18991f0e20b89b88f73457484347b781e6142480b477f9dca04247654227824e089c35c8fd48e730f042009567073e0e8c90284ab003253c2395c68514950a361e08507051a0e8a377c12117cd1b9e22189b88cef26fc32dc41713ad14664b1841712c9084e9f282130ffe00148634213a7ca084ca2588028837106c62240998702026428c4629880623148af44a58242050c84884a48c4f100c6e2460584362e922f3c04d0ddd17260798c568b6f0fd48e845438a0a1caa12ac3c104a9074e1f581d2893f0fdc8bd4477880a43da23ac493249911462e185c887bf10fcaaf41b1a47a06c2189c9590be50c3e20291488573013415c42f388461ce2170cd4d1a2234d216ecf2f18a90a2e19486e685134cdc7a5830880bf017c0298c4e84bf3e1438586a9097d07f653f81fd14e9091e7c685f283f707ec76942338afa43845eb829503d907fe6578b6316c22c2a0fdd4dd1085059e87a8c80828f0d9410b825e817b009c04180d1017a07ec0b38b2b02ce04c40a3814102961bc462980d90a1e415c32d9578828f31240989157028e080416992e90036483a0fdc0d102ce2cac622814323660f7c3b94167988e1f746df41618072014c0ec9110828f0ffc2e38247030607fc05f40bd8096531c1e680bd25d208cc07281158cfe0a5c153867b03da16da072c13128ba0f349b1843d009654d42a182f320f64b941708901022a143c0b0828901c902f607b83cd26c6012ca9a852b298e0bcc2c785fb04a202f40a3816713fe08040fd8c4525ba36e20fdc14322ae376c96e8c4882cf08cc6f5824504362a3a0a3c0f70bf609440808245133d02f62fd8251085a) (ReplayFast.packedGroup 6 0x19da1f3cc5118a642ac6244285806202e404c80d101ee02dc142815b08b611e41f380f30942131628686768943386c17e8e0888f314541f380f30e4a36d40a1897288b7012c04f840515260f04a8a95670a0e4f047a5845b0a1a15a45a38c5318aa40440a5872a88b7386c5dd8c5b0a06052c80880f312e102666fa850302960344626805301e6453489d87750eee046c7df878902fa0d946f092d71b7e076403d4031816e02640188ce708b650a40698bb326b21eb4a618565035e4d2c6ed90f31c0900c604c8031016e116c06993590f5a0f3c3369499088a107c9a5847909423eb46ea90ad1bbd12866ff90ad1c1111e66758cd9292e338222dc099006202dc06981a9879e2cf204cc031017202dc6fc8cdd013237cc28490ad1bfa144c6628df101a60f2458740998442143c6e882411f5a37c4a5e8df71e9254b4626403188b600c46738e17013222fc70794d70f5902660188e1708b602dc04c82fd1c09026604c80d28063116c05b803101a64d643d6866d088a107c9a581a8810b1d3c042818b259900c601888be87cf1fc462941a983520fe430a853f05fa375a0cbc0a329f900c622d8099032e06a430a83f9044214fc0188dac835338041fe87a0832f1eb421e8457079e4f040238405016e028c1f3848b062255ac2e98197137a51841ef8b75172a3eb45d14197814628ac8f0940107bd02661e793c10f5a10f49ac866d008e10141ed9567269601ac1f694af08b23d8c04a80991f6206ac0d4886f032e21ac24d88ce88b702e46fc8cdd1bea0ff443b442791ee4bc21d9c17902fa046c55c849a872b0a1415b901d291a3e8c94283cd0cce027c18f85d30cd6143c24284c513b21de437442b780ee0f0459e41cb816e027c18f82b70412090421381ca856f143c24284050c2222dc96f41cb8a1e1214202905708360adc27884ef10c61c2419c8379133a257c0b98996815f1014242850f1fbe027c18f80f7016e082412083952906106c2138611167a4b7c05783d510c603a41ae83b30395109e05989848837415c5628e48872b12142778339133d0b7604f850f01ee02e416e8395243652f415b89d70a1a39fc64f93271cb90a1604f84050916517418886cf0ba6486c14283de881f143c242845b25bd0f9e1f887ad0146518423c4213aa0653a2107c789253d02e61f387df041e02e410942d398b6525c62442139c1e504462b40b985a6103c109841b00a650449418db30eb2050c788918b017237fc11d85792466186220dc41b18a1084e169840f042650449418dd50ec21d6410482410f523c4457490e91c2637fc28994bc842731446248509086a09041098be91896524c623440f881e50445938e0a881f10146288c530ae615e41e383bb28ea0eda169c2d32822446c70642d3871a110c2508c50841f0f9c3ef809f071a083c62b8053164e4a0c70b87590a1e3c449e88e051bb652f412082dd0bba02e2107c3e70fbe03dc3b882d3081e143ca5e805f041e4a0c3ac8f1127a236c46e981432191083e6248c45189e083c7958c4705aa4df2207c427101a314c7008db501e6103a213c4050af20f1ca5e83b7277213ec22686750b76109c2b48c52884f0dfc1fe8b2709ae3112169c771080a0f9c3ef809f071a02dc098848b28ba0c442e98285084e143c82b94bd0d5610b415b86c50c3e0b4c01a83910faa1f343cf93d11fd2374a213c0b7084e20346298e011772375a408c241115d203659387f185fa313a3b8c7df101a1fc46ec8c551b6e0904029928302861dc405c480d87ce1f7c04f838d05ba1fc462a8b271c291fc688d8ffb18911f7e06883e68fbb105c4b6461f82624ba4480921b0cd23f1c362844687cf02dc30f80d307ce1f741e587df1c1e271c70247df84422d5c6ff8fad1ba91f761c684430f86088442c8e0d0a1210d485691911c4238542898b208f87216c70743e7871a110c5648ce10a120f9a30fc0b701a6187c3bd87c3007e1f746ec8e1d040e3eb495682411c061db41e487a927822ba471047dd8a1e420c99f952d1c091f0e6728ce71ff633623bdc50f07e1187e05b80d3016e1dec0ad861f07961f0c6718db529a638023e1c2fd19be05346d8461f8c3e338c6da8e171c2a04748a0461f82961f0c17e8cdf07924f0430f47c3829a36e499f8db68c3f3394673861f19d51dee3bd83cb0f86338c70091171bad1dee3bd87c319c6385c99f8e148f870ff417e87a19ba6381429f8cde8ef7101405b83c90c024f04099886b046e2292300c3c9269652ec7e491a70c011de65e388630d2a4ae2207c03b0286508216ec31f0262103c28782dc881f04c407b840f090a143c82b8e4910761b74334868f1ece26f42778bed07a91dce0a587250a2a126c1bb896a8e4b140c0a589708d9f101420b840b26c5109e20283c717e642dca5d8427280e1802262c13525d645f4262466585fa34da30fc6850a5e293c7a58a4c817b113c34280bc8c13143439245df81e6305a2cbc04b2a2a55f42834573989e435c62944d399c6474c66f44a5804e33a223cc7ad080a0fc4205c28520210ffe9138c6280b73844013850900b636ea1f8c3d324a90f1638088868757381c17e8e18848b009c7084161a986467205ec3ab0fbe1fe423c4099878a01ac20583b92652107c8da405b82862f8c3c288bc804f17ec05b805b07e2091401380a504a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17342f892a1209107f6018913b0176305a072c5cd01461014188848b09260bf204cc0a700f60bb401885cd01461014188848b24b20d4c04c80e5181a34ec65588a9006e3cc410087b881cb346c0fe4099808e0f4404c40a780f600c42e680a3080a0c4423e835301ca04ac1b483ad014e46fc1ca43ad80620d4c2e680a3080a0c4423e807b01ca0da40958493075a46fc6fa43ad80620da409582ed080a173469290330ff60d941d6934b079211642208af4875b448c6984369825614240a5913b01760da41d68c208177052c284919111ee02fc9088783000245bc05d436982561424202848306d20f241d94483829614241d6d033017e1fea072c03106a6173405184050622122c072807a817f0ff478887ed017e136c11d86f32b2907f689d8c5081cb382c1768d1b0a06052c8068df329b23382053cc272822349204cc5cd01461014188848b14120f3c072828f0536498c85788d1181d01ee01885cd080a49641a9807b0a420264025812f1bce435c6f18b991152545204cc52100f60eb401885cd014610141888493092a49641a9809928222d1c625822f2926091c6248c470e9a315203dc3ad0062173405184050622122c1a9852100f6029c025812f1bc901ee6558de701e6524c743807b1cc1029e29083ad01ee00c42e680a3080a0c442458493092a49641a980b70a06185411780a72926526c3078f31048e07c424185172a9e14acace81fc8c2b32345938e948c1f173405184050622122c249849524b20d4c11780a72926526c12381f10906145c4bf4521917e0eb601885cd01461014188848b092611f41a980d100620bf414283ad19c64d546fa43ada1ae0eb466f8df127a646421d6c14b088610149a583c92a5a1134a1a8fe3296a2912142c2851bc90bf69ac87ad0ab21112142ce0b006233846f982fd1bfe0f2ca968e0d0a2e44cc9de822b1b8503962e6840524b222a49ac40318c2a187c07283ad0062009c7088e2318b21424095821f28224b646fd82850f0903d605b825106ca319c642824101e9039601880e50a42183c01388f90062185429080e50c1e0d940138ae30c4a36ec021814320864622312c0271986319c0a1811f02ee1e147718c848a4318541d6809f01ca00c4013848b026214842878e490c4e2b8c07b862502ca316402190070eea3efc83292831c3e1ed46fd4625a0ae143c20184410e6613bc59e841b07823e82290c6150062009c30f83651c32148462c461f804e00c40728dec8c2b03441d6460f804e37b2290c0f30a06052c8a6915102f90f962848e1082f3009c65880f31962399403d8e8a81cb039401880270a420f9470880431b7614240a18481024224140bc80d115c50f9601880271c22010c7118ce91b7608841f245218062009c1d6949301a22b8c6ee8dcb00f6316208bc5030a123b82072c3ad026a034404f8031016e039408b8403090a143c724905704a61b7437186d11a3a107c7b3852100963654a8a82b720f5045e07283ad01a203dc013803115c602dc0ad8597022e1796713850d0fba25c208bc0270a2a1c9470c40e5875a034407b802700622b8c97580450c2a0dac28680e50a1e26c47d8811681cb01141d68135016e03947d8907917b21bc418c801b13fd03960138031075a4bac0688ae3008a18541b580f7016e1794025860f0cf60394ab546159cd6331c03d8e928c1f02dc128804525d6009c4da899704823a4c5f0868501ca2e5a2f2c0b704a2009c2f2899706d63bc47638b27198d179601380b70482365c6428b271d1d14fe01386651a911486242850f0806347420791191f4105d6077817500bd0eb601880271bba010c674853f1c45045e02281330916518c05184030a1e082c72490571fbe3474371831d083e3e8420d83ad022e0f042908bd08bbb1eac06e45978286052c72241c7880a0ddc2208bc70e02144ca4c84f309ea10940e390a08ae70ddc5e387ea89af4ae436a8f4488f314342848cb287f30bf474c43e785fa34621d9c14b26561e0c95e407b80a601ea1cad227192d0b4e09482d3032a3a92178c2f100ce45e41b4cd2521ae3482178ccf105fa33ba169c0b7126a2cb471842859fe21aec1b485e481731e94130407b83b20b5c03d40af890a0bc202fc971148605bc4f74031816e00c414280af0172034407b839500be172462b8e0f1c0a14241fc86ef1b72376c99390e91b921ddca4987890c49017e1ca82d300be15a216ec4fb0ced017e16980f300be0f3433b85091c1a37546ff81e104120904a5642d385a6313a0ccc199188d0b4e16982dd18910e56025809f080a0f04a8a8507293214ac33684450c8e108420f88c5179e0edc2cb8f4b0ada183c30689bd09f213ec0a083951bb6090456d439585a603cc1d9878b0f061d4c7888b07048237640f0859885a70b4c62840b98096027c202848501a2143c7ef8394815f00c405c80af1be6142406880f708b6313216ec5131f2e2a7a0e5c0f309ad02be05c8df9050a00c42878dd101a203dc62680f305ba02bca5e81ca850b00c405c809901a20a141f38bb31c2e315c707913b21ae046c0958e051bd62f3c55c859687cf0a1401880d101ee0f9c23c80f30942382c26bc5090ced1286281867688f315cc62843e7850a00c405c809901a203dc025840507825454283866d088a107c8018051083213ec1f3845b81e6) (ReplayFast.packedGroup 6 0x1014a9694e5038e190c3a48695052a218c8234067880a173430b85f10e8e1d0c2cf82c911e500ce0348443080a02dc019851700ce050c0c3c2e101a5050e01880690a2e495405b805302b6335409c84050b9a553c0a1952d0122024c108814b90da22845994143816e014c0ad8cd5027203dc122886c80cf00c403480330a2e495420285cd0be2019c17082d280cf00c42e685f1245a01a4019851724aa02dc221954f03fe034c0d981a32a5a02440c38388806702dc069803103521b1c3598033042602dc029815b00d2110c66a813907e20f4c1e5873b0e7e1cc4aca82e7050a0b5c2dc81e925a621b40a1814b00ce24d4a2b8e3c85af15442f7912705f10a160348de7050a11fc1fc428580a601a466a80311bce0a1405d83e685a703dc05b805302b601a42218cd5027200c420285cd0b52167c072886d0c360f5c0a1814b126a08ec4578c6281cb00c42a880b700a6056c22185d9004e16a44368143029624d40728e3c835300c42e685f1042600cc2a88231245900ce10980b700a6056c034844319aa04e401884050b9a00cc35982d303520c4444e8891296a050c49a94571b6506a636384050b9a53d424b84252696539439890e703510b4e05b805302b6335409c80f7048a21b44ad89eb0e764c4c236805e848b050c0a5806707fe38f2019c0b700a601a401885cd245a17c40ff81b30a92068c0c3803301a5061e0298cd50272229a019c40506220914ac5888f0dfa125c2148033030e55744654245a6960dd49614213816e00c42e682ed277a1b6c100822b0be214ac0ff821301a50906484886c842701a41e5828500a60bc4213930d05a507fe05b805302b601a42218cd5027200c420285cd11ae0c4444e8891296a050c0a581ff12690846ac5888f245507f620285cd22260e2c0828487096224ea0f7c11f1b7901a603488be838317342029259062201dc935412f878e19d2082c4050b9a0c441c581d3096202669e7925480d300c42e6840500a602dc03483cf0f5a495459e84b90956056c04c40858f5a0f3c0f7934a80d300c402980b700d21dec1a1850f1efe021409b85732af2052420d931109360bdc483817110f102162e686e525fa45ac2f8822b020901a601885cd080a014c05b815b00d204dc097814906ee126c042831103820fc41c5922d0a3617c20e0c48708ae122420285cd2a9e01d42f884ad096206a6464925480eb01d4ac541498b5a1b6428a807a825f04dc05b815b0b9a101492c83cb26960f24961952d295e4f042bf954f06ee126c0428311071641ac9178b391bfa33ac6de814d1c35021644b8f83116101a605b805302b600c420285cd0bb20bb437292fd00d202141f883d3025e12bc191832f066a0c4448c88b511f6240c4768657028605241b582da825f00c405b8069010a0f4c20281fb0b9a1b942f8805302b64964046926b01330224188408d84e209cc147829906f20d02044c8991f0622d2042c5cd25fa08ac37285f1080a4dccac5888f0e1e14549e080890122023403d832f038221bc33086950622159c14a821280f7130c2638b0d0842111a03ac70f03a60a7c7b840698b9a4bf411586e50be20f2c9a583c9258601d4a9693c10afe159c318922f08b22c94aca4053806201a404c804b025e01ec0138085265e316402980431c3e37b46ee81e106ca08148f74179816e09440138e9f02f23a2c5b8822d0ae1026603d8027010a02640c5cc59048a50446fd4099806201a405180990416143c0144099804e01ec042806900622b8c098913f004e31645f28053004e442c8258e6905ae3a3a042c0d100d322fc018809900f6028c01383d1035207f45049359079e082c9b38f4b042200c403d8ab726b2151c1e787ad14120f4402380a3004e0bf44398423010a01a40c58033010e037c76c90f31d2108462dd8b7f16fa340c68989490a7a34da0d4c099035207f604c807b004e06941d5409980f6009c04c81fd04223ad4695922719390846120802710e60842120c0271a82504461541fd804e01ec04c803103fa143ca1b84a5281a37ec108c02724721da47df928318b107f60138dfb004e31640138b271c31026603d8099014607f410585bb004e384467480431bba081c1208c6a83fb009c6fd80271c2233a45768e18813301ec0fe8099091601ec0518027062216ec10883691c0e33a48418dfa86d3143ca964211804e386401383fd19d237ec6ee803f0422535204cc07b013207f6013840108060eaa04cc07b0062009c04c850f286e37b204cc07b004e026470c848b01460c442dd802707fa37ec6ee8241040e00fc683409980f6009c05b8d1f0a7e04cc300407b814600c405b85cd080a496418884930916026403d80d1009602fc1d2850700ee2f5205fd2a1142e111203dc09900f600c42e680a3080a0c442458353014e034405f8df52822314a05fc12b0a1217340518405062211f40a5913b017e470462640e5a39a010436140a781a2382c6288b271be5026603d80310b9a028c202831108fa029c04c812b01ca07f41ca83690b9a101492c8353244e2d9c65188a922463cc43b287b286d3173405184050622122c249835307820da45d68bca872b00c41a985cd01461014188847d0926122c053809900f604ac07281fd0a1249646138b7b115217c435983691a62448c3ac87fb1e3a12a401a90b086d3)) (q (ReplayFast.packedGroup 6 0x2b8c07b80b702b61dcc70c408b81a201ee05b80d30062014c02d8139006601ec1e883cf01ba2cf401383aa80f700c4029805b027204dc3728033004e02dc03d916b0116381c67488511bf5022e201850f05c24d2c961806b079226ac22a93670c5a18bc2c3829f0e1a056496f407b8066014c01384a51b7637ec0a68e1880b700cc0298031004e01ec02d804b28be026404580d101ee2b8c0bc85090a31026647c8dec811700c402d807b0096027c0198053004e02dc04580f715c6026415b80a7880612142878253070e444a045c0d100b700cc02980270116029c571805b0949029e0298033004e022c03d8031156e12947088dbb032a381a045c08b117d026605b815b0b2e256a045c07b0066014c01383cf167a12947c7803300a6009c05b815b0b2e27a203dc033004e01ec068818b004e00cc018807b00a6034457180f7016e0124045815b0b2e179203dc0330062009c03d808b07ca00c4019805300f6022c01384a51c2236eca998dfa8117100c24280490a1e36aa03dc053006602dc0ad80270b2e12947c789f080931b6428a84c300f64822019c053006202dc2e684050066027c18880490096531c04a808b012204ec049822f29364a1428382112459025602580d10b9a101404f831124b2121404992850a0e2c7ca73408b8096034407b94c711161734202809f0622022c0e9954f230e0dd404a80930a2e1a1a04ad4c72a9e012c2e68405013e0c4424481fd0be201d41e0850709564952045d35d01a203dc2e68405013e0c440348093011617bc942408b8096141ca2f94c7080a17342f8855901161a5414988d28127108405f408b80964d8c28384170e961a1c220845c80d316b436c851527820e5c2634049806217342028033013e0c4492c8053016e022c24288c5088601a409d822f29363cc4068922d0cce03dc0248313051e0a6414d869301260934aca4049a45a034479885cd080a027c18892592a9e024c30b80a70092224c2464069806217342028033013e0c44045848508862314335925900a602dc06880f700d2025404c80bb1e42197c14786eb045e091a05dc0d1227e173404f88c50cd610141888485016e024caca95750c2e061c2bc824d054253b47f6952b0b71026604a80d101ee173404f88c50cd610141889259245a17c4117854d1f1a071c14786931776024c59c40958b9a526c9b385130e0220d40e385a30e9101a606880f7227e1734202809f0622121422181f1012a553c04c80930c2e029c798822f0c3a01a2053c6670a3e159a049c4e101250266068913f03e203dc2e68405013e0c44242922d045e071c034c49b00d20fa454280f303c225da04ac0d1080a1734a4d93670a261c040e383d50c2e019c3a4857f0da61a54147893c811700c42e684050066027c188805301160254048813b045e526c798851703a6167c92a40918b9a101404f8091062102560198031080a022c06880f70b9a027c18880b7012a110c04c851703a604bc92a85a310161a1a04cc0b7006200cc045840501a203dc04a844300a6056c2e6809f0622526c05380990cba125c21280bb12b627b423189ea8177014c4844099816e00c4019808b080a034407b80952936029c2e6809f062211f4072809924aa1cd42ce40a78066034402980a6813302dc01880330116034407b80950886014c0ad8240812b1734202809f0622121c0a481d3025e115c04a838b0962239c92a409581a2027c2e6922d0be202c40e0408b806217342028033013e0c44029808b0886025409d822f29363cc4068922d0a2e553c0e9821101ee026204ac08b088602dc029815b006217342028033013e0c4489f80d111ae03dc0f88f310be208bc19484971f120254053c3e91c5a5044053409582961cec9898086811700c42e684050066027c188808b012312d4059922c811700c401980d101ee1734202809f00a60524aa7808b071604141ea9254811717344748149093602dc202809f062212244a380d1227e07c40e991872a9e247c91685f10a3e159c893866d098e105c05883750ad60beca58406983e203dc4b089f724da0402019c03100a602dc034813919aa00cc411808b0122034a049c4e90d0d02462e682fd079e2264462408b816e014c0ad803300d2335409c8031080a173404580f7048a22444ad831101e6177c23e8c510176314a045c4050b9a2adc17e804726b20f3c50487ad0c7e562c447925508423d6c4618311245a08c4175802102d20d02043c16512b605d44f34033816e00c403480530272335401981430122034c2e683d30796021c04585f11f763c8432f828f03d616d42ba84490042006404a408b880a17342a68f7311821a4a043c40507a60fc42e6925911320c4433588c50696137c30b85750126061c79885b9119a022c04381e925a60c0419589130935061e2e6840524b23e042f78f8d0c3a4f52049c4050b9a49642f88f8d053a0a3c14c808d01f20dcc24d8300812322fc0c38031016e014c01981432a9e01a466a813901223cc40d49255119a024c4968882835301a4029813919aa105c50f4187806202dc02980330286553c0348cd5027217342f880d30123110c20285cd030e4954a9680912b161a1c27488a30621061e202841711320c441a584df0c2e4d2c4aa4143880a144c0c393670a261c0403386db0da6173406987010a26) (ReplayFast.packedGroup 6 0x12607b84730b3900160688005045e08040588049028e11bc30284ed03b20d942998394809303ac23780b1071a0014059822f0402060c2f280490c0a0d940ec837700fe2bd41e384e8830703ac117860508de081405840eb81d60014973822f0af2060c1b383f90f3a1f440588041071a02cc84b804905f503ae00292e70f3a3efc9c5800481630014058822f040217ec07594c709fe365c28c860109ca0f62075c22f0bf6027c0a3846f0cae0f9c30084ed00724ec427484012a2a00bc1e085070a8e53ac07590e0828f090c9738c151e8611240a3851a800b02cc2fd8251045a08bc253809f0ad6157c12180050ce6531c0f894e114c100162af820107e200146e343f18486159c1b2855f07e210a41e380f315a240944cc43f18ace00ec854820507e2109c201848513f2392228ec3c10b8113569c88614894f0734068837b81ee11ca1a6d0811e810736068847105ee020c1a681cd01e60344952434da0c6151407992eb01a20d3420083c727720ddc24d80f713590d36975834d043f087c307434d80764bac1a685211e3a42a43ad837b1bcd0d361a685c086f7209c3e793810e220e421a6c36500763c74854875b0ec2209c3e787a927020e4488a8711094d07fe04182fa839b07341a6837b07820f3c2df8429043614c40ff882886f707341bd857101a2157c219cf4103c24e321bdc1cd0b1e17641bd80d103e229aa0e6c4330aae073427044338866157c2249075079a13fa219c3cf07a610cc83a8dc68947192c041854888e71424013867680ff00e402c807e8707090c270407f86ca408403f434d85821382031c03b0a12018a16bc32915310aee22b845d0c620a5434a41afa66e4c448b5408589820ccc25f4063a3be10d407987d70fea1d8c22690d900a20ee2030c7ad269625341e4907f0a8e06bc20f83ed0d9a177404282d68013113c1fa843509fa11fc3e687d30fb21fb43fc8f3b223e0ea42db84d508e6324c251800900160184031834d0d32193415d933307061ef428e862a8d8711fc58892448d7f0484853800324891abe97b89ca8d3f0f7c2e9805a8ceb19b454442db8bf20b6c554456181421582272cf43028f1e8c0a3440989ca49d2013c027081119ce0138bcc8ccb009c3dd40ff804e03fa32bc0271719192e0138cc88c4b009c620461f804e35aa30ec027170d185e0138d628c2b009c6aa460f804e356a303c027171118160138d7c8c03009c6bf45e5804e360a2e0c0271abd16fe0138c388b3b009c6cc4597804e30ea2bcc027186915c60138d728ad7009c6b74567804e35c22afc0271861155e0138d568a93009c6cf4545804e357229fc0271ac914f60138d688a43009c6c6451b804e363a28cc0271b1513fe0138c3689db009c6c344e9804e3602270c0271ab1136e0138d9a894f009c6c244a5804e368a24bc0271879123e0138da48907009c6ce4471804e30ba237c027186511260138c3e8867009c6c9442f804e35ea214c0271ae9109e0138d7687ff009c6d443fd804e36221fcc02718850fc60138d7887d3009c5c743e7804e2e2a1f2c1db04c90f8e1fd860687af157c35043b38d5e4c2a1d6c6dd26a64dfc0ae43ab83fe1da21cac26503fe1e9a1c4c12904322aea1c3c43308761d5a1b9c097015a0fd422784fd08fe1d943b587ed26663cec2db84d50b7e170485a84ff094e0d34217923081d72c8c3f180eb0aae461a0b1d43915824c8c2648fa101d22c5c4df8a47057611c458784e316360d340b1864b0c5e19b43348b130e2e2c6437d8867109a45543398b150b1e3e4c92b41639f4203a4523919f0972058c50f42478442091a1a3c0271acd0cd636c83e307c2490c10085448627113ca20911e85fb081ca9c849e85cf0dac17342fb98a2033c17bc0271ac10bc634685b885870b0c18842e78a0a2be2014c02900b50b6e36c837685af17342f89255072e12fa0c3c499030d0b4e276835b0d450b0e478825309dd051e0ec8146850b18fc24782531e1a13ba129c48f0d4e0c42126d3af1aa1091e0558f0b24a50916161931526ea23ba10ac7c907790216287808483d708540f5424184c60d1c83b421381e62a72108d2f92729081696c901323bd073e05081ce800b0784102800528e1081612181e104c251c43d3800d1f8107fe0ec80391f7e1e448ec41fd86d60d9435f41eb8b86471496241c1843e09920d9c5cd24b222a20d4cc1b121a30a20cac3650d7618120c5d2b52999061e3768377093637bc35b8b0082f304fc68d817586ee286a0b4d33f197d053637284b121da08c20a5d4e10d3e31520a4c4050b9a153cac5888f01e101ee237807b124e11c443e407b80f611ac4464143880a17342d185a908ee3e1c40a85f0825f00dc01f8c4c820b3e7c6fe410180360a3407340f58c624f72072c57904a9037699b8f4b209102ee2e182151fb502de11a8098814f3c7c2d84099956226242348ab48117076c7e2407b81de10b4236846e80b7028c245831080a713a45984043827a00ce2e68f31067617c2018c4050b9a084421b822b2459009e02980270066016c08d808b15c600c47088dbb008631642848be68063014c019807b0116027c01880b70176012ca638d95013201dc05340bb80b601ec09a80530066022c01380bb008637ec4088ddc81773244642820501e9026602d807b026a014c019808b004e))) (q (q (ReplayFast.packedGroup 6 0x3c1c2a881ec811b1474298814301a6028420b841501be14541588c4d20c60ef42a784ab096e12e418888ef011a287490242b18a660ac45b38b69034214862908cb88a672fc4475851f98b6316451d8c488563313c91c87690fa21d943f6803f0142204c1c88c45085a23ac9b2894509360ddc2af40df8a3a14c40a180d301be31341588ca3235a328206fd32f077a000401a93f9085a0bec908876b1e76272c06f8cb88563147c29841438a62050c627851d01a60e0c1e68c4d080e14cc050940f06ce0d0c24285610dca21fc16193c50bda126c1bb9271089a1f6c553876d0f3e14346638c8722e22b0a0a1c383079a313428e80d30a6215241b386e50db2126c1bb81430ace32ec286893682871b64372837d24b606840a184b5056224b45b7456786ce1b647c2855f98b6282c62c4549879a31342a4885b194115261e68c4d0a67271c17d45318a3a305a290cc7f147632ea28fc9c718a1147606684708173081c12180b88a37105c540451999da14243604409882e102227fd0cf248d0fbe32584351f3e081c27042ff8e02211c429861907de174c07382fe87bb0fdc1ee40f581ea2a6483d9284817321d405c44ed890a100c7ef9057083e1aaa272c22127c23f6a155ca250555136620f80a101ce3e8414e806d2a5d06f60de81b889ab0bb41b2834f86ee25da18dc34f0636245a264c12719d5123e91c94db0ed111ce1c589f28853162430c442781a2192a058c0b10e4e1c8454543f19d923b74a918d3a87cf0dac62d4233880e02841f5894b04a613e20d9c18b28e63cc20a6c85b11ba1e04626411f87020fd48ca410d97e2305a081cc4f0206311206fc091184e105c87f8c7121ea31fa034c00101be0f0493d8b4d2a7e547c03884070142290428a94af128a1ce42ac85470a9e3d3403490eb1e9619d43f18ff50bd217ac149829f0bee05749a983791ed6043417a40df878249eca9f951f01be08cc1de40df8782101c000927b0142037c88985cf2a3e14943f182932196438482485590d2a50e2088d049083e044206fc001078249eca8f840707d601a406f904882231164a6187e281bf17c4334919e80d32d342a3854f1e9a1f8c2c386451fea0a7c454815c8003101c04885cd06fa496406f8001078249540348cd50272287a034c3c124f6109420380a109120e2ca5795648003037c20385cd24b20df40008489090e032c87c8069232e046c5a78b5d02062d9a065c37d0b9a028404881491e6205342f8400181be02440008c19184a308c613812102050006050840701be0df4405811f29ea1734a7286a920da0004798922d02921cc439792888003080406f942d06fa53d423e84070b9a314c08f94e50de60444000800b015a1d9478787ed2752317c28180ca823f0ef42b2906c822353943798111023e32840818c60823f140497887650ed61fb43c4811f18be05148b784d881bf0df423e85cd080e024447580df002e0144038806f01864cbcaca861b0de63dc479883a5040210b40d98111195614241f3411194be044465041b39846309c088c503023d037e20380a1022206cc2ae854f084e0a6c93194af16d607c493d80de822323ac2e6837d07e217342f88f310f7e024400d804d04623cc4019832526de04440629594884f06cc1cd832a87e3024c1d243e7a52a32aa1ecc0711e290e564628f388707290400280d286cf4acc10092710f8a1da41f587d10f3217c21acc98f131a11944c943138266245a17ec4070922054c44a42d587d65392128c4850a1e1f12004c009213108be17e800d211908b628a87c4840b101c0508944840728cc58092f5159907fe2e693f91f3a14ac79885f104021acc91c876b1e761e243b687a9007e10140ff92a9268211f41be849683ff165c6598ca100e2237a0c5d20906f9060e00284a7091d056e15c828c828f0f04038804d1252416a09dc07901ed047e1fa831281d70d7c078409f88221a7204ad30b05d60d640644091819a001203fcdc71ce20f8c750404980ee465a002c04900fe027c2e68005063e0bda002c0050c2d0126002861700fe025403f835301d6101404f85cd062211f4024925101a202442a240eb82421852048d1cf2066157c3ff80412199012603f85cd013e2314202869d0092151429f85570e9a1382024c4050b9a4964a93818a800b001429e80490a8a0344025888b265e155c93681f108e203dc07991d30a3a25e2024c04900fe10142e684c905ee0244068805b11d244fc238861502b6183c48f811f06ca01e40a289e713ca3ddc16a89e103b215aa03fc0050a790126002853d099203ac024807e81d704ac090860f0b9a027c202831124b208bca4d922d1e62187430a81d30cce147c883404988fe473a002c0490706155c2fd8251000a13841018a94809344fc00285fb04a2034403f80eb0706012409d80830aa2511c1bb80f7093603cc4cb4049a5d603ac89f811b00fe012426a82f681d744fc0688049071a04c422183830bf6094407b80ff004e266a059c09f0142192a058ca6f0e3229b203fc0d108e10126068804909fe531c1bd81fe8093012403f84e1182a155a03fc049000a03442fd82510a8a531c0f894e1172e13b46e3820314a1012606885fb009203dc052807f298e0dec25140498bf602c42c780d1010603dc024953f00fd02c684584e080ff09440798d97133d) (ReplayFast.packedGroup 6 0x14742fc86e5183e21fc24d82da82871954237408d88020f0420c406780ce00f41118127015a1db43d48365011a43d407ec3e5190102360008c5880cf1474176818d03e2235410b823114b5010e03480010a3a019c069804301de0232021c36b093633040218cc681df046c07782fb025214c2077c5610bda3922046c51d00ce100c04680d301420e0c100800100d203f42428561035e0b0c2f585ed01de09bc10195790b164bd457c8afb0e4622ec66040fd8a3a0234000806905f603f46608cc7008605e207ec8e30a164bd4514408d811a14c2077caff25ea28c2046c0670a1e0bec10080690a3a04a4978876d0ed61ea43c4808d06d623949d7814101de098c11d841701a63fd40b18f55205d023603380010a1e01a428e8cc1198e010c24d817880cf00040468cc700d2330470d8503008624dc046851d185a01a46608001198e019c70d850301fa0fe420380a10a2e105c0a185eb20c20c4402d816b095e2fc44924143a4ae20fc0f888812522066c0d38375158103f60008cc700d233047a794f90d2e3d2c1498291190e149412782430b26105c56f408d86d6000403484710142101c4a2808d0a1a40bc57c408d9eaa0ddc7d883311e061434498841728724384560406786ee010e1158c87182a31d2020cf9f1899000628e80d300d2173402185f50be24184295851d00020d4c0208bf100a6553c202925901420df404692551f3a313431483c10aba0e5c14e8b5301f9010e034851d00020d4c0208bf100a6553c20285cd24b2019c23880a106fa1584021813d0a56023492a8f9d189a18a4a3383c1072e0a745a981f101fb52cc53c408d8142105c1a584df24f65632033c51d01a6019c37286b300d21474000835300822fc402984050b9a49641be824b08fa023429585ef01fa0de414791c91f3a313207ec35317e210142e6925927aa12343d78a02811b553c798822b03e222846568dc708f22842033c51d00020d4c0208bf100a6126c0ba405386a610142e6851329321c0428880d300ce0314050837d0ac21b6c27988c5027a014c7f692790882021a020c00106a6311420285cd24b214740598b4106220d0c61285090242010428994990e0214448e58067076617bc36d8c1d0086284c60f404180020d4c622851d01660d0c612812100d230a42e6954f185a0dac3428aff14620ddc19992f50be90006238808d01fa02342388001189a0df420285cd24b201a428e8b41184e140c0208515278252142d688eb0ab60f545df9061188a23540a28a3909d650ec9328a7b12fe41ac234866115050106281851d168211f420285cd24b2309421a86bf183212542498143183e04ac8e686c30082308c60d916d256a1cda0a1c51d277a08ac0d440fd8002313442d8c5101bf145436c8366811b11c40008c4d06fa028420285cd24b201a4aa7808d01fa386c6608b6f0a0644cc06f8c7511d644c423989f317e2126c1bb84b5143103f623880690002553c0468c4d0a1a037c4758c45140e22e465a40df989a145c92a83d5074e07fa046c51d1852309c6168503117101a628e808d078e01a495d80d280d3023407e851d01a601a462683c728f215dc2be927b295e14c4ab184fb01be050c0a094350c7e48940e8851705f604a492395330ed631143c48f3b029e4af40bd868d06c61d1435986db2682379a0e8c08d2ac614c428a851e82873f24a5780a109f610047fa91a906ae1164318842527920c4462285bb24fa1d94a9982fb0a2a14840088a07198d03f60469563078e1474287851301a60bec0389479081215f47fa853b049e0d5c04683c70a3a034c93d845301be028404f82991f1a1004ab184df062244ac14885bb00e210247fa823b09c614c45ee94790a26143c27d814329da2f5c2dc8c4d086a03f20a1c51d21fe3134a999457188a1acc18294aa81fb14742d2865f29022f5c5118af7189a04fc643820d060a31d2053c0a1080e0c42046c51d0a62050c069808d0a1e144c053829d051e0a64319827716de52cc07e869306f22fc41b581390601029e0a1808d0a1e14c4053852b0a9e313498682fa814f0a9c0a1808d0a26105c0e894ed014e1acc10a82a505263c8478342158286023428985310fca143c28e80d30142105c20a84fb03da0b342d88549062223141a5821508fa31344c582591965029e15381d129da050c20b80df011a144c287851d0a62034c050809f09f60e542e682fb202a0ac42a480a685630a94149806f1e0e52041de41d18286105c04685130a1e147429880d309f616e42da82b1052601bc0e8948105f60ef633783bd188a54cc62642b18a3a14c40a180d30142023404f850f0a260a9c20b85b9056216d406f853317e215241ca85f3067612722a4c5cd0e51127632f8f2126260a44492849d1e62093a24ec5ed118a461c127849d0c910ac6a0b88ee854f050c04685130a1e147429880d30142105c20a84fb21fe154462682a7221e0ac42da81b722b60804115927127ee126c1bb876b0f1205ec0a080c903a214cc09e8a1485630a9c0a18417011a144c287851d0a62079c790830506ee4fdc24d813f14290a9e2a88143082e037c04685130a1e147429880d3014216e42d881c905620a9c09e853384160d4c39442b18aa20c14444822b0dc216343219128854f4fdc24d83771429037e154829705460a9c31d867b2806)) (q (ReplayFast.packedGroup 6 0x10041e0843d07f614c40018067057a11bc038927b020711640748bf481fb019c12a40af815e14c205ac0011905003e62c8003816a11c4050840501de017400194c1079a418c25591130ba604545a383de80072d1c29880b501de11c443d80670006003c5f88c4501561d943f680fd05720f040818c5281fb019c5a68b5f10262da2007c0b501de11c4050840516961a7a001c0b501de11c405084050a6221ec000851d03e2000c34f867f0c6e19ec5b68b55046a42cc46c400380ce2fc462280ab0eda1d943c98f0f18a64ea4007800303323152077c42d0a6221ec0778a5f18a103be0338c52815f10b405740b58a6221ec2168040815f21ec7cf409d8c5a175a033c53100ba08842388067013a0f3462680af16ae3142057c067013a0f346268f9f085a04bc02e856122d616ec057409d88062edc59e8c5b18a242b402e406780ba019c09492f10eda1dac4158f3b013a144c62d86b70aa6411204ecae100ce4bc43b58f3b0f121424238809d10b631341e080b500ba42b462d40b58252100c38082fd188a2e1435987470e860d8c164817b0d2a050431782d509e9019e2388067013a01742018cad10b2313405a8a41078203bc38082fd17e231f405585c30eda089441587a918de4e1c78d804d0d6614ac17f875d0e860c240629491046503be656847919660dac3428af91eaa22ca05ac05d00ce32b442c8c4d0a26105c05a93371e960e7a05ac067195a144c65986851159019e28e80d30a1e017420185610b76019c20c83c1189a04bc12880af8d663f6a033c09d0ac2174c0508067035e1214287805d0806147420c83d501ee02bc26083970d620a3c14d8b6b03e654a2057c5610b760284242850f0806046c055876d105602bc90f8feb016a0ce478240b5802e4bbc59b40af8142143c20184851fbe03040a98137015e0e641958950815f143c8b5833b1255019e287851d27821fac06980c517f6019c057409d98b2017462a809d17e202ac3b688372306313402e954b08e231246238147093e313a04ec05d18aa552c2de809d014602d43b6882b0bc61acc10580ef00ba4ecc62685bd0bc214ac0008c4702c20c22077c50f277502d697880ab05f6046c287804508e247e4169885e813b027402e800109f6143c28982fb025a061a04ec05d0002027417d93f725e21db43b2882b0fb202d4123917f27063e54295852f0af231a4626905b0782322c1ee9135188a11348fc40b585f64bc43b687c710564fdc02e80010a3a32fc0b48c91189a065431183650d760c549cc8c7303ae09e4295804d20cd027602e809d22d6415c359811b048e02ac312876d0ac220ac8de409d8806000428e842d1f3e313421e93fd08320f0420782370a3a034c2428fcf140604dc0a9855523f1023607e8c8280cf0bf4156813680bb000462b40438d5a0baa009c5d1014d0006624851d0002010c0694001811a0534033800105f608ac100805d0026050c65c4013a8fe1db43cf87a90eca19e400981f70c9d0176046814d00ce000417d80690456027428e8c2b184e307c2e3847f07f602d4095805d2a7e3132021c08d029a019c17d822b0a3a03bc02185090a2628a409e815311fe217a033c14d04020234033851d183631bc0008c7300d251fc43a8dc700861db43b288310f3e127c33c8c6d002607dc638885b26ce0f04626414d829a019c623414d8a620534121808d05f6081ca3f876d0f3e19e40c087f3000201a4876953f0aba0134a448a211102554480a84f71f422a5c4c2846915210536046800105f61474615812928fe1dac79d850910b63134876855d085a4abc254414388fe053205ac51d1852308c89c87e1093d023604683e70a3a000405a8069185202346168143008620f407b86850bbe277a05ac001011a02d46268143040e00fc93887690fa20e4c295804310920b6a0a1c0670a3a050a05ac001011a019c28e80b50287306c63a8a3b18e502d604680691e322104026855d2a7e3d8436490ed0002147402188850be644a40a785f903ea17445a18b6d127e049c9828a2e811b000403480670a2a1b6459a80b5189a02340a190ed0aba3c64aa441438a3a306c6e38c7318da171c07ec2430ade08ba05ac0df0a61019e034800101fa019c289816b031a0bec05a8cbf03e2076c2848a80816b05d40b582fb0252059c03380fd02d60bec9b3818d03b607c4284851a80cf019c0c6851d016a08c40b140b582ea05ac00082fb007a08640a18bdd015a1d943f6876f01fa06340f880970db602d46428c7f19020fec23f850103b6231c95f8a810fde08ec20b85bb0bfa2b3c2f892c1150d02d60ba816b00020bec01e821917ba02b43b687930eca025c0c690f5197232fc05a8a5f011647ec216852b189a0e7c2f883c10b764ccc654414382d6000417d818d03e2112424b862503b611fc1fd88c7028505d628e8c1d000230ac60a8c2881fb14c40b5817518a22f7410c80fd165d05d601e816b031a086400082fb198e02d45ee88db015905ae0008c590a3a1374238816b0a2a101c36c8b3501420d9c626817500b60c4487c8bf1090e122487a8b59232d05d61f584c3097e046c90290f516b103f687a876d0f5203f41b58c8682d706340f880670a3a010c0a7816b11aa14746168583185105ae0c681f10432296c0ed8c5482c706340f8851d183e0864a588a5a829f) (ReplayFast.packedGroup 6 0x8492c805b2226121c244830d005619842b186950a460a5414980db045100ae00480191016012c01e840508320f3c1cb92888043006401e8405009600242e692592226121c2448021079e14fc015839b009100ae01e84050b9a016c002864b009616b42f8954f0dca12d4258866521da07c44504021880a173488993c124aa0524255839e803300f40258019000a008483e83ed01a5008602583c1007a0064202953f000a002401083b9295e018406940198056006402583c120b6152c0268507001200f49e080dd080a559c03d83df00d603eca578ac08057012c00c804d0a0e0f04004803d080a00841dc90e101d200ac25c80888057495401e401980960f04004803d080a00649b18066803301cc1dd807b0afe00640154073802e01cc1d190e1216615fc1db407baace0ee41dd94af0afe0f7a033c03d00960f6c069403d809600f41e084010a7a002424c80670c9600140c18083039a418c9dc807b085d019e0258009007a0694401403d807a000429e800900ce163c07980f70106192c01b93b10942136a033c03d000214f4004849901fa019c25140fd807a03dc000804b079a03562e080f30096002430b844f1f16192c4dd932326c500f62e0804b00121eb499183cf26b214f401e858f258244dc30b403d80964d64295853d0a7e418c2a78557068e086c25385bd0c9600f48fb407b87fe0f8c1fe404b8a8a012c069804b0c96002430b850300f60d1c07e861522ee17041e48a0701aa187a07ec07b068e012c325810307a6035407e8107880a173402d40fd8c3e0dac07e853c8207122c051807b068e012c32580090c2e1874303853f020614ac187853d09c2037c43a861f10d21bd2081c04b0c9600fc1c987d70ede4ab4270407b8096192c03d933f0a7d01ee03d86150096192c01f80090c2e0884054876d0eca20dc3ec81030b82113c1fa87510752155c2b687cb03d20f4c2da41038012185c20092c3032e0f2c0fd856d0b7614f430f83fb251901ee025864b0012185c281811d22ee170420091410a7e07ec503861e8097034407b80270012128430b400980f6151459e83cf1006192c004864b00f603442a28485080602cc18885d30cd6143c32580051fbe012ca6082b71f460f7c82b9285243604d4333857320e6135c4ec407b80f6192c068807b0c96143c000800f020e495407b80f3020604c409a81c70d0209ec38087eb257203a42d1815906ba1862081c00101e6040c939875b0f9e00ec086d0bd20ad041e08183a7071a0f5459e410380f6192c081850f0b8214fc06894bd001d040e03d864b000a0d1c0688433000103f650684e080f703f4000803f0a1e040c29e877b0a7e138410390dd1f3e0d1c2168343281e553c7bf807a8207040c2e080fd07ee041c29f856f057a1382083c0010a1e100c170410381fa0da400040fd807e143c2428079001e4f143ad80f324e601f404080510b823c540f0853e8023004486d40ef9672243c07840d58a2a0cd420c40bb89822f0426340b98a1a22e205ac0ff0a8902be32f86948157096c538406789063e2c252405d8b7a1392020c81b10c216f4120826304c20fdc301400f81a60026002853d094e0d1a001c1e120ca407c0e0400188e2003c628853100ba0004626800f00ce00249fc8c531892316423f800321ea311a004c5fb0a6201740008c4d10f6019c5a48c53168a312423f8003188e00f43ca8c5501ca313c5ee83728007019c6298003009a0c24283852b189e0e041fa81ea8003000462b8531007e312400490dd18a90026004806718a6003c628847f189214c401f837f27f231641fd89fc80132d140338c531692003c628853100120f64627400f8a62003c0978c4d00ba31242e18b4500ce314c5a4849910f6147405785350a5a49c47ed87651e1e0104622810d140e4a743be810701aa0b62020c05d0a6221ec007812f1892170c6268fdb0d66000c2459353045a312c1138c5a801f017462485c316962d1c020853110f6101c00180670156311402d85d301ee003c02280b507820f0c06e9438816b4d4c09992e504fa03648c086f08157019c62992490eca1dac1338789189e3e6c1e093c118b501060008c5718b202ac20380671892010483183cd18a6311c9dc83e318b501060208c4d015e313429a85370a6204bc0558c490b1e126443d80b9141a49c405d82b506ca0dac3b6879f0cf248d40c2931d10ba078a057c53110f647d2055cc490a6221ec62c8c5527c631341608c15188e051c627408d90024d1a007c40700b616ec001800f105a1dbc9fe80aa801f17842f1852b0d660e7c20b8e3e800714c42168003189a49740018c4d0a6210b481a87d70ede04bc95680b48007000c000800f011a4e6c661408d801e000c020c5bd18b1003e0018c59001e01041e68531000202bc0468cbc815f01041e6800f18aa0b04624404180ce314c0208067001e0e9c9918001089e03dc2e489d28083019c00783a72646000c020844f01ee2b8c4e940418a620884020852b0bc220944168f430ede51f462440418a620884033800f074e4c8c000851d20b60e8c01a903d0eca099c62280410472113c55e40418a6203bc00180450a3d003e62784010a62000c0338001001e125c65b80710442010493d841f02050106298842d0081003e057800e80830f0402040af81de02bc62680fd0ada)))) (q (q (q (ReplayFast.packedGroup 6 0x415c8b58343026e1b74988833b19ee24aa073c00f000a03841e08407073201f43588485053a52cc19580c109e1030e002800f080e1c0417f80c3018a13d427983eb01ce2472074cf310b9a0cc42f840e19482001206ec1c90b4a253a020c22122fe091c121923500824e143298ae92601035e286817e81ab001400784070a1e12141614011823a0042069c77f1dd1034651a8a30819f174c21440bd9cae141472e40b993be057c4d340b5852a459a059c00f0e261a9c3cb40a38c7e18c43748fc72a8502860028413109d0236079850d0a2e275a044cf8b1db5021e4ef89810b2a2772009c005092a004a042cfa90e95020e2ae854f03e101f600280cd0055014e22f897c805b260c235897e8057001401580cf000203cc07b813919aa259a015c005019e000400c802b04ee017c03b80f700e60404a0d813f01e601f2015c0050056033c00080f7039500ae00280a5005a033c00080f3005604fc07b805300fb001402f807702a619dc4df83c112e6039c0b683071365014e002802d019e000407980f7088619dc4df8005019e00040798153082e217c4e6897302da11ac4d9824913bd00ae002805f00ee09dc015941b0036039c1468df2805b00140158df3019e03dc00080a502722e7c07984c512c6384c1e083cd1bfe383482c95231c1e014c708402b800a00ac002807901ee03cc42d807d174e2ea4262805f1c26384403b8513153a11346e1802d01062902016c00510be1c1424881530822046c59f81130d46001c06b8319062e0dbc155802c8107215491c848f0eca507c3ec83c704da4f4a03ec0f3007e02945cf813910aa48e44b187691f7e3c7481693d3078e507a03dc0f3041d01de0028491014e054c20891f909f208cc289835b16b501ce00294b50886033c07b800101e62732035c96f139205b44d7406780fa01646f8405f801e0014067805f0922019c07b833905ba217a033c0f300010186a70897480bf00140a984110192008ca0d80cd00c204fc002841116ca054c064802328360c6c08d80cd00a2009400b80cf05fa0d4c2488fe104ee0b7c19180f722c2017c0338cf725c220f414081d724d2000401b90d104421722033c00523f2105c559405f800a054c13b841109223f845b282df22c20324011941b0646029c2e980cd00de009400b8ff506a6017c42f84170c3216249708cf71565017e0028153082203240368ff51fda18c47d0827709223f845b282df22c2008ca0d832706420c8c18d811b019a009400b8061019e0bf41a984e300be4b8467b80f7000203cc033405f81ee000434782d103ae017c03580f301021d6c3af87670f1201cc90986091dd501ce1268d3e80d708849344067931e25a40b6898680c3003c002849104ee054c208850f25be0c7c8fc88450672174c5b2831309d9017e07b892a80970db47e840498dca0c12023c005001e143c20884851c92106c36e82c2807b0014015c0cf0001009e09b90568043033c0024019819a0012007c0a1000900261109164800f021c0b2805f02e205cc4b54005803200840048001000a001c201800f079e1eb49ac84190cda144c34780b90c3d003e004800f00010086002853e801301e41bd4005800a0004004800f8a8a03441f74009800e1ed41e8861f068e42b42134005800e1874303800900f203cc00780f7004217047e680590166192c00283470cd6009c2a294c10f6a0f3407a8bb50c3d009e9f691de804301e407b800f01e6187400483c71e2a42dc00b828d016a1b9a003c007003200843258005004e185c1a384a70a7a034400091df271e1f5c2e087631e2a014486c40278042192c00280190012001c07f86170a7e0d1c046830302361f4c0688f3b0002298c30792d71e6a155a010c007003246b430b401980120bda003c00905ee1514003837b00121eb49ac83cf0cda14ac222841f08424d2c20286170b82138423f838107ea113c48a83110b9a03841a340078c2e151400781a50f5a4c8c02383cf0012001c29e85c1068e113c1e88585161214fa003c53d09fa11fc00787ad00124d643368445084610840d284a70c96025c003811b024a170430a82af022620240a085b6800f129c32580970b7a0fec00787ad085a069485a9195023e2014003876f25f613a2004c03d00960064a60840520c6002407286070c3a185c2e08557089e474c00087ad264624cc80840198012006401080a30166185c2e0943d0c29008600c85c1005614fc010804b26b2145427d80090002016430b861f07ea009c05e402b809600849ac800100320024015864b0c2e3e2c2e0402b80964d6400492852646002407b86170b82113c281802713a10086025803d004214547a5802b00921eb40008061009600641cd80d480c3012c01085151e96012420b83a08093012c01e8515080a12dc205803d080a0024147829907d20de4077402b880a03dc3d6940120220a7414780f88043008400c8009009600f42028419079e0e5c1cd807700560fac2e984bf250e45f402483d7055219ec4fd4049807a00ac2e980210096101420c839707d612fc8be8009242e4a1c2ea839b003201240309073010a187c38e80f105424de2030c04b007a101420c839b072e002436e86870b96068c495821f068d01268be85ab2ad64c0c15d86dd08564a04016402b809600f42028419079e00641cd8077072e) (ReplayFast.packedGroup 6 0x1c019802f2092033c95191a91fe900ce002935901ee014c0668007000200cc03080930a06116a049d35900a6001c0008ed51da2564c7414061806e42a470a81e11e4a3862019c0f7000203cc0308d3300663512030d02d0eb21f6403084a11a61018699881091a9100ae002935900020334015806100a6001c0498503022e14241f84093a6b2000407b845a80c300140298007080e0f04088802e80a74d641e680f70ad20002012c5171481005e00b897e803711b42338a72802f014c4bd40078036039c9ac800124aa0f040038061002e009407b80f3005a25ea012c001264603dc00ec0f312fa260c232897e802f0014007801d00c2001c00d801724aa0f0400c94c101ce4d64000840703e2220449f84f7009a0c2421680250a5202241ef80f3010203fc3ad80b7291643f2044c29b01f5009600292551f2603942e9874b014e12c4a61401d800a0094003801b002e49541e0801929824d642038201003a07c4aa8893f009a21ac17680890a4e07240de4089801e07c402688930612220427b893f2aa2000404481bd038a070c050861b0846174c4ab4089831a1c540ce80f301fe02e200ec025003233dc00d94c1000e49541e08019004a024c29389f5003a0e9421680e726b202240004061804a001c00d925507820064a6080e726b200040eb80610126007429383a513ea10b40a58089813202dc01b808921523f3476e40938402521c67b408984423b5a030c01b24aa0f04a6093590002018402c81e11c05018600281d7004a001c00d801724aa0f0400c94c101ce4d64000840700c2235402683092a2610b404c82f3011202bc59a8aeb012602de69e8d451a661424079878c815f003c19485e706624db2044c00f000a075c46a951306121d2c9e687490652179c04487032542108407b8311050218348b089f5028234f46a290d51a650266002800f2a260c2400380170036101c7b0843d01321d2c9e684b10d4102660268025002e006404c86dd12a6419a04cc00f000a0c2421e9513009a009400380170032006c2038b350e860f7c37e818903624c1c0dd409393ea149caac800f000a064c871880e8113003c0eb8613067218440a583092a26179c9c484210d9501860008037209a02a2012c0170032040400280170b9a0df42d6889e800f001400d801724aa0f0400c94c12606001c0c586d30e5e275423b81010a4e51ba003c0e70036005ca60930300324d6400080f701e6009432f89d500c208d4184865f015e1cf411b833b0dba0c9422286c5016a001a030c1b719ee0182012d3590036530400c9303004a29f408f800f002e006ca608025293e0b243a386fd051e198c53e925507324d64000801901e603dc981867b046a20648ad93ad0c92108419c89b31302096c4cf4025a6b2006ca6080190612044a00bc019003653049ac8001002e3d441448f4f2a9e02fa00bc02501ba005c0449359000203dc0798098804b006c1e09254802f001406880b70032006ca6080e726b2101c007800506521c7433e89231ede03ac07880c905320a44aa88017004a0e9404981bb03720cdc11b80cb21a5024e0028017074a03a411a837d0b9a032c04940e9801e19a4798838f051612cc19e40d1816e006400d94c101ce0ddc7d8832d01d20cc41418269019e03744a08acb036e33da067c00507824124870927a816f001400d80b70782290205bc00f000a02dc9108019003653040739359080e037430480f904d2250406780f101a233dc11a8aca81a3003c13480cf06f20a3c7d893a5009a0c24aac81b70312149c97a83df13ea522c06840cf86a20d54067827e81cb07244a040dd8036039c9ac839f264603dc4de40b7803653049ac800101ee03cc044809920b6558204cc0e71c36006ca60935900020f0404087590fb2026407f856d2b12382204cd3311db502260738e1b0032006ca609359000253840f0905b1a9e0f0404440338a061e3200dc005019a026400d84b901f9006e002935901ee02640738517027e04e401980f5079a418ca9a80e5022a0e7c11a801b002e4c8c3df80b70b7216d417887410d121cec933857b088a0cfc32380ec816f4c8c28b80f701ba33dc05b40f5a6b203d408181f0817303cc05c411f836e044e5fc80008207105c82d40f5a6b203dc04c813f0066000407a8417074503d602680bf846a33dc0798060813303f405f85cd01ea1454073935902060f3483180e5046a33dc04c85b914021d04933873b068a346a04cd3230132037606e82cd0e6a250c0f640998b9a33dc11a80f70131040e07a80bf0b9a039c20b93590a2a416c11a8cf703e2280468d948b24ae1d04933873b068902fe00280f50a2a029c2108417017e4a8422286710cc6416c9ac81030b6216e411a8cf70af607b416283451135040e07b800103e2495ca4580f312cd04060d9800481ff27744ef859113b503d607a80fd882e0e7a07ac00f000a101c07a86350c8218f41ef856481eb001400780fd01ce4d642038517087e03d41e69063022a4044147829b03da4fca07ac00f01fe4cdc07c901104e209cc147829906f203c414d81f32a2603d207cc297127e44bc07c40ff801e0b5a07ec00506fa1734255809281cf039c287807c81f70a3c0f9923c81f319fc33e89f51672304a07aca99046a0d0417a40e7a6b253040738309250a03dc015800f00be)) (q (ReplayFast.packedGroup 6 0x11a038c07109cd04c628784ec80630524018411f800e106a084c039081d03de00c959081a700e49dc406980e213ba010c02100d1033e0388152818701c47ef40a58172496204ec0990d45021e0748c0a80c300cc03083be810733b40909454809b143c019806d1f42024c064402f813a481c223402d935a271438f89c080571e247fc401d878e033a00bc41d20c9002614e94b2800f00240108001000e53840f88c10800f00640168021000203cc01590650eb21f643b0875303c2013400b8009000e14ac2cc859b0ada1a14084802f2662020c68a801d1a19020e010800101e641943ac87d900b2423c00b8d12805f005c685402d8032008400080f3005641943ad8827000e14ac78d80070aba005c673402b8032002400b8ce4803b144c0614017802e008400081e1000e00ac2ae80210002002400e80371c3a176c701402b8012005c010814a803b002400e8146802f005c0178021000200dc0048007007200ac815875b0ece40f470e402b8aba151c2ac8dc7175e2ec48358155015e045c08194151bb2387c08d90f4802f00bc24c80090042000400380f7005a005c2168397073a10f404180f320561d7c4bc802b0ff224fc0f881ab20c216ac10c8e73043a11ec2a589a51126270497282b30c42270a041c0f70002020c8cd4017804203dc0178001014a002400380870106034c372916b01e625e41e084170eaa005a012c03704320092069c021000e020c07b8001018203cc06940c18a2a0302069c49b069d03068fe86d9285d021e0168021000200dc0438e7328460302043c0d30042000407980f7005e0024003811f0a2a1b7425f84870262021c47a845882634a242d58016823f034c010800101e603dc00480071e96021c08f804d2a560e8208fc00101e603dc0f8897d08c225ea043c0090042001c04381f11546115c1e08978810f0024003804d0a0e04c40cf8527010d034e010800101e600bc01b90570236440404040c1a5aa02b2017c02f078203d40198021000203cc060402f800e00bc2ae8021000200dc29580d3023e242c6ff411f806e40e43ad87670f1e48446e1821903ba3752069c007005e1574004852b1b8e3f146ec402f805a0084000800901e600bc01983c101ea030601080f70012001c03e8fc912f203040f8402f806e40ac3ad87590ece1f649088ecb01a63e2c76f805f1c823a24056402d8042000496a9004804b00bc5974009800e153c8318021000214ac01280f325fe37240108001000e14ac0128009005a03cc97f8fcd20c6370408f8dca801f003c4914005840a0012021c00f008503ae00780ea814f029c0024095812a00120abc5610009051e0a3800482ab003c33a409f801e027c0024153801e094a0a8c1cf000905260078148829f003c313414d8cde00120a1cbef000904f600789448263003c2e5412f83420012096c55b000903c600780f0803f003c00f412b90be0012092c00f20bd047e7be8004822f003c1d74115801e0e2a089c00f0709044613b80048213547c002410386fa0012080d1f9000903fea3c800481fb003c1a140fba5a2001207cc1e5000903d693d800481db301400240e9969a0012073c1d5000903965df800481bb3fd400240d182ae0012067d2bb00090336007832a8197003c19440c9a43e0012063c00f220903160a880048183003c0d640bf81920012037c06f000901b603680048173104c00240af801e0c42050c00f0615019603280048133054c002409381820012044c0c5000901c6208800480c310340024053818e001201cc407000900ce0388004804b00b424c807d000a00b424c8033079a0092019c005079a00cc01c94790f6a0084000801909a500e600385a1079a008400081d90042000407980f712f100ce00c906319ad00b6002801920c60f340108001080e00b40198cfd01e64ee407b84c51a0900ce019802d0032338400280210002076410d80070a5600640798053178600e41e684072772018495d8b3d0e59018610d8005080e0f349dc80070a56008400081d900a600e400c826506d6354c9a48d1480a700e43d287a70f1e3e9a019c02d0032001c2a78ce6805b00b4003854f20c6372401080070a9e172400080370a56076410c8f08805f1db47e98768805b001483183cd00420004003852b200a1da47df802d257603cc01b92ff1e3a3702016c0210002001c295800920c603cc97f8dca803707846a7401794f219845338017003600cc53a402b80f203dc079898920c225e200ec005009a2d341e0927b25c6056a003c00500a60334003935901ee00742168309073e41240f88417005600b401782bb002e006c019c46314f500be002807d22d6415c0d795830dba4cf2016d59d005900ae00e842d0612014c9ac814a803b4d640298001003a0c240f894e114ed00760028033005600bc2878407090a3f7c9ac80f700a60334003800100c202240f88093053a0a3ca59949f0039024e007883319ee08d4079897481130014007843f087a143c2038285090a3f7c029800726b2013404484d9240601dc90f80c102aa036c9d64061800a003c21f843d050a12147ef856103ae052c0269513036213644199203046e23c40c4937b23d500ce002802b005e143c20384851fbe15849ac8053019a001c00083c128f241240a38645240a07c467b823529c2294a017c00500a6) (ReplayFast.packedGroup 6 0xce01485ef0db200042428e1b096a12c4245848707d6013401e837701c2006400480070dbe007c0728b9301d241ac0498581076215fc12f803300ca052c050829501b500ce0648ac703c229e2014c001096a122c243848507d61b646f7804d007a0ddc0708009000e00e436685f30052007c01980e5172602fc04a80e9016a0be495a9374805316a4a7c40018db20ddc0268019001200e436f80a7022e17b401484bd00a6000433d8f21262201cc0354053809a006436c8921014e17b408180e1007a002400386df01aa030c89584531726007c7dd89908053029c2f685cf0072045c08186d906ee0024014800102620352014c0a70bda00e408b86d906ee013407088ab089600a2026c0530a1e12b408184bb0dbe1b6401c80a7022e0ddc2e785ed00023c84988829305220b3448b804d01ba105c9a640538a1e12b408184bb0db200e4053811706ee17b482893f1000100ce00085e90066014c08a40338dbe1b6408980010bd21c7400c86d90dbe044c01986d9124100ce36c8e1b014e022424384b1147a3be449540018db200644108f31027a000425d871d124212f401e813b1255000600f80330002208479886df0d9a00f4043807f229602fa043d051175601be0e2814a800301bc0009237206e0afc0a5407f8db23cc42f98821027a1b7c05f8087009b0a5c13a80b480671b644108f31027a007c019804d0e3a00f449794e1005212f40ac8019124100a636c8def104200a487d82f880531b646f78f65220600a42648924809b007c36c8f31104200cc90e86cd0976105c92b804d21f60be47b282e52206450c0628023017d01366f7807f1bcd00ce032803c803f007c01c800700120084070801901a62cf40848377000a01341f585cf0066045c2f684bb0b7228fc07a8fc92b0a0ba404e837703ce021e14382f91bde379c24d8a0b1bd900ce00f80e10032034c59e8377009a002408480050932021c01980f51f9202bc2f58231014216e2057c01f0932001c010801901a600240848b3d01c200141bb804d010e173c94d809c810f0ddc59c89211bde173c2c785d9147e15442f58365048a2aac5568a9b155e19348d586990d7901360048109000a008401c8115014e2ce42f88e1b24d62e0c7c58086803f00e40048109003e145436c801915d648643a183710166414494b8e49009a053409b401f882e0ddc1e38021000e006400f86091bde02bc696802700761cb2057c03706ce3ab4a228e7e811f2ffc1b38b82803f007c0048019019a0ddc08483c700721b34047870d015e030414b80c70249023e00f80090032033408483c700720a8415181250bd217b42d9808f004e5342047c377018237bc490808f1c3611741b28aaf154e132c55241098206496c09740cd8c6e190c2e7854101264efa057c3770d9a1c340608019078e00840048039003e02bc063c5e90bda16cc49080c6815f055c09280af055218e425894ef13f5031e6f78377011e386c1b2901a811f035408492df083e023c495401f8cfe167c0668039001200841e380c7025e3bfc2c685d100de0a94149829f29de245c1b88019082e486438680c11242007c2f68990803f37bc20b8019007202fc1f585f911de12fc261810b01e6007c17740cd8b3e169c321863d0b9e15dc2ba81570be243e438581570072029c02d811506ee115c25a871d1c3637bc0f780c9899a02244924093a71208c2039c2952ac61172035d12b08ea04da034c48500d100d6a0f8e0b078e4cc49e9402d80e6009a004c06b02220464242828f053a00b401e94ef01c200640038153078e00240648093019a00d40ad8b73006a4f143ad8f1d1741056e5bb8beb178a3c7408e875b0ece52541038bda82a7054c0f08bae82a70a6c147814b01e62602035c119005a00f4a57828f053a53bc070863302b61be432380070032054c34a85a9088e51241388161036e08dc36e84c7065e0a641d680f300d619dc22f89d282c3038c147829d29de08d44c8415b805a00f4147829d29de191c4fd86330c8e001c2234153851e0a74a7786410c660a64387869306f21c7470d80f30a06275a016c03d000e046428a82990a1e1904387815300760a3c14e94ef06f218cc34994af01e600b470d90a91812105c07a402d882e00b20a9c28f053a53bc14c837917fa03cc1b589b28233001c00c8b73174e216c5cd40e3803249a41108bf681a3120409091cf0079033e07182cf29dd02ae56d80ab15e9030620b871c8133026401e80f3007a001c22194b50276097204ec04f01f5026628485031a75009e01e80270922026402f815b02a6027408c92df0a1e04ec01180cf01a21c3403b814d010a030425e819102c103060428157000e00bc8b540858a1e001c06086d9042202120adc07d004e02647e792de804f009c03e815b02ca1214287806902d24e4a0adc07d0a1e056c01e816502ce05a60ab84850a1e01a435381030db223c20b3c86b046e03cc1ac402780fa009c0b2c1371c91009e03e8027097a047a0b1c98f130e05cc4ae416190d62e720afc25701e6143424d8921130d056e09d803c82b329742358a5482ab0b1ca774153813252aa039c00700be01cc099804680f3090c1048262809f01e4027414b80f207ca0a4c07903d9019603c81f080030194000407587c201d205cc0b9086d03be38a80ee828f4d3c29c4047800e))) (q (q (ReplayFast.packedGroup 6 0x259200dc03d0002038ca4a87691f7e1db43cf88370f5220ac01b8007093239dc75d8f1d205a01047528eb9003a3af2008c007007a055c2878047023e01a430680611e3a37c2005c00101c6002c007934320ad003e01e813b007a000407192710ed23efc01d80f3205a3c742508e011b6a385408e83c712c5002e01e813b003203cc00584a119c5002e00c800b02ae143c023811f00d218340308cde801700f401d8f1d21521d6c3e7810d19c50016079803c8003002c0008091000a012466b8091001600f40028009021203cc0ec80810eb61e6c2ff8ce8800b002c048800719ba001428a8001001600f43728b35001200ec007884913e603dc29584bf205a10b4a80400f807a03cc03294e102762602002c00b012233ac01e80f30a1a0014070928713ad001600780050e2a143c00d84170041003e002871500223d5420b801e800b00f428680f30e2a00147d881550cb60042002c71500021b943048b390a1e006c002400b80161c5401c80010dca003c59e8011003604f459c802180a600a401080f500021b940088715167a00e400d813d167219ec887803d0012001c048804900465204349802526a618c414f823f01b6013c0a8402381ea19ec07080090072000437282910d16414401880bf00464fa40218341097212bc215912b014d00c61488b3d00720004372815d067e016c2f5806a804b00943494029804203d400086e500221c5459e8039003604f459c803d052a0a9434b8693009200960a4814680432cf4008801b0072008422e918100da46a405f4021807a000437280110e2a2cf401c801b027a2ce4003809101fe0084024857701390086a7c94a50d2d006e38a800900021b94084954f0099004659e8715001200047d880110036040c0848031090e116407a401b81c200445078715167a00e400086e5027a1c5a008c715167a000437285f10bf248841f594d125ea469438b400f80161c5400380010dca105c00780fd22d603547d487b100421822007c0010dca105c1b3800b007a1c540038039001e04f400880490036007c010854d004a1bfc56540258042001c00086e50bd64bd40538939098d008600086e50be217e41f592f50985007e00086e50b520b24a40826e80371c5459c871b0b5e02c40ec80bc80231c5401c8417001e04f40009437000e1b94072801116723d2c99b826e80233ec429d8e2f017d003e38a8009000e000437285cd020648b491081092a9e02940e989f3017218242bf92f520d619b405d400b8016003c0038dd0801f002c06f8dde801700f4007800b040e002400380010dca00440f0801b17fe3b1c0818107244227cc71d852b1cba047407980248037000437294fb23fe14ac42492211cd50046007800b040e000400892710ed23efc00d8ef500924e2c735401b8012000437285cd0206488408480a513e614aca708fc51b8d0046004800717fe3b1c0978ec28017081c004800700021454022803d01be002c00880490212558c72d8e391d56076408e826a8023037c01e80370002011400480070dca3b0471b9221025a04742958dc7075602b2005c0df00021b9410380070016022c29592211bf5002e01e81e101be000402280071bf6037c01e80370012001c07e812d1c52395c08e80ad031e1d940058f0f2751003e000803d001e011406f9593000e00040488f911bee43d40248dbe801f081c00380010dca00446de800f1c3609446fe4011800e00049b2842d0209003e01e80370b8e0042000c001000e0064007850f01fa027c59e8e4900e6007c09b80e500ee05340958085296d003e0008021005201d403f800f266e1a44330826e801f01fc01e802906ee008400c80070002182400781e100360d9c761400f80fe03840108007007a2e4c0728029003200041bb8609011e386c6f780750936002401c806f017e003c043959500c200cc01e80a70b9e3bf494380f309a901be075806e810f4a8c27584be80df0224037809280ff00a420b849b06ee00f409d8087007901d6014837700420064004803900020a5c149829101e201d420b803d012a27cc48b8103049e01fc16680aa80ff0a441498297052a0ddc59c80ab157e0b2c03f4095807a0ddc4778f4b167237bc03294e10d4901d614b80210032002400080e1007a01d4019c03316a101d61498295000e040c05384bf0a4a438403a409394d229bc2678a3680530064004803900021454014874315d602cc916812d046100a600080210032001c014809280eb01845c940298a2a2cd4004812d13e6029c03a85d10051024e47782310cc250fa03acb3513e6527c25f40218032002401c8001003e19ec010851501a61a3434485a90b4616bc2f888ef0cba09bc40b83eb2256108c26182e3026e456c07393c922e602fa010c0750041021e07989ac80ff126c1bb8def01e6268c4db4075827603cc3404073800e143c8b58e491f52040409b406b85260b342a485b480a71a5c7a790510155013601c80ef16720d841af80050e0e03742e6810300ea4882019c9f3046100a614882c921dd000602686df0db200e400380e106ee0004014801f0182039408980bf1cfa03f448840298072002433d86d92622013400c80e10b460334225812f007a3c8482883771f7604942f6815e80030134070801900121b7c36c800107d600a42f780330cf653e42d1809320d5) (ReplayFast.packedGroup 6 0x4f9c0fc40158002000c01c858f01e6005401b80351806397c7408a57040e4ab474c8f9f29f61db43b4876b024e10e4218879f1f7e1e240bb845121b205040068051218602fa01ac001000603cc1bf83c7003a558c9b380ff09f615b401a8e651c9639842e3887504860fec3c288310c164474268817c806b00041e380f5089a558c27d80f314ae15444388fe50ed23efc3fb8683205500c600187b680533f34011800700023e2c014807d1d5d00a60128001006e3c743ad87cf0ece49c491c8393255a080459f852b25323a3200bc00908aa012c00b40238052008c00087c2805300640098001000e00646948d3f005a034467a4027819e26fa00bc3c701fe15f407a80110012114c3658026800b0004691834d1a7d000e000807d000200f409d80070886000c01d80170b1e006400980050052509411080a90eca1f64079885b006a26fa014c0f302762732009c00101310016001885b002e00f4018836501e600046f28a57153a370a001c001002e006401e8031000e0d940018005001e004c6fc80291d2a3abc52b8f8b009e3a8c00880fa8053000c01e80170026001c002803100320d940078df91f9a001c6f08df114ae004404e4013800200c401e8019000a003c00380f3027654141b1867712ce105c0b68029027e04e44b986db0026043c062874702061c4a002c005002e0f1c953803c800b000c110803d006e02a43b48fbf000a001c03340038032000a00bc019002e00be000807d0131005e0008017000e37cc01e8037005e00fc908402f802e001c6fb40178002005c017885b1c1900be00c8ce5002f006401e803106ca00bc0798041007641943ad87cf002e0e4c66d8cd70a561942017c001007a00ec017816f025241949ed8dd4808310cc673403f8ed23efc8164033804a33aa018c025006200646754031800200940188001004a00ac0198e13004a025c1bf92471c4a1db43b2822122c620ac713803f1e7e4ccc710801d1c1100fe0128e250b86377a019c025005600fc24d85d9002a0104923850108fe1abc5de8765131610ec35980430066389c34d85c5070e215c0fe4043804a48b4910822b0a560e246e64041804a00047094033804a025c1bf93211c4d00c603e8e1a805700940038dfc8053000475d84fd1d65009e004851308aa1bda00fc027003d009601e80010e2a003c012851701c10096000800f0e2a105c286836b15f23ec4513808c803f000400c8098801f000403e400b800239d2001c00719b9000601e813b01e61314005800f026a007c675803d0006002c0078133004a007c01d811b000248e43b4876b1c4a36f47df87891ff2006c70d801d090a143c02e8e26801f00f400f80030016046c01c849b01e6003c42a9239085a1da43b58fbf0f12436493f8fff02ee014470d814102ae45ac05f92df01961844a5b400f804a00f400f8003007600640138029001e14341e3872c8053007c00c83770052007c6754029a06224da012c01f004a0ddc01580190052009c6a7903105ce3512014c03d003e00ac001800b023600a2015c03d0006002c08d802b005f03cc247402b807a007c001800b02360004079906500320d343af807b1aa1009601e80030016046c0008135005607840798081069a00943ad402b801604d401e801f0006046c6728029a4721dac03d8e20803f00f400180050032002c08d8007003e4fbc014834d005e04cc36e925f19ca36dc216923922d61dac0158e14805f00f40018029000a0d3400f93ef005e0d946f4402f8006002c08d802f24721dac3c4876d0f5200a4110801f000a050a017c03d000600a4002834d003e4fbc00c8ce48053007c9f7803d000a0064001800b02360004012875b20ca387200fc03d0032000c01d800b0236000400f80250eb63c7470240258ece48e4673401f807a0064001800b0236000400f802516f200a491c876b0f1200bc7008de306ca3ffa017c003007a002c08d8855085a00ec0ab916b0b761acc7ea4029803e009400c8cde804b00f4005811b0006006401d8f1d21521d6c3b39239004e338a00fc03d0016046c001801900761b7400f8f1d21521d6c3b387cf24720e449fd8ce2803f1b740058133007a046c00180191b62337c93e82210ed609443c48ff91c01000e00f800b000e000c09a8cdc800700f400f800b0236001c0008025003234a424d80f3000e009c68b8d2d1a4a000c06b86b91a4e1e2c3c188070fb2150c9988d2b003a3482012c03d01e6007c005811b000e00040118019004e345c69283651ffe000c3c18d270fb24fbc9988d208047001c6fc401f800e000400f8df880430884829401f807a40143b587890ed23efc01b800b0236001c78e927f205a37c46fe93ef1bed006e07992731c1100462bb80fe801f143428180d31c35002e01e80f30276003c16e800b008a00f409d80f309160004071800727761304371844701b21b14051831d02c5003e01e813b0016122c00080e30032001c11b8989082e1b5a005c00101c60064003803d0276002c11b80110036003c0798ce31312140c20b898e8037002c003800102ae1214287814f20ae047c862802e802304ec09180f312b9002e00c80070016337400c800700163e4401e800101c600dca4a87691f7e004400c80071f2200f400080e3292a1dac3c4813b01e6006c7fc8007007a49fc2818e3b0a2a)) (q (ReplayFast.packedGroup 5 0x600680190016001407980310a12004c00f805f0a2652643808015006e013c0008059090201bc03187870d663efc1e2874307e60db41b785a3163a010407c8008802300640058007000a00fc01b87e7009900360088019001a004a008c0190a260044080800d0016001c0028015009e00dc0008035013612041c083f700de16f40da40158016001401d91df01a21f5c99d8cee80231134008844d0076001428493348023002c0038005001a00b401b803500f60e0413683f70b7a0ed2005c00700161e143b390050f0e3efc3e78011003200148ef902d0051002e0058011800a00c400c83c701d2001400b80390045002e0068019000a01bc090800a801b00c4002400b800e004c079802d19e60d3402740058032003400385d90016005407980048017002c00680070006088403b8f9e801b004400e8043000e00640088047200a1da47df876d0f3e088403280610016170c7cf90d9205653ec32c8431001a015402b81df0a5a46bc91f823d069206fc3e0882f2a4a1ad4987401d800e176407183c701ea007400c800b002201cc00b90050ed23efc079902b29f6075c29580270b71005e1e380ff0afa03d40098017003d007600c8011008a01ac00e806900ea012a005c01900220124003806d00064014028876d003a1ea4033807900150046003801100321fa40364011800e004400c8059001e0174a2890048023504c0038019145a01b2003c011003200ba002c0070009000e00180208037009400d4079800601e2000c001000e020a038c001016d018e00187fc8013002403840398072018a03dc0070a3101de000941e80eb000c5064073800203b2037c00320dd01b600080071a4501ae00080251a8501a601280011dd9019e00080071d6901960008c0280c30004600405d800234ea02dc0071d71014e0038ea68017001c00540518002001c758404f800e33b2026c0071a11012e00080251d19012600080071d45011e0008d2e808b00940008ece808700047404041800e33e201fc0071a4900de0038d20806b001c6954029800e349a011c007004a34b200ac0011a7900460008007004600dc014803101da005475180111d62212c8164011804a001c0008eb701e60f1c00e80112ac64d9c07f80f51d6a13ec2be803501ba000c0048001000e3f2475780f3235241449ca835708b253bc318896b27920514719403580060004003814102fa1e1443a8e74802b000401b8015006a00fc3ad902d1c1900fe00087670f9e49c41c9820110e214ac94c4035804a000401b8e8d1dce00fc9564015842600040128037002a3b3c746801d040e4ab4776876d0ed2171c121879f1f7e) (q (ReplayFast.packedGroup 1 0x400c80328003003c000800b000e00140048003200a014c996805a80130044002c001000a477c3eb8763086a40b4004800b003201c2004c4ff0009) (ReplayFast.packedGroup 0 0x3d0016001c00190050ed200147df800100350016000802a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29292 : (runProg 6 (evenMask 217) (s29292,get4 s29292 0) p29292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z5092 u36 36),Z1095,Z1095⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6577,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2827 u56 56),(R (R Z7260 u10 10) u74 74),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z4092,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1344,(R (R Z5399 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u37 Z2285 37),(R Z6814 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7599 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z639,Z4508,Z639,Z639⟩,⟨Z1510,(R (R Z5748 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u16 Z2439 16),Z6956,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3245⟩,⟨⟨Z830,(R (R Z4948 u56 56) u120 120),Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6098,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2636,(R Z7098 u85 85),Z2636,Z2636⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1111 24),(R Z5155 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u121 Z2096 121),Z6721,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),(R (R Z7289 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4158,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1388 91),Z5452,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,Z6850,Z2348,Z2348⟩,⟨(R u121 Z3136 121),Z7728,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4596,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1532,(R (R Z5798 u56 56) u120 120),Z1532,Z1532⟩,⟨(R u121 Z2519 121),Z6992,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3274⟩,⟨⟨Z914,Z4977,Z914,Z914⟩,⟨(R Z1760 u102 102),(R (R Z6198 u10 10) u74 74),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2677,Z7162,Z2677,Z2677⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1151 24),Z5221,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2164 u108 108),Z6746,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2941 121),Z7385,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u72 Z331 72),Z4272,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1423 91),(R (R Z5490 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2377 u102 102),Z6880,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3181,Z7764,Z3181,Z3181⟩⟩,⟨⟨Z724,Z4664,Z724,Z724⟩,⟨Z1549,Z5954,Z1549,Z1549⟩,⟨Z2568,Z7025,Z2568,Z2568⟩,Z3309⟩,⟨⟨(R u27 Z945 27),(R Z5018 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 Z1845 104),(R Z6241 u85 85),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u37 Z2708 37),(R (R Z7206 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R Z5336 u56 56) u120 120),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u44 Z2226 44),Z6773,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),Z7552,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4382 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,Z5587,Z1483,Z1483⟩,⟨Z2411,(R (R Z6911 u10 10) u74 74),Z2411,Z2411⟩,⟨Z3202,Z7835,Z3202,Z3202⟩⟩,⟨⟨(R Z775 u80 80),Z4910,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1598 91),Z6005,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2588,(R (R Z7047 u10 10) u74 74),Z2588,Z2588⟩,Z3357⟩,⟨⟨(R u24 Z1008 24),Z5057,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1895 101),(R Z6444 u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7238 u10 10) u74 74),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3752,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1099 24),Z5115,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u101 Z1995 101),Z6598,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2831 u56 56),(R (R Z7264 u10 10) u74 74),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u72 Z174 72),Z4104,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1357 u74 74),(R (R Z5412 u56 56) u120 120),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2310 101),Z6829,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3089,(R Z7620 u85 85),Z3089,Z3089⟩⟩,⟨⟨Z644,Z4528,Z644,Z644⟩,⟨Z1514,(R Z5763 u36 36),Z1514,Z1514⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z6961 u85 85),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3257⟩,⟨⟨(R u65 Z866 65),(R Z4956 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6104 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2644,(R Z7104 u85 85),Z2644,Z2644⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,(R (R Z5174 u56 56) u120 120),Z1138,Z1138⟩,⟨(R u121 Z2109 121),Z6727,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2927 57),Z7310,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4176 u56 56) u120 120),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1392 91),(R (R Z5460 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2355 u38 38),Z6854,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3143 121),Z7738,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4612,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1537,(R (R Z5819 u56 56) u120 120),Z1537,Z1537⟩,⟨Z2537,Z6998,Z2537,Z2537⟩,Z3283⟩,⟨⟨Z922,Z4991,Z922,Z922⟩,⟨(R Z1786 u36 36),(R (R Z6212 u10 10) u74 74),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2687,Z7171,Z2687,Z2687⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R (R Z5294 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z2168 u74 74),(R (R (R Z6751 u10 10) u74 74) u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2945 121),(R Z7491 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z352,(R (R Z4300 u56 56) u120 120),Z352,Z352⟩,⟨(R u91 Z1427 91),Z5496,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,(R (R Z6884 u10 10) u74 74),Z2382,Z2382⟩,⟨Z3187,Z7782,Z3187,Z3187⟩⟩,⟨⟨(R u16 Z732 16),Z4700,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1564 27),(R (R Z5963 u10 10) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2574,Z7029,Z2574,Z2574⟩,(R Z3315 u120 120)⟩,⟨⟨(R u91 Z971 91),Z5022,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1851 104),Z6358,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u37 Z2719 37),(R (R Z7212 u10 10) u74 74),(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3888,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5366,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2233 44),(R Z6793 u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2978 121),Z7559,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4424,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1498 u85 85),(R (R (R Z5613 u36 36) u56 56) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2420,(R (R Z6915 u10 10) u74 74),Z2420,Z2420⟩,⟨Z3206,Z7840,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z783 16),Z4922,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1622 16),Z6012,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2592,(R (R Z7051 u10 10) u74 74),Z2592,Z2592⟩,Z3375⟩,⟨⟨Z1031,(R Z5063 u36 36),Z1031,Z1031⟩,⟨(R u101 Z1899 101),Z6525,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2784,(R (R Z7244 u10 10) u74 74),Z2784,Z2784⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,(R Z5128 u36 36),Z1103,Z1103⟩,⟨(R u101 Z1999 101),Z6698,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2847,(R (R Z7281 u10 10) u74 74),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z185 72),Z4122,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1379 91),Z5423,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),Z6837,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3100,(R Z7628 u85 85),Z3100,Z3100⟩⟩,⟨⟨Z665,(R (R Z4540 u56 56) u120 120),Z665,Z665⟩,⟨Z1519,(R Z5771 u36 36),Z1519,Z1519⟩,⟨Z2464,(R Z6968 u85 85),Z2464,Z2464⟩,Z3262⟩,⟨⟨Z896,(R (R Z4962 u56 56) u120 120),Z896,Z896⟩,⟨(R (R Z1734 u36 36) u38 38),Z6168,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2649,Z7132,Z2649,Z2649⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z5187 u56 56) u120 120),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2119 44),Z6734,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2933 121),Z7353,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u72 Z285 72),Z4210,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u27 Z1397 27),(R Z5465 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2361,Z6872,Z2361,Z2361⟩,⟨Z3155,Z7755,Z3155,Z3155⟩⟩,⟨⟨Z706,Z4632,Z706,Z706⟩,⟨Z1541,(R (R Z5849 u56 56) u120 120),Z1541,Z1541⟩,⟨Z2554,Z7004,Z2554,Z2554⟩,Z3293⟩,⟨⟨Z927,Z5005,Z927,Z927⟩,⟨Z1799,(R (R Z6220 u10 10) u74 74),Z1799,Z1799⟩,⟨(R Z2694 u120 120),(R (R Z7179 u10 10) u74 74),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3568⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨(R (R Z1197 u85 85) u88 88),Z5313,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2196,(R (R Z6758 u10 10) u74 74),Z2196,Z2196⟩,⟨(R u57 Z2950 57),Z7513,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4328,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1446,(R Z5532 u36 36),Z1446,Z1446⟩,⟨Z2398,Z6892,Z2398,Z2398⟩,⟨Z3194,Z7787,Z3194,Z3194⟩⟩,⟨⟨Z764,(R (R Z4712 u56 56) u120 120),Z764,Z764⟩,⟨(R u91 Z1584 91),Z5973,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2580,Z7035,Z2580,Z2580⟩,Z3322⟩,⟨⟨(R u91 Z980 91),Z5029,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1860,Z6381,Z1860,Z1860⟩,⟨(R u101 Z2734 101),(R (R (R Z7217 u10 10) u74 74) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z5378 u36 36) u56 56) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2242 44),Z6801,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2982 121),(R Z7584 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4448,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1502,(R Z5670 u36 36),Z1502,Z1502⟩,⟨Z2430,Z6927,Z2430,Z2430⟩,⟨Z3210,Z7848,Z3210,Z3210⟩⟩,⟨⟨(R u16 Z790 16),Z4930,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6028,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2616,Z7084,Z2616,Z2616⟩,Z3382⟩,⟨⟨(R Z1038 u88 88),(R (R Z5069 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6552,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7248 u10 10) u74 74),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1107 24),Z5141,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z6715,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R Z2854 u120 120),(R (R Z7285 u10 10) u74 74),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4150 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1383 91),Z5431,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,Z6844,Z2329,Z2329⟩,⟨(R u57 Z3106 57),Z7699,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z670,(R Z4582 u36 36),Z670,Z670⟩,⟨Z1528,(R (R (R Z5784 u36 36) u56 56) u120 120),Z1528,Z1528⟩,⟨(R u57 Z2490 57),Z6983,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3267⟩,⟨⟨Z906,(R Z4969 u36 36),Z906,Z906⟩,⟨Z1753,(R (R Z6190 u10 10) u74 74),Z1753,Z1753⟩,⟨(R (R Z2670 u36 36) u56 56),Z7139,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),Z5201,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2131 44),Z6739,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2937 121),Z7360,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4228,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1403 27),Z5478,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2368,Z6876,Z2368,Z2368⟩,⟨Z3173,Z7759,Z3173,Z3173⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4652,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1545,(R (R Z5869 u56 56) u120 120),Z1545,Z1545⟩,⟨Z2563,Z7008,Z2563,Z2563⟩,Z3300⟩,⟨⟨Z932,(R Z5012 u36 36),Z932,Z932⟩,⟨Z1813,(R (R Z6229 u10 10) u74 74),Z1813,Z1813⟩,⟨(R Z2699 u120 120),(R (R Z7185 u10 10) u74 74),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1203 24),Z5321,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2219 u108 108),(R (R Z6762 u10 10) u74 74),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2954 57),Z7528,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1467,(R Z5544 u36 36),Z1467,Z1467⟩,⟨Z2405,(R (R (R Z6904 u10 10) u74 74) u85 85),Z2405,Z2405⟩,⟨Z3198,Z7792,Z3198,Z3198⟩⟩,⟨⟨(R Z771 u80 80),Z4724,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1591 91),(R Z5978 u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,(R (R (R Z7040 u10 10) u74 74) u85 85),Z2584,Z2584⟩,Z3351⟩,⟨⟨(R u24 Z1001 24),Z5039,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1880 37),(R Z6405 u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R (R (R Z7223 u10 10) u74 74) u85 85),Z2753,Z2753⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,⟨Z1307,Z5387,Z1307,Z1307⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6808 u85 85),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7593 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4472,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1506,(R (R Z5734 u56 56) u120 120),Z1506,Z1506⟩,⟨Z2434,Z6949,Z2434,Z2434⟩,Z3233⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4942 u36 36),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6064,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2626,Z7090,Z2626,Z2626⟩,Z3388⟩,⟨⟨Z1065,(R (R Z5084 u56 56) u120 120),Z1065,Z1065⟩,⟨(R u37 Z1971 37),Z6560,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7254 u10 10) u74 74),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3747,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1096 24),(R (R Z5098 u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6579,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2828 u56 56),(R (R Z7261 u10 10) u74 74),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z4094,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1351,Z5400,Z1351,Z1351⟩,⟨(R u37 Z2291 37),(R Z6815 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,(R Z7600 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z640,(R Z4514 u36 36),Z640,Z640⟩,⟨Z1511,(R (R Z5749 u56 56) u120 120),Z1511,Z1511⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6957,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3246⟩,⟨⟨(R u1 Z836 1),Z4949,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6100,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2639,(R Z7101 u85 85),Z2639,Z2639⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,(R (R Z5161 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u121 Z2100 121),Z6722,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),(R (R Z7290 u10 10) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4162,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1389 91),(R Z5454 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),Z6851,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3137 121),Z7735,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z679,Z4600,Z679,Z679⟩,⟨Z1534,Z5799,Z1534,Z1534⟩,⟨(R u121 Z2523 121),Z6995,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3276⟩,⟨⟨Z916,Z4980,Z916,Z916⟩,⟨(R Z1761 u102 102),(R (R Z6200 u10 10) u74 74),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2681,Z7163,Z2681,Z2681⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3839,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1152 24),Z5261,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6747,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u121 Z2942 121),Z7388,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u72 Z332 72),Z4284,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1424 91),Z5491,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2379 u102 102),Z6881,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3182,Z7765,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z726 16),Z4668,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1551,Z5956,Z1551,Z1551⟩,⟨Z2570,Z7026,Z2570,Z2570⟩,(R Z3311 u120 120)⟩,⟨⟨(R u91 Z964 91),(R Z5019 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1847,Z6249,Z1847,Z1847⟩,⟨(R u37 Z2710 37),(R (R Z7209 u10 10) u74 74),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5363 u36 36),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u44 Z2227 44),Z6774,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),Z7554,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4396,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1494 u85 85),(R Z5588 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2414,(R (R Z6912 u10 10) u74 74),Z2414,Z2414⟩,⟨Z3203,Z7836,Z3203,Z3203⟩⟩,⟨⟨(R u16 Z778 16),(R Z4911 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1606,Z6007,Z1606,Z1606⟩,⟨Z2589,(R (R Z7048 u10 10) u74 74),Z2589,Z2589⟩,Z3359⟩,⟨⟨Z1013,Z5059,Z1013,Z1013⟩,⟨(R u101 Z1896 101),Z6494,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7239 u10 10) u74 74),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3753,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1100,Z5116,Z1100,Z1100⟩,⟨(R u101 Z1996 101),Z6600,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2832,(R (R Z7278 u10 10) u74 74),Z2832,Z2832⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4108 u56 56) u120 120),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1358 u74 74),Z5417,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2311 101),Z6830,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3093,(R Z7621 u85 85),Z3093,Z3093⟩⟩,⟨⟨Z645,Z4532,Z645,Z645⟩,⟨Z1515,(R (R (R Z5764 u36 36) u56 56) u120 120),Z1515,Z1515⟩,⟨(R u16 Z2451 16),(R Z6962 u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3258⟩,⟨⟨(R Z878 u85 85),Z4957,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6118 u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2645,Z7118,Z2645,Z2645⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,Z5177,Z1139,Z1139⟩,⟨Z2112,Z6729,Z2112,Z2112⟩,⟨(R u57 Z2929 57),Z7315,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4178,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1393 91),Z5461,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2356,Z6869,Z2356,Z2356⟩,⟨(R u121 Z3144 121),Z7739,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4616,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1538,Z5820,Z1538,Z1538⟩,⟨Z2541,Z6999,Z2541,Z2541⟩,(R Z3288 u56 56)⟩,⟨⟨Z924,(R (R Z4998 u56 56) u120 120),Z924,Z924⟩,⟨(R Z1787 u36 36),(R (R Z6213 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2688,(R (R Z7174 u10 10) u74 74),Z2688,Z2688⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1194,Z5295,Z1194,Z1194⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z6753 u10 10) u74 74),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨Z2946,(R Z7495 u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z380 72),Z4320,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1428 91),(R (R Z5503 u56 56) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,Z6887,Z2388,Z2388⟩,⟨Z3188,Z7784,Z3188,Z3188⟩⟩,⟨⟨(R u16 Z733 16),Z4704,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1571 27),(R (R Z5964 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2577,Z7030,Z2577,Z2577⟩,(R Z3316 u120 120)⟩,⟨⟨(R u91 Z973 91),Z5023,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1854,Z6362,Z1854,Z1854⟩,⟨(R u37 Z2720 37),(R (R Z7213 u10 10) u74 74),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3891,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5370,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2235 44),Z6795,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2979 121),Z7566,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4428,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1499 u85 85),(R Z5615 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2421,(R (R Z6916 u10 10) u74 74),Z2421,Z2421⟩,⟨Z3207,Z7841,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z784 16),Z4926,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z6014,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2593,(R (R Z7052 u10 10) u74 74),Z2593,Z2593⟩,Z3376⟩,⟨⟨Z1035,Z5064,Z1035,Z1035⟩,⟨(R u101 Z1901 101),Z6534,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2786,(R (R Z7245 u10 10) u74 74),Z2786,Z2786⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1104,Z5131,Z1104,Z1104⟩,⟨(R u101 Z2000 101),Z6700,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2850,(R (R Z7282 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z186 72),Z4140,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1380 91),Z5424,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),Z6839,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3101 u108 108),(R Z7632 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z666,Z4548,Z666,Z666⟩,⟨Z1521,(R (R (R Z5775 u36 36) u56 56) u120 120),Z1521,Z1521⟩,⟨(R u104 Z2469 104),(R Z6969 u85 85),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3263⟩,⟨⟨Z898,Z4963,Z898,Z898⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6181 u10 10) u74 74) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2651,Z7133,Z2651,Z2651⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z5188 u56 56) u120 120),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2122,(R Z6735 u85 85),Z2122,Z2122⟩,⟨(R u121 Z2934 121),Z7356,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u72 Z287 72),Z4212,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1398 27),(R (R (R Z5469 u36 36) u56 56) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2362,Z6873,Z2362,Z2362⟩,⟨Z3158,Z7756,Z3158,Z3158⟩⟩,⟨⟨Z707,(R (R Z4634 u56 56) u120 120),Z707,Z707⟩,⟨Z1542,(R (R Z5853 u56 56) u120 120),Z1542,Z1542⟩,⟨Z2557,Z7005,Z2557,Z2557⟩,Z3294⟩,⟨⟨Z928,(R (R Z5008 u56 56) u120 120),Z928,Z928⟩,⟨Z1800,(R (R Z6222 u10 10) u74 74),Z1800,Z1800⟩,⟨(R Z2695 u120 120),(R (R Z7182 u10 10) u74 74),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5317 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2207,(R (R Z6759 u10 10) u74 74),Z2207,Z2207⟩,⟨(R u57 Z2951 57),Z7516,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4332 u36 36),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1447,Z5533,Z1447,Z1447⟩,⟨Z2401,Z6897,Z2401,Z2401⟩,⟨Z3195,Z7788,Z3195,Z3195⟩⟩,⟨⟨Z765,(R (R Z4714 u56 56) u120 120),Z765,Z765⟩,⟨(R u91 Z1585 91),Z5974,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2581,Z7036,Z2581,Z2581⟩,Z3326⟩,⟨⟨(R u91 Z982 91),(R (R Z5032 u56 56) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 Z1863 104),Z6393,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u101 Z2738 101),(R (R (R Z7218 u10 10) u74 74) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5382,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6804,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7585 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4452,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1503,(R Z5710 u36 36),Z1503,Z1503⟩,⟨Z2431,Z6928,Z2431,Z2431⟩,⟨Z3211,Z7850,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4933 u56 56) u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1654 u88 88),(R (R Z6034 u10 10) u74 74),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2618,Z7085,Z2618,Z2618⟩,Z3384⟩,⟨⟨(R Z1040 u88 88),Z5070,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1958,Z6554,Z1958,Z1958⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7251 u10 10) u74 74),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1108 24),(R (R Z5144 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u57 Z2067 57),Z6717,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2855 u120 120),(R (R Z7286 u10 10) u74 74),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4152 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1384 91),Z5432,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2341,Z6845,Z2341,Z2341⟩,⟨(R u57 Z3110 57),Z7701,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z671,(R Z4584 u36 36),Z671,Z671⟩,⟨Z1529,(R (R (R Z5785 u36 36) u56 56) u120 120),Z1529,Z1529⟩,⟨(R u57 Z2493 57),Z6986,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3268⟩,⟨⟨Z910,Z4970,Z910,Z910⟩,⟨Z1754,(R (R Z6194 u10 10) u74 74),Z1754,Z1754⟩,⟨(R (R Z2673 u36 36) u56 56),Z7140,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z5208,Z1148,Z1148⟩,⟨Z2134,Z6742,Z2134,Z2134⟩,⟨(R u121 Z2938 121),Z7361,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4240 u56 56) u120 120),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1404 27),Z5481,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2371,Z6877,Z2371,Z2371⟩,⟨Z3178,Z7760,Z3178,Z3178⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4656,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1546,(R (R Z5870 u56 56) u120 120),Z1546,Z1546⟩,⟨Z2564,Z7022,Z2564,Z2564⟩,Z3302⟩,⟨⟨Z933,(R Z5013 u36 36),Z933,Z933⟩,⟨Z1814,(R (R Z6230 u10 10) u74 74),Z1814,Z1814⟩,⟨Z2700,(R (R Z7186 u10 10) u74 74),Z2700,Z2700⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1206 24),(R (R Z5323 u56 56) u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2220 u108 108),(R (R Z6763 u10 10) u74 74),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2955 57),Z7529,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4356 u56 56) u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1470,(R (R (R Z5547 u36 36) u56 56) u120 120),Z1470,Z1470⟩,⟨Z2406,(R (R Z6906 u10 10) u74 74),Z2406,Z2406⟩,⟨Z3199,Z7793,Z3199,Z3199⟩⟩,⟨⟨(R Z772 u80 80),Z4904,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1592 91),Z5985,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,(R (R Z7042 u10 10) u74 74),Z2585,Z2585⟩,Z3352⟩,⟨⟨(R u24 Z1002 24),(R (R Z5043 u56 56) u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1885 37),(R Z6410 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2758,(R (R (R Z7224 u10 10) u74 74) u85 85),Z2758,Z2758⟩,Z3644⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4080,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1329,Z5390,Z1329,Z1329⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6809 u85 85),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7594 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4474 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1507,(R (R Z5739 u56 56) u120 120),Z1507,Z1507⟩,⟨Z2435,Z6950,Z2435,Z2435⟩,Z3234⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4943,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6082,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2627,Z7092,Z2627,Z2627⟩,Z3390⟩,⟨⟨Z1066,Z5089,Z1066,Z1066⟩,⟨(R u37 Z1972 37),Z6564,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,(R (R Z7255 u10 10) u74 74),Z2806,Z2806⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1097 24),Z5104,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6580,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2829 u56 56),(R (R Z7262 u10 10) u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u72 Z172 72),Z4096,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1355,(R (R Z5404 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u101 Z2304 101),(R Z6816 u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u44 Z3069 44),(R Z7602 u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z642,Z4520,Z642,Z642⟩,⟨Z1512,(R (R (R Z5757 u36 36) u56 56) u120 120),Z1512,Z1512⟩,⟨(R u16 Z2445 16),Z6958,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3247⟩,⟨⟨(R u1 Z842 1),Z4952,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6101 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2641,(R Z7102 u85 85),Z2641,Z2641⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5165,Z1114,Z1114⟩,⟨(R u121 Z2102 121),Z6725,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2923 57),(R (R Z7291 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z247,Z4164,Z247,Z247⟩,⟨(R u91 Z1390 91),Z5456,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),Z6852,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3138 121),Z7736,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z680,(R (R Z4608 u56 56) u120 120),Z680,Z680⟩,⟨Z1535,(R (R Z5812 u56 56) u120 120),Z1535,Z1535⟩,⟨(R u121 Z2525 121),Z6996,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3277⟩,⟨⟨Z920,(R Z4981 u36 36),Z920,Z920⟩,⟨(R Z1763 u102 102),(R (R Z6209 u10 10) u74 74),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2682,Z7164,Z2682,Z2682⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1158 24),(R Z5268 u36 36),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6748 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2943 121),Z7390,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4292,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1425 91),Z5493,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2380 u102 102),Z6882,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3184,Z7766,Z3184,Z3184⟩⟩,⟨⟨(R u16 Z728 16),(R (R Z4680 u56 56) u120 120),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1552,(R (R Z5961 u10 10) u74 74),Z1552,Z1552⟩,⟨Z2571,Z7027,Z2571,Z2571⟩,(R Z3312 u120 120)⟩,⟨⟨(R u91 Z967 91),(R Z5020 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1848,Z6254,Z1848,Z1848⟩,⟨(R u37 Z2712 37),(R (R Z7210 u10 10) u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5364,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u44 Z2229 44),Z6775,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2976 121),Z7555,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4408 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1495 u85 85),Z5596,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2415,(R (R Z6913 u10 10) u74 74),Z2415,Z2415⟩,⟨Z3204,Z7837,Z3204,Z3204⟩⟩,⟨⟨(R u16 Z780 16),Z4914,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z6009,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2590,(R (R Z7049 u10 10) u74 74),Z2590,Z2590⟩,Z3372⟩,⟨⟨Z1019,Z5061,Z1019,Z1019⟩,⟨(R u101 Z1897 101),Z6509,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2778 u38 38),(R (R Z7242 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3754,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1101,(R Z5117 u36 36),Z1101,Z1101⟩,⟨(R u101 Z1997 101),Z6654,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2843,(R (R Z7279 u10 10) u74 74),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z180 72),Z4110,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u27 Z1377 27),Z5420,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),Z6833,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3096,(R Z7622 u85 85),Z3096,Z3096⟩⟩,⟨⟨Z647,Z4536,Z647,Z647⟩,⟨Z1517,(R Z5765 u36 36),Z1517,Z1517⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6966 u85 85),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3259⟩,⟨⟨Z883,Z4958,Z883,Z883⟩,⟨Z1712,(R Z6120 u85 85),Z1712,Z1712⟩,⟨Z2646,Z7119,Z2646,Z2646⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,(R (R Z5179 u56 56) u120 120),Z1140,Z1140⟩,⟨Z2117,Z6730,Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z7343,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4184,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1394,Z5462,Z1394,Z1394⟩,⟨Z2358,Z6870,Z2358,Z2358⟩,⟨(R u121 Z3149 121),Z7740,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z691,Z4624,Z691,Z691⟩,⟨Z1539,(R (R Z5847 u56 56) u120 120),Z1539,Z1539⟩,⟨Z2547,Z7000,Z2547,Z2547⟩,(R Z3289 u56 56)⟩,⟨⟨Z925,(R Z5002 u36 36),Z925,Z925⟩,⟨(R Z1788 u36 36),(R (R Z6214 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2689,(R (R (R Z7175 u10 10) u74 74) u85 85),Z2689,Z2689⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z5299 u56 56) u120 120),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2170,(R (R Z6754 u10 10) u74 74),Z2170,Z2170⟩,⟨(R u57 Z2947 57),(R Z7498 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4324,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u91 Z1429 91),(R (R Z5504 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,(R Z6888 u85 85),Z2389,Z2389⟩,⟨Z3192,Z7785,Z3192,Z3192⟩⟩,⟨⟨Z739,Z4708,Z739,Z739⟩,⟨(R u27 Z1572 27),Z5965,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2578,Z7031,Z2578,Z2578⟩,Z3317⟩,⟨⟨(R u91 Z977 91),(R (R Z5025 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1856 104),Z6364,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u101 Z2729 101),(R (R Z7214 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4050,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5371,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2236 44),Z6797,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2980 121),(R Z7578 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z560,(R Z4430 u36 36),Z560,Z560⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨Z2427,Z6922,Z2427,Z2427⟩,⟨Z3208,Z7842,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z787 16),(R Z4927 u36 36),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1636,Z6016,Z1636,Z1636⟩,⟨Z2594,Z7058,Z2594,Z2594⟩,Z3378⟩,⟨⟨(R Z1036 u88 88),Z5065,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1902 101),Z6536,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2788,(R (R Z7246 u10 10) u74 74),Z2788,Z2788⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R Z5138 u36 36),Z1105,Z1105⟩,⟨(R u104 (R u72 Z2046 72) 104),Z6712,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2852,(R (R Z7283 u10 10) u74 74),Z2852,Z2852⟩⟩,⟨⟨Z191,Z4144,Z191,Z191⟩,⟨(R u91 Z1381 91),(R (R Z5427 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),Z6842,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3102 u108 108),Z7691,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z668,(R Z4558 u36 36),Z668,Z668⟩,⟨Z1526,(R (R (R Z5779 u36 36) u56 56) u120 120),Z1526,Z1526⟩,⟨(R u104 Z2475 104),(R Z6970 u85 85),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3264⟩,⟨⟨Z901,Z4966,Z901,Z901⟩,⟨(R Z1737 u38 38),(R (R (R Z6184 u10 10) u74 74) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2656,Z7134,Z2656,Z2656⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z5189 u56 56) u120 120),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 Z2128 44),Z6737,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2935 121),Z7357,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4214 u36 36),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u27 Z1399 27),(R Z5470 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2365,Z6874,Z2365,Z2365⟩,⟨Z3167,Z7757,Z3167,Z3167⟩⟩,⟨⟨Z717,(R (R Z4636 u56 56) u120 120),Z717,Z717⟩,⟨Z1543,(R (R Z5857 u56 56) u120 120),Z1543,Z1543⟩,⟨Z2558,Z7006,Z2558,Z2558⟩,Z3296⟩,⟨⟨Z930,Z5009,Z930,Z930⟩,⟨Z1811,(R (R Z6226 u10 10) u74 74),Z1811,Z1811⟩,⟨(R Z2696 u120 120),(R (R Z7183 u10 10) u74 74),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1199 u88 88),Z5318,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2214,(R (R Z6760 u10 10) u74 74),Z2214,Z2214⟩,⟨(R u57 Z2952 57),Z7522,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4336,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1455,Z5535,Z1455,Z1455⟩,⟨Z2403,(R (R Z6901 u10 10) u74 74),Z2403,Z2403⟩,⟨Z3196,Z7789,Z3196,Z3196⟩⟩,⟨⟨Z768,(R (R Z4716 u56 56) u120 120),Z768,Z768⟩,⟨(R u91 Z1586 91),Z5976,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2582,(R (R Z7037 u10 10) u74 74),Z2582,Z2582⟩,Z3339⟩,⟨⟨Z985,Z5033,Z985,Z985⟩,⟨(R Z1868 u108 108),Z6398,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u101 Z2740 101),(R (R (R Z7221 u10 10) u74 74) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5383,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6805,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7591 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4456 u56 56) u120 120),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1504,(R (R (R Z5713 u36 36) u56 56) u120 120),Z1504,Z1504⟩,⟨Z2432,Z6929,Z2432,Z2432⟩,⟨Z3219,Z7851,Z3219,Z3219⟩⟩,⟨⟨(R u16 Z796 16),Z4937,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1655 u80 80),(R (R Z6036 u10 10) u74 74),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2621,Z7086,Z2621,Z2621⟩,Z3385⟩,⟨⟨(R Z1041 u88 88),Z5072,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1969 37),Z6556,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7252 u10 10) u74 74),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1109 24),Z5145,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2086,(R Z6718 u85 85),Z2086,Z2086⟩,⟨(R Z2856 u120 120),(R (R Z7287 u10 10) u74 74),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4154,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1385 91),Z5441,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2342,Z6846,Z2342,Z2342⟩,⟨(R u57 Z3112 57),Z7719,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4592,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1530,Z5789,Z1530,Z1530⟩,⟨(R u57 Z2499 57),Z6988,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3270⟩,⟨⟨Z911,Z4972,Z911,Z911⟩,⟨Z1758,(R (R Z6196 u10 10) u74 74),Z1758,Z1758⟩,⟨Z2675,Z7141,Z2675,Z2675⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1149 24),Z5214,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2148,Z6743,Z2148,Z2148⟩,⟨(R u121 Z2939 121),Z7383,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4256,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1421 91),(R (R Z5484 u56 56) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,Z6878,Z2374,Z2374⟩,⟨Z3179,Z7761,Z3179,Z3179⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4660 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1547,(R (R Z5871 u56 56) u120 120),Z1547,Z1547⟩,⟨Z2565,Z7023,Z2565,Z2565⟩,Z3303⟩,⟨⟨Z934,(R Z5014 u36 36),Z934,Z934⟩,⟨Z1815,(R (R Z6231 u10 10) u74 74),Z1815,Z1815⟩,⟨(R u37 Z2703 37),(R (R Z7187 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1212 24),Z5324,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2221 u108 108),Z6768,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2956 57),Z7530,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4360,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1473,Z5552,Z1473,Z1473⟩,⟨Z2407,(R (R Z6907 u10 10) u74 74),Z2407,Z2407⟩,⟨Z3200,Z7833,Z3200,Z3200⟩⟩,⟨⟨(R Z773 u80 80),Z4906,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1596 91),Z5994,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2586,(R (R Z7043 u10 10) u74 74),Z2586,Z2586⟩,Z3353⟩,⟨⟨Z1005,(R (R Z5047 u56 56) u120 120),Z1005,Z1005⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6412 u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2771,(R (R (R Z7225 u10 10) u74 74) u85 85),Z2771,Z2771⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4086,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1330 u10 10),Z5394,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2276,(R Z6812 u85 85),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7595 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4496,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1508,(R (R Z5743 u56 56) u120 120),Z1508,Z1508⟩,⟨(R u44 Z2436 44),Z6953,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3239⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4944,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1659,Z6094,Z1659,Z1659⟩,⟨Z2630,(R Z7096 u85 85),Z2630,Z2630⟩,Z3441⟩,⟨⟨Z1067,Z5090,Z1067,Z1067⟩,⟨(R u37 Z1973 37),Z6566,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2819,(R (R Z7256 u10 10) u74 74),Z2819,Z2819⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1098 24),(R (R Z5111 u56 56) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6588,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R Z2830 u56 56),(R (R Z7263 u10 10) u74 74),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u72 Z173 72),Z4100,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1356 u74 74),(R (R Z5408 u56 56) u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2307 101),(R Z6817 u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3074,(R Z7618 u85 85),Z3074,Z3074⟩⟩,⟨⟨Z643,Z4526,Z643,Z643⟩,⟨Z1513,(R Z5761 u36 36),Z1513,Z1513⟩,⟨(R u44 Z2447 44),(R Z6960 u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3252⟩,⟨⟨(R u65 Z859 65),Z4955,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6102 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2642,(R Z7103 u85 85),Z2642,Z2642⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,Z5171,Z1115,Z1115⟩,⟨(R u121 Z2106 121),Z6726,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2926 57),(R (R Z7292 u10 10) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4174 u56 56) u120 120),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1391 91),Z5457,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),Z6853,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3142 121),Z7737,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4610,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1536,(R (R Z5813 u56 56) u120 120),Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z6997,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3280⟩,⟨⟨Z921,(R (R Z4987 u56 56) u120 120),Z921,Z921⟩,⟨Z1765,(R (R Z6210 u10 10) u74 74),Z1765,Z1765⟩,⟨Z2683,Z7168,Z2683,Z2683⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1164,(R (R (R Z5273 u36 36) u56 56) u120 120),Z1164,Z1164⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z6750 u10 10) u74 74),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2944 121),(R Z7490 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u72 Z336 72),(R (R Z4299 u56 56) u120 120),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u91 Z1426 91),Z5494,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2381 u102 102),Z6883,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3186,Z7768,Z3186,Z3186⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4696 u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1560 27),(R (R Z5962 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2573,Z7028,Z2573,Z2573⟩,(R Z3314 u120 120)⟩,⟨⟨(R u91 Z970 91),Z5021,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z1850 104),(R Z6349 u85 85),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u37 Z2716 37),(R (R Z7211 u10 10) u74 74),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,Z5365,Z1254,Z1254⟩,⟨(R u44 Z2230 44),Z6777,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2977 121),Z7558,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4412,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1496,Z5606,Z1496,Z1496⟩,⟨Z2416,(R (R Z6914 u10 10) u74 74),Z2416,Z2416⟩,⟨Z3205,Z7839,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4917 u56 56) u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u24 Z1621 24),Z6010,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2591,(R (R Z7050 u10 10) u74 74),Z2591,Z2591⟩,Z3373⟩,⟨⟨Z1030,Z5062,Z1030,Z1030⟩,⟨(R u101 Z1898 101),Z6510,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7243 u10 10) u74 74),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1102,Z5127,Z1102,Z1102⟩,⟨(R u101 Z1998 101),Z6658,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2845,(R (R Z7280 u10 10) u74 74),Z2845,Z2845⟩⟩,⟨⟨(R u72 Z184 72),Z4112,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1378 91),(R Z5421 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),Z6835,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3099 u108 108),(R Z7625 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z648,(R (R Z4538 u56 56) u120 120),Z648,Z648⟩,⟨Z1518,(R (R (R Z5770 u36 36) u56 56) u120 120),Z1518,Z1518⟩,⟨(R u104 Z2463 104),(R Z6967 u85 85),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3260⟩,⟨⟨Z894,Z4959,Z894,Z894⟩,⟨(R (R Z1733 u36 36) u38 38),Z6166,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2647,Z7124,Z2647,Z2647⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R (R Z5183 u56 56) u120 120),Z1141,Z1141⟩,⟨(R u44 Z2118 44),(R (R Z6731 u10 10) u74 74),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2932 121),Z7349,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 Z284 72),Z4198,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u27 Z1396 27),Z5463,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2359,Z6871,Z2359,Z2359⟩,⟨(R u121 Z3150 121),Z7754,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z705,Z4628,Z705,Z705⟩,⟨Z1540,(R (R Z5848 u56 56) u120 120),Z1540,Z1540⟩,⟨Z2553,Z7003,Z2553,Z2553⟩,Z3291⟩,⟨⟨Z926,Z5003,Z926,Z926⟩,⟨(R Z1789 u36 36),(R (R Z6218 u10 10) u74 74),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2693,(R (R Z7178 u10 10) u74 74),Z2693,Z2693⟩,Z3564⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3861,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z5307 u56 56) u120 120),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),(R (R Z6755 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2948 57),Z7512,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4326,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z1430 91),(R (R Z5505 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2392,Z6891,Z2392,Z2392⟩,⟨Z3193,Z7786,Z3193,Z3193⟩⟩,⟨⟨Z761,(R (R Z4710 u56 56) u120 120),Z761,Z761⟩,⟨(R u91 Z1580 91),Z5966,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2579,Z7033,Z2579,Z2579⟩,Z3321⟩,⟨⟨(R u91 Z979 91),Z5026,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 Z1857 104),Z6377,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u101 Z2732 101),(R (R (R Z7216 u10 10) u74 74) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5372,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2239 44),Z6800,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2981 121),(R Z7582 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z565,Z4440,Z565,Z565⟩,⟨Z1501,(R (R (R Z5668 u36 36) u56 56) u120 120),Z1501,Z1501⟩,⟨Z2429,Z6923,Z2429,Z2429⟩,⟨Z3209,Z7843,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z789 16),Z4928,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1645,Z6026,Z1645,Z1645⟩,⟨Z2600,(R Z7082 u85 85),Z2600,Z2600⟩,Z3380⟩,⟨⟨(R Z1037 u88 88),Z5066,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1903 101),Z6550,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2797,(R (R Z7247 u10 10) u74 74),Z2797,Z2797⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1106 24),Z5140,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z6714 u10 10) u74 74),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R Z2853 u120 120),(R (R Z7284 u10 10) u74 74),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4146,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1382 91),Z5428,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2325,Z6843,Z2325,Z2325⟩,⟨(R Z3103 u108 108),Z7693,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z669,(R (R (R Z4576 u36 36) u56 56) u120 120),Z669,Z669⟩,⟨Z1527,(R (R (R Z5783 u36 36) u56 56) u120 120),Z1527,Z1527⟩,⟨(R (R Z2484 u80 80) u108 108),Z6982,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3265⟩,⟨⟨Z904,Z4968,Z904,Z904⟩,⟨Z1752,(R (R Z6189 u10 10) u74 74),Z1752,Z1752⟩,⟨Z2662,Z7135,Z2662,Z2662⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5197,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2129 44),Z6738,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2936 121),Z7358,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z300,Z4226,Z300,Z300⟩,⟨(R u27 Z1402 27),Z5474,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2367,Z6875,Z2367,Z2367⟩,⟨Z3172,Z7758,Z3172,Z3172⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4640,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1544,(R (R Z5863 u56 56) u120 120),Z1544,Z1544⟩,⟨Z2560,Z7007,Z2560,Z2560⟩,Z3297⟩,⟨⟨Z931,Z5010,Z931,Z931⟩,⟨Z1812,(R (R Z6228 u10 10) u74 74),Z1812,Z1812⟩,⟨(R Z2698 u120 120),(R (R Z7184 u10 10) u74 74),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1202 24),Z5320,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2217 u108 108),(R (R Z6761 u10 10) u74 74),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2953 57),Z7526,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4344,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1461,(R Z5542 u36 36),Z1461,Z1461⟩,⟨Z2404,(R (R Z6903 u10 10) u74 74),Z2404,Z2404⟩,⟨Z3197,Z7791,Z3197,Z3197⟩⟩,⟨⟨Z770,(R (R Z4720 u56 56) u120 120),Z770,Z770⟩,⟨(R u91 Z1590 91),(R Z5977 u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2583,(R (R Z7039 u10 10) u74 74),Z2583,Z2583⟩,Z3341⟩,⟨⟨Z989,(R (R Z5038 u56 56) u120 120),Z989,Z989⟩,⟨(R u37 Z1879 37),Z6400,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2748 u85 85),(R (R (R Z7222 u10 10) u74 74) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3641⟩⟩,⟨⟨⟨Z139,Z4072,Z139,Z139⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5386 u56 56) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z6807 u85 85),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7592 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4464,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1505,(R (R Z5721 u56 56) u120 120),Z1505,Z1505⟩,⟨Z2433,(R Z6946 u85 85),Z2433,Z2433⟩,Z3220⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4941,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6062,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2623,Z7089,Z2623,Z2623⟩,Z3386⟩,⟨⟨Z1063,Z5077,Z1063,Z1063⟩,⟨(R u37 Z1970 37),Z6558,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2804 u102 102),(R (R Z7253 u10 10) u74 74),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1110 24),(R (R (R Z5153 u36 36) u56 56) u120 120),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2093 121),Z6720,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2857 u120 120),(R (R Z7288 u10 10) u74 74),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4156,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1387 91),Z5443,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,Z6847,Z2345,Z2345⟩,⟨(R u121 Z3132 121),Z7721,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4594,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1531,Z5793,Z1531,Z1531⟩,⟨(R u121 Z2516 121),Z6990,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3271⟩,⟨⟨Z913,(R (R Z4975 u56 56) u120 120),Z913,Z913⟩,⟨(R Z1759 u102 102),(R (R Z6197 u10 10) u74 74),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2676,Z7159,Z2676,Z2676⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1150 24),Z5215,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2160,Z6744,Z2160,Z2160⟩,⟨(R u121 Z2940 121),Z7384,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4264,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1422 91),Z5487,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2376 u102 102),Z6879,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3180,Z7763,Z3180,Z3180⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4662,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1548,Z5910,Z1548,Z1548⟩,⟨Z2567,Z7024,Z2567,Z2567⟩,Z3306⟩,⟨⟨Z935,(R (R (R Z5017 u36 36) u56 56) u120 120),Z935,Z935⟩,⟨Z1817,Z6237,Z1817,Z1817⟩,⟨(R u37 Z2706 37),(R (R Z7205 u10 10) u74 74),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5333,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2224 44),Z6770,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2973 121),Z7533,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4364,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1476,(R (R Z5568 u56 56) u120 120),Z1476,Z1476⟩,⟨Z2409,(R (R Z6908 u10 10) u74 74),Z2409,Z2409⟩,⟨Z3201,Z7834,Z3201,Z3201⟩⟩,⟨⟨(R Z774 u80 80),Z4907,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1597 91),Z5996,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2587,(R (R Z7044 u10 10) u74 74),Z2587,Z2587⟩,Z3355⟩,⟨⟨(R u24 Z1006 24),(R (R Z5051 u56 56) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1894 101),(R Z6425 u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7226 u10 10) u74 74) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4088,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1331 u10 10),Z5397,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2278 37),(R Z6813 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7596 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z4500 u56 56) u120 120),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1509,(R (R Z5747 u56 56) u120 120),Z1509,Z1509⟩,⟨Z2438,Z6954,Z2438,Z2438⟩,Z3240⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4945,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6096,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2632,(R Z7097 u85 85),Z2632,Z2632⟩,Z3443⟩,⟨⟨Z1068,Z5091,Z1068,Z1068⟩,⟨(R u37 Z1974 37),Z6568,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2824,(R (R Z7259 u10 10) u74 74),Z2824,Z2824⟩,Z3745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29292 ok29292)
