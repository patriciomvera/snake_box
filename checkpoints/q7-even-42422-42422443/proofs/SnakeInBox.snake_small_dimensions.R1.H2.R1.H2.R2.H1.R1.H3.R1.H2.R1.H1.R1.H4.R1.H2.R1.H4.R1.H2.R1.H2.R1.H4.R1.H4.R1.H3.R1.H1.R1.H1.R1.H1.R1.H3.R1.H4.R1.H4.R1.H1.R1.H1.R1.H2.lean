import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s23341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810742500255236140) (lf 57349) (lf 57349)) (node (lf 2023609) (lf 9150621013826612281444) (lf 2023609) (lf 2023609)) (lf 1144037465621479582) (lf 9445881521099734106334)) (node (node (lf 14295441555) (lf 109964250579008) (lf 14295441555) (lf 14295441555)) (node (lf 103916399665325) (lf 15972810803) (lf 103916399665325) (lf 103916399665325)) (lf 1908841) (lf 3293455)) (node (node (lf 14966579355) (lf 1144039659006836836) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276696404162) (lf 15972810764) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 69826438291503) (lf 3408231)) (node (node (lf 1044936279962468516) (lf 1117002670025932840) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510272597) (lf 7305757420083579682852) (lf 6510272597) (lf 6510272597)) (lf 8658034793) (lf 711654512359882780))) (node (node (node (lf 1204359) (lf 1116999921515298860) (lf 1204359) (lf 1204359)) (node (lf 4362543145) (lf 108856349188104) (lf 4362543145) (lf 4362543145)) (lf 17248821469) (lf 70926889590897)) (node (node (lf 5838725143) (lf 116561655914580) (lf 5838725143) (lf 5838725143)) (node (lf 9298023808194401697948) (lf 1112516664463523908) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136904835915945) (lf 3309867)) (node (node (lf 1843353) (lf 1144052856904466556) (lf 1843353) (lf 1843353)) (node (lf 15638012101) (lf 846766893925957646) (lf 15638012101) (lf 15638012101)) (lf 1657395039200706664) (lf 3359091)) (node (node (lf 3020201997) (lf 9297942734051098345516) (lf 3020201997) (lf 3020201997)) (node (lf 14832853203) (lf 122058944790596) (lf 14832853203) (lf 14832853203)) (lf 17114816747) (lf 1026906486276390940))) (node (node (node (lf 4630814725) (lf 878307492533633076) (lf 4630814725) (lf 4630814725)) (node (lf 9150449853405299277976) (lf 10335182874) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 128108474425541) (lf 141304358772929)) (node (node (lf 10404368998033204142098) (lf 1026937272601968724) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325087) (lf 12616957960) (lf 12819325087) (lf 12819325087)) (lf 15906726115) (lf 3178821)) (node (node (lf 125905692565667) (lf 7084324429206577840156) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 1071965570347876366) (lf 7449862223) (lf 7449862223)) (lf 1728691) (lf 3383707)) (node (node (lf 3154436111) (lf 1144024269400817728) (lf 3154436111) (lf 3154436111)) (node (lf 12839492374438441861204) (lf 127558247841886) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224768189) (lf 109961767116830))) (node (node (node (lf 1206988891270258692) (lf 954865384912748602) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 33539064504365) (lf 16577495108) (lf 33539064504365) (lf 33539064504365)) (lf 8707908163813707907236) (lf 3547567)) (node (node (lf 14832345243) (lf 1026943873429831776) (lf 14832345243) (lf 14832345243)) (node (lf 1153027620231151800) (lf 990876586591076364) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13429788193594314358828) (lf 3342667)) (node (node (lf 6912598055) (lf 1035913683719208988) (lf 6912598055) (lf 6912598055)) (node (lf 121510330785989) (lf 8191345245313766752282) (lf 121510330785989) (lf 121510330785989)) (lf 16712114357) (lf 878307490654584856)) (node (node (lf 1482805) (lf 125357748256868) (lf 1482805) (lf 1482805)) (node (lf 53332690001951) (lf 8117459212916736180292) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345000124) (lf 109962438205480)))) (node (node (node (node (lf 155655) (lf 864785695783780396) (lf 155655) (lf 155655)) (node (lf 1564839) (lf 1144050653250650224) (lf 1564839) (lf 1564839)) (lf 70925010329693) (lf 9408965512754617893054)) (node (node (lf 14295441541) (lf 1008913531800387648) (lf 14295441541) (lf 14295441541)) (node (lf 139100906021037) (lf 17181335680) (lf 139100906021037) (lf 139100906021037)) (lf 66528037642343) (lf 3277083)) (node (node (lf 1302685) (lf 1135033563021803622) (lf 1302685) (lf 1302685)) (node (lf 1630279) (lf 1062957271447273484) (lf 1630279) (lf 1630279)) (lf 139654017663206) (lf 3244397)) (node (node (lf 3959808045) (lf 8265096200508301541416) (lf 3959808045) (lf 3959808045)) (node (lf 6510272537) (lf 8191237164420267802660) (lf 6510272537) (lf 6510272537)) (lf 9445854497302812360888) (lf 837755301926486044))) (node (node (node (lf 1335435) (lf 878304193596047406) (lf 1335435) (lf 1335435)) (node (lf 8120639529) (lf 2023436) (lf 8120639529) (lf 8120639529)) (lf 15369789603) (lf 70926889525313)) (node (node (lf 14429708439) (lf 125357748478052) (lf 14429708439) (lf 14429708439)) (node (lf 4362592315) (lf 1112519962998456388) (lf 4362592315) (lf 4362592315)) (lf 128108474212521) (lf 3424565)) (node (node (lf 303139) (lf 7896161310237346398232) (lf 303139) (lf 303139)) (node (lf 876611) (lf 14764703758) (lf 876611) (lf 876611)) (lf 2023669) (lf 3408249)) (node (node (lf 7315234829) (lf 8264979109117012951084) (lf 7315234829) (lf 7315234829)) (node (lf 16846151899) (lf 140750642741316) (lf 16846151899) (lf 16846151899)) (lf 9372081034554964132026) (lf 1116999920441557020))) (node (node (node (lf 1105927) (lf 1026919680415924276) (lf 1105927) (lf 1105927)) (node (lf 105016045559963) (lf 11006271524) (lf 105016045559963) (lf 105016045559963)) (lf 125909316706469) (lf 141303956119745)) (node (node (lf 6862900449933387776138) (lf 1117009268907638868) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325151) (lf 14898937864) (lf 17114325151) (lf 17114325151)) (lf 1941613) (lf 3293509)) (node (node (lf 99517413499013) (lf 9297969746852769595420) (lf 99517413499013) (lf 99517413499013)) (node (lf 1835208) (lf 108861986488346) (lf 1835208) (lf 1835208)) (lf 8121131109) (lf 3277185)) (node (node (lf 15973343398) (lf 9371954901322555981888) (lf 15973343398) (lf 15973343398)) (node (lf 139103053766869) (lf 129757942218856) (lf 139103053766869) (lf 139103053766869)) (lf 141304224719085) (lf 1026907585788018718))) (node (node (node (lf 1206988891270258692) (lf 1008913531397734458) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 68723570860077) (lf 14764703795) (lf 68723570860077) (lf 68723570860077)) (lf 1892455) (lf 3227913)) (node (node (lf 1548445) (lf 1117015862219309152) (lf 1548445) (lf 1548445)) (node (lf 1614019) (lf 11006148620) (lf 1614019) (lf 1614019)) (lf 139104127590573) (lf 3277149)) (node (node (lf 11745419427) (lf 1117002669354844190) (lf 11745419427) (lf 11745419427)) (node (lf 14832804037) (lf 8560289133987883630618) (lf 14832804037) (lf 14832804037)) (lf 16443547861) (lf 954870333587488792)) (node (node (lf 11363716797751741530148) (lf 136352864600176) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 105785658228184424664186958) (lf 8560280149878373056580) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2089087) (lf 963877533915988008)))) (node (node (node (node (lf 548899) (lf 1008900883859898412) (lf 548899) (lf 548899)) (node (lf 2023591) (lf 1466487) (lf 2023591) (lf 2023591)) (lf 15101321437) (lf 70927023841377)) (node (node (lf 954848893111255172) (lf 105562445316160) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 139101174472877) (lf 1112496872717058108) (lf 139101174472877) (lf 139101174472877)) (lf 62129454227497) (lf 3227941)) (node (node (lf 1843359) (lf 138547794247792) (lf 1843359) (lf 1843359)) (node (lf 127007083520135) (lf 1044956066809085964) (lf 127007083520135) (lf 127007083520135)) (lf 1144045712696983726) (lf 3260783)) (node (node (lf 7181131823) (lf 8412724196293774934056) (lf 7181131823) (lf 7181131823)) (node (lf 8120868889) (lf 120958896275516) (lf 8120868889) (lf 8120868889)) (lf 2056315) (lf 109961632899100))) (node (node (node (lf 1597603) (lf 1026916381881040942) (lf 1597603) (lf 1597603)) (node (lf 12416622745) (lf 417806) (lf 12416622745) (lf 12416622745)) (lf 1876069) (lf 70926620958785)) (node (node (lf 1253527) (lf 136352864755832) (lf 1253527) (lf 1253527)) (node (lf 8523341883) (lf 1062970470351863900) (lf 8523341883) (lf 8523341883)) (lf 1049465172316979368) (lf 3359035)) (node (node (lf 29140078370853) (lf 9150548914451132366872) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925315) (lf 15972810766) (lf 1925315) (lf 1925315)) (lf 2007219) (lf 3539321)) (node (node (lf 130304812884133) (lf 9371954891426951331886) (lf 130304812884133) (lf 130304812884133)) (node (lf 9224371956933029675162) (lf 129755660517446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889361469) (lf 1144021518205829148))) (node (node (node (lf 2617368583) (lf 1116991672963498036) (lf 2617368583) (lf 2617368583)) (node (lf 9224227824150620029082) (lf 846775147242684452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 134705812644037) (lf 1157564759124213952)) (node (node (lf 8043618172539877081226) (lf 1008923977362178134) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441222253865320508) (lf 17180917768) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 68727060930661) (lf 3227975)) (node (node (lf 8412526040113757855906) (lf 864776897878818844) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14698602707) (lf 129752707727386) (lf 14698602707) (lf 14698602707)) (lf 8389566549) (lf 94567328669740)) (node (node (lf 434227) (lf 9298276011418640646208) (lf 434227) (lf 434227)) (node (lf 139103053717661) (lf 140753327095916) (lf 139103053717661) (lf 139103053717661)) (lf 141304224653501) (lf 1134993976845107230))) (node (node (node (lf 1216014782356905990) (lf 102263910432826) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 35738221912093) (lf 14899634270) (lf 35738221912093) (lf 35738221912093)) (lf 131407277777095) (lf 3244301)) (node (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1062939679260966924) (lf 1613893) (lf 1613893)) (lf 1135037413930598572) (lf 3318163)) (node (node (lf 15503515783) (lf 900818892795314216) (lf 15503515783) (lf 15503515783)) (node (lf 1761367) (lf 108862657576996) (lf 1761367) (lf 1761367)) (lf 991351) (lf 1026904287253135384)) (node (node (lf 16443220149) (lf 9150593983432754987092) (lf 16443220149) (lf 16443220149)) (node (lf 140202833862871) (lf 8707863109667572662340) (lf 140202833862871) (lf 140202833862871)) (lf 115457138711704186634616894) (lf 1026927928699289640)))) (node (node (node (node (lf 1204357) (lf 1035935128222482476) (lf 1204357) (lf 1204357)) (node (lf 4362543157) (lf 1466376) (lf 4362543157) (lf 4362543157)) (lf 1843423) (lf 70927023808577)) (node (node (lf 954862087519273092) (lf 1135012668542779456) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 139100905971869) (lf 990899678147739716) (lf 139100905971869) (lf 139100905971869)) (lf 136904835916005) (lf 3424553)) (node (node (lf 1581213) (lf 1135043458626453624) (lf 1581213) (lf 1581213)) (node (lf 1035945575395639430) (lf 10334978062) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 70926084186217) (lf 3441009)) (node (node (lf 1342130966965354530) (lf 9150611973642008690728) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376104027) (lf 130854501072956) (lf 6376104027) (lf 6376104027)) (lf 17114833147) (lf 963856091493089308))) (node (node (node (lf 2483101701) (lf 1135014320159031342) (lf 2483101701) (lf 2483101701)) (node (lf 16711688377) (lf 122057803939854) (lf 16711688377) (lf 16711688377)) (lf 59930162274341) (lf 141304359002337)) (node (node (lf 50029859676187) (lf 139651400097918) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953575599) (lf 98312) (lf 12953575599) (lf 12953575599)) (lf 7449976939) (lf 3408193)) (node (node (lf 88253503491431971867082756) (lf 756690506821730332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128657491771530) (lf 1044942872669356046) (lf 128657491771530) (lf 128657491771530)) (lf 2056403) (lf 3416479)) (node (node (lf 15839232173) (lf 963880283500363828) (lf 15839232173) (lf 15839232173)) (node (lf 68725987057749) (lf 127558113624156) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658419772) (lf 783713205909569566))) (node (node (node (lf 108862792450183) (lf 864793392365174842) (lf 108862792450183) (lf 108862792450183)) (node (lf 35738222026805) (lf 12616958003) (lf 35738222026805) (lf 35738222026805)) (lf 130307497435301) (lf 3195139)) (node (node (lf 51131384569883) (lf 1117010368419266646) (lf 51131384569883) (lf 51131384569883)) (node (lf 17248559295) (lf 1153029265336860680) (lf 17248559295) (lf 17248559295)) (lf 13429788193594314408036) (lf 3162443)) (node (node (lf 8412526040113757855876) (lf 1117002669220626460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1744981) (lf 8560136011600552755226) (lf 1744981) (lf 1744981)) (lf 7852433461) (lf 774702708119928856)) (node (node (lf 1482931) (lf 1008923977697722454) (lf 1482931) (lf 1482931)) (node (lf 1135028616763703452) (lf 8560172059089269456956) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139104664395965) (lf 878296496611885096))) (node (node (node (lf 1237139) (lf 1135009370007896122) (lf 1237139) (lf 1237139)) (node (lf 68723570810925) (lf 15570231400) (lf 68723570810925) (lf 68723570810925)) (lf 9076870068535266394310) (lf 3162383)) (node (node (lf 52228882915343) (lf 1117018061242564708) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953940565910645915652) (lf 14764703756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129856897071) (lf 3424613)) (node (node (lf 10920940896786378440740) (lf 1008916278968844328) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1108007568553951382) (lf 129753378816036) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089207) (lf 1116976279800709144)) (node (node (lf 1515699) (lf 1144037459111051360) (lf 1515699) (lf 1515699)) (node (lf 140202699612319) (lf 8707863122861712195676) (lf 140202699612319) (lf 140202699612319)) (lf 141304358887615) (lf 1116999921246863400))))) (node (node (node (node (node (lf 155653) (lf 878300894926897196) (lf 155653) (lf 155653)) (node (lf 1564851) (lf 1117018059967430756) (lf 1564851) (lf 1564851)) (lf 1144037465621446814) (lf 9445881521099734106302)) (node (node (lf 12147990681) (lf 954870336271843392) (lf 12147990681) (lf 12147990681)) (node (lf 103916399665309) (lf 15973376110) (lf 103916399665309) (lf 103916399665309)) (lf 62129454243941) (lf 3326223)) (node (node (lf 14966579351) (lf 1144039662764933220) (lf 14966579351) (lf 14966579351)) (node (lf 954873085387358340) (lf 17180917772) (lf 954873085387358340) (lf 954873085387358340)) (lf 110621361578709332567834702) (lf 3424615)) (node (node (lf 127554691580068) (lf 1135017068535447592) (lf 127554691580068) (lf 127554691580068)) (node (lf 8120885333) (lf 8117414159328276348964) (lf 8120885333) (lf 8120885333)) (lf 113643749955258445950943288) (lf 783712106397941788))) (node (node (node (lf 1335431) (lf 1135014320024813612) (lf 1335431) (lf 1335431)) (node (lf 4362543129) (lf 122052099334152) (lf 4362543129) (lf 4362543129)) (lf 2105569) (lf 70926889590881)) (node (node (lf 10268893319) (lf 117661167083606) (lf 10268893319) (lf 10268893319)) (node (lf 9298023808194401632412) (lf 1062957276212330564) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 128108608430249) (lf 3326251)) (node (node (lf 15101075609) (lf 7822131139562495524888) (lf 15101075609) (lf 15101075609)) (node (lf 127556839325892) (lf 12616957966) (lf 127556839325892) (lf 127556839325892)) (lf 1007733) (lf 3424627)) (node (node (lf 7315234853) (lf 6862999537914772619308) (lf 7315234853) (lf 7315234853)) (node (lf 16846135515) (lf 127556503011396) (lf 16846135515) (lf 16846135515)) (lf 17114816731) (lf 1035935127148740636))) (node (node (node (lf 1351813) (lf 109964250480692) (lf 1351813) (lf 1351813)) (node (lf 1531963) (lf 12013748250) (lf 1531963) (lf 1531963)) (lf 128108474425509) (lf 141304224751841)) (node (node (lf 10404369013426501156891) (lf 1026937276360065108) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 17114325179) (lf 13153894408) (lf 17114325179) (lf 17114325179)) (lf 16846266603) (lf 3195205)) (node (node (lf 99517413531813) (lf 6862972507520915324956) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989263) (lf 90170288537626) (lf 6375989263) (lf 6375989263)) (lf 9224480056518695862450) (lf 3408255)) (node (node (lf 7449468943) (lf 1008911877164236864) (lf 7449468943) (lf 7449468943)) (node (lf 12839366271999406669852) (lf 129757271130206) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067180253) (lf 963877533244899358))) (node (node (node (lf 147336437276676) (lf 954870335869190202) (lf 147336437276676) (lf 147336437276676)) (node (lf 33539064504349) (lf 13288128563) (lf 33539064504349) (lf 33539064504349)) (lf 9003056068993060733092) (lf 3383707)) (node (node (lf 12684861595) (lf 1035951072684589152) (lf 12684861595) (lf 12684861595)) (node (lf 1597507) (lf 999883785980035084) (lf 1597507) (lf 1597507)) (lf 139104127639781) (lf 3277145)) (node (node (lf 11745435815) (lf 9150620974244193681436) (lf 11745435815) (lf 11745435815)) (node (lf 14832804051) (lf 8560280126788628873242) (lf 14832804051) (lf 14832804051)) (lf 16980549861) (lf 109961364463640)) (node (node (lf 11363464596172608782372) (lf 1117018065336205412) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 69825498701903) (lf 8707755023276515573828) (lf 69825498701903) (lf 69825498701903)) (lf 9445872513899808129212) (lf 109964250382376)))) (node (node (node (node (lf 286727) (lf 878307491996762156) (lf 286727) (lf 286727)) (node (lf 1564823) (lf 1144052852273938544) (lf 1564823) (lf 1564823)) (lf 8657838175) (lf 2105473)) (node (node (lf 14295670937) (lf 1026926277485690944) (lf 14295670937) (lf 14295670937)) (node (lf 106115557138605) (lf 17180917879) (lf 106115557138605) (lf 106115557138605)) (lf 62129454243881) (lf 3293467)) (node (node (lf 1302681) (lf 1144040762276560998) (lf 1302681) (lf 1302681)) (node (lf 12027664488512300269574) (lf 990900775847247884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131407344877742) (lf 3309933)) (node (node (lf 7181033517) (lf 9150539916047970631720) (lf 7181033517) (lf 7181033517)) (node (lf 8120885273) (lf 8707745998485074772004) (lf 8120885273) (lf 8120885273)) (lf 1153058410315284664) (lf 878304192388087836))) (node (node (node (lf 1597579) (lf 878307492130979886) (lf 1597579) (lf 1597579)) (node (lf 8120639513) (lf 107764152565772) (lf 8120639513) (lf 8120639513)) (lf 15772475619) (lf 70926889394241)) (node (node (lf 14429642887) (lf 125357748936804) (lf 14429642887) (lf 14429642887)) (node (lf 4362592303) (lf 1153029268759904324) (lf 4362592303) (lf 4362592303)) (lf 136904835670185) (lf 3522869)) (node (node (lf 11208532131) (lf 8265096191712208519192) (lf 11208532131) (lf 11208532131)) (node (lf 876635) (lf 14898937870) (lf 876635) (lf 876635)) (lf 2056437) (lf 3424633)) (node (node (lf 33538124849165) (lf 837764096207568940) (lf 33538124849165) (lf 33538124849165)) (node (lf 14967070875) (lf 120959567364166) (lf 14967070875) (lf 14967070875)) (lf 2072701) (lf 1134992877333479452))) (node (node (node (lf 1006706695) (lf 1026927929504596020) (lf 1006706695) (lf 1006706695)) (node (lf 138001394393243) (lf 12013830180) (lf 138001394393243) (lf 138001394393243)) (lf 134706081112293) (lf 1157564759124410592)) (node (node (lf 8043492070650799079562) (lf 1135023663659057236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 15570108424) (lf 1581121) (lf 1581121)) (lf 68727060930667) (lf 3342661)) (node (node (lf 125906229502117) (lf 7084387479601361141788) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839167571) (lf 120956614574106) (lf 5839167571) (lf 5839167571)) (lf 8121131093) (lf 3309953)) (node (node (lf 15973466287) (lf 1116998268758130752) (lf 15973466287) (lf 15973466287)) (node (lf 139103322218709) (lf 130857453863016) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719069) (lf 86870747643934))) (node (node (node (lf 25840603750407) (lf 1026922978950807610) (lf 25840603750407) (lf 25840603750407)) (node (lf 35738221977645) (lf 14765416540) (lf 35738221977645) (lf 35738221977645)) (lf 61029942616135) (lf 3326217)) (node (node (lf 1810589) (lf 1117015865977405536) (lf 1810589) (lf 1810589)) (node (lf 1630403) (lf 846766893925957644) (lf 1630403) (lf 1630403)) (lf 138554371817700) (lf 3293533)) (node (node (lf 15503515811) (lf 8412490009113151242280) (lf 15503515811) (lf 15503515811)) (node (lf 16443482325) (lf 9445777885523826507802) (lf 16443482325) (lf 16443482325)) (lf 16443547829) (lf 963877532842246168)) (node (node (lf 12685090997) (lf 1135043458961997944) (lf 12685090997) (lf 12685090997)) (node (lf 105784551419033653416149022) (lf 8707854102468317904964) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023726687) (lf 1008898684836642856)))) (node (node (node (node (lf 9518817198302440767492) (lf 1008913530458210348) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2023575) (lf 84665818103816) (lf 2023575) (lf 2023575)) (lf 141302345490653) (lf 70927023841345)) (node (node (lf 954862087519273106) (lf 107215269527616) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 139101174472861) (lf 891820490371940420) (lf 139101174472861) (lf 139101174472861)) (lf 66527500738601) (lf 3309861)) (node (node (lf 1286297) (lf 138551552344176) (lf 1286297) (lf 1286297)) (node (lf 1035945575462789314) (lf 1153042459476590604) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 62129856946281) (lf 3285391)) (node (node (lf 1342104577880981538) (lf 9150593959243499175976) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8120967193) (lf 122058407919676) (lf 8120967193) (lf 8120967193)) (lf 8523849851) (lf 109964250284060))) (node (node (node (lf 7158066364012550996100) (lf 1035935128356700206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16711622837) (lf 1466382) (lf 16711622837) (lf 16711622837)) (lf 59930430971973) (lf 70926084087873)) (node (node (lf 1515673) (lf 136352865214584) (lf 1515673) (lf 1515673)) (node (lf 4228243487) (lf 1062971565098647603) (lf 4228243487) (lf 4228243487)) (lf 1117020816129196200) (lf 3391803)) (node (node (lf 55528357437477) (lf 9150593950447406153752) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925339) (lf 17180917774) (lf 1925339) (lf 1925339)) (lf 2056439) (lf 3187075)) (node (node (lf 12617883812) (lf 7084387492795500675124) (lf 12617883812) (lf 12617883812)) (node (lf 1810525) (lf 130855172161606) (lf 1810525) (lf 1810525)) (lf 68727329366077) (lf 756691608145297438))) (node (node (node (lf 4764852231) (lf 1116999922052169780) (lf 4764852231) (lf 4764852231)) (node (lf 1126003273486450842) (lf 882803944261713956) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 128108474179749) (lf 1157564758855778496)) (node (node (lf 1286173) (lf 1026938375871692886) (lf 1286173) (lf 1286173)) (node (lf 1441222253865320504) (lf 990899676335603720) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 62129722662957) (lf 3260743)) (node (node (lf 8412490009117514285188) (lf 9150449837458353291292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430134419) (lf 130852219371546) (lf 14430134419) (lf 14430134419)) (lf 8389566517) (lf 102263910064186)) (node (node (lf 483379) (lf 9372062987713613070400) (lf 483379) (lf 483379)) (node (lf 1135030266232520916) (lf 140753461313646) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224522429) (lf 1144001176099864606))) (node (node (node (lf 1216014783430647814) (lf 107214866874426) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 68723839311917) (lf 16577708126) (lf 68723839311917) (lf 68723839311917)) (lf 131407277777063) (lf 3260685)) (node (node (lf 17044242358287) (lf 1035953271707844708) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459221260487139394) (lf 12616957964) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 138554371768492) (lf 3342687)) (node (node (lf 8486285992611741450374) (lf 900822191330246696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376054855) (lf 120957285662756) (lf 6376054855) (lf 6376054855)) (lf 1040503) (lf 1026927927625547800)) (node (node (lf 9002857885867424759972) (lf 9150593984532266614870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862815) (lf 8707854103567829532742) (lf 140202833862815) (lf 140202833862815)) (lf 141304358985967) (lf 1035935127954047016)))) (node (node (node (node (lf 1335429) (lf 94567329038380) (lf 1335429) (lf 1335429)) (node (lf 3825639465) (lf 2023432) (lf 3825639465) (lf 3825639465)) (lf 17248821471) (lf 70927023743073)) (node (node (lf 1237015) (lf 1135014321366990912) (lf 1237015) (lf 1237015)) (node (lf 139100905906333) (lf 999906881429028932) (lf 139100905906333) (lf 139100905906333)) (lf 128108608659657) (lf 3162411)) (node (node (lf 1843357) (lf 1144050654123114616) (lf 1843357) (lf 1843357)) (node (lf 13490512069) (lf 882790193923571726) (lf 13490512069) (lf 13490512069)) (lf 13577380161132323242088) (lf 3457393)) (node (node (lf 1342130966965370914) (lf 1035920280788975656) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6241869851) (lf 140750105870396) (lf 6241869851) (lf 6241869851)) (lf 16980599019) (lf 963877533110681628))) (node (node (node (lf 4630585349) (lf 1144021519413788718) (lf 4630585349) (lf 4630585349)) (node (lf 12416524441) (lf 135804584968206) (lf 12416524441) (lf 12416524441)) (lf 107598678076773038304280644) (lf 141304359002305)) (node (node (lf 50031738724379) (lf 963886881576763476) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575583) (lf 114696) (lf 12953575583) (lf 12953575583)) (lf 893035) (lf 3440961)) (node (node (lf 88255274378863047984037892) (lf 9150341751067296202780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989319) (lf 1062957271447273486) (lf 6375989319) (lf 6375989319)) (lf 2056371) (lf 3441021)) (node (node (lf 129754989961380) (lf 9298167918430513791028) (lf 129754989961380) (lf 129754989961380)) (node (lf 53332555767837) (lf 129757136912476) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792886373586534460) (lf 810734803673841694))) (node (node (node (lf 1188963496369373188) (lf 878307492936286266) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35738222026797) (lf 12617932860) (lf 35738222026797) (lf 35738222026797)) (lf 134705543946405) (lf 3227907)) (node (node (lf 51131384569869) (lf 1135024766928781398) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559225) (lf 1044957166320730120) (lf 12953559225) (lf 12953559225)) (lf 13429734148749317144620) (lf 3195211)) (node (node (lf 1368103) (lf 1135017067730141212) (lf 1368103) (lf 1368103)) (node (lf 5704933445) (lf 7305793443383040573466) (lf 5704933445) (lf 5704933445)) (lf 16980582645) (lf 878296495538143256)) (node (node (lf 1532083) (lf 1026938376207237206) (lf 1532083) (lf 1532083)) (node (lf 1135030266232471708) (lf 8781532987974186729532) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139104127525053) (lf 878300894658461736))) (node (node (node (lf 1269907) (lf 1135014320964337722) (lf 1269907) (lf 1269907)) (node (lf 68723570745373) (lf 16577790056) (lf 68723570745373) (lf 68723570745373)) (lf 9076870068535266394278) (lf 3211535)) (node (node (lf 52231030431771) (lf 1117018065000661092) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377215173) (lf 14898937868) (lf 125908377215173) (lf 125908377215173)) (lf 69826572574767) (lf 3457381)) (node (node (lf 128104447402149) (lf 1026930677478359080) (lf 128104447402149) (lf 128104447402149)) (node (lf 1108003719927611542) (lf 130852890460196) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023655) (lf 1116999920173121560)) (node (node (lf 1564857) (lf 9298276029010826690656) (lf 1564857) (lf 1564857)) (node (lf 140202699579551) (lf 8781713156148537688168) (lf 140202699579551) (lf 140202699579551)) (lf 140204578824415) (lf 1135014319756378152))))) (node (node (node (node (node (lf 286725) (lf 837764098019508268) (lf 286725) (lf 286725)) (node (lf 1466535) (lf 1117019159479058534) (lf 1466535) (lf 1466535)) (lf 1843297) (lf 9445881521099733975230)) (node (node (lf 14295474329) (lf 963877535526600768) (lf 14295474329) (lf 14295474329)) (node (lf 139100906021045) (lf 16577839214) (lf 139100906021045) (lf 139100906021045)) (lf 66527500755045) (lf 3162395)) (node (node (lf 14966841503) (lf 126456924340326) (lf 14966841503) (lf 14966841503)) (node (lf 1026930679425286276) (lf 891816085010481164) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 110620845065368920025317422) (lf 3309929)) (node (node (lf 127555698237606) (lf 1144024267790204968) (lf 127555698237606) (lf 127555698237606)) (node (lf 5839167513) (lf 7305793448880598712356) (lf 5839167513) (lf 5839167513)) (lf 141303956283625) (lf 878297595318222876))) (node (node (node (lf 1597575) (lf 1144008872681259052) (lf 1597575) (lf 1597575)) (node (lf 8120705081) (lf 127550328561672) (lf 8120705081) (lf 8120705081)) (lf 6913040483) (lf 70926889590849)) (node (node (lf 14429659287) (lf 123158725222496) (lf 14429659287) (lf 14429659287)) (node (lf 9298010295745849426076) (lf 1112518863486812228) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136904835899593) (lf 3375413)) (node (node (lf 1843393) (lf 7895918115857467949080) (lf 1843393) (lf 1843393)) (node (lf 876623) (lf 13153894414) (lf 876623) (lf 876623)) (lf 1007715) (lf 3252619)) (node (node (lf 4094009357) (lf 7084360466799689891884) (lf 4094009357) (lf 4094009357)) (node (lf 14832853147) (lf 129755526299716) (lf 14832853147) (lf 14832853147)) (lf 17114816699) (lf 107212853608476))) (node (node (node (lf 1613957) (lf 963877534721294388) (lf 1613957) (lf 1613957)) (node (lf 4094124059) (lf 16577151002) (lf 4094124059) (lf 4094124059)) (lf 130307497681093) (lf 141304224751809)) (node (node (lf 10404369013426366930962) (lf 116561319690324) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12819226783) (lf 13288128520) (lf 12819226783) (lf 12819226783)) (lf 16040943843) (lf 3227973)) (node (node (lf 125905692598437) (lf 6862999529118679597084) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449731087) (lf 103364428267546) (lf 7449731087) (lf 7449731087)) (lf 2007157) (lf 3473791)) (node (node (lf 61026049777679) (lf 9150593972437638709312) (lf 61026049777679) (lf 61026049777679)) (node (lf 12839492374438441861148) (lf 130856782774366) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067180221) (lf 1008893187278503966))) (node (node (node (lf 147337511018500) (lf 963877535123947578) (lf 147337511018500) (lf 147337511018500)) (node (lf 68723570860085) (lf 13289021510) (lf 68723570860085) (lf 68723570860085)) (lf 9003074083391570215076) (lf 3178761)) (node (node (lf 14832345243) (lf 123154631360608) (lf 14832345243) (lf 14832345243)) (node (lf 565315) (lf 1044919782924828684) (lf 565315) (lf 565315)) (lf 130307900350637) (lf 3178845)) (node (node (lf 11342766215) (lf 1116978477548830748) (lf 11342766215) (lf 11342766215)) (node (lf 14295916741) (lf 8707854079378573721626) (lf 14295916741) (lf 14295916741)) (lf 16980549845) (lf 109964250251288)) (node (node (lf 93091568025198314593337380) (lf 126457259884646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701855) (lf 9445624786226239815748) (lf 69825498701855) (lf 69825498701855)) (lf 9335178535360133824700) (lf 954855489308098600)))) (node (node (node (node (lf 286739) (lf 109964250415148) (lf 286739) (lf 286739)) (node (lf 2023615) (lf 9372081032898448162936) (lf 2023615) (lf 2023615)) (lf 8657838173) (lf 70927023841401)) (node (node (lf 14295670941) (lf 1026927930309902400) (lf 14295670941) (lf 14295670941)) (node (lf 139101174472885) (lf 17181892736) (lf 139101174472885) (lf 139101174472885)) (lf 66527500754985) (lf 3326235)) (node (node (lf 15100797081) (lf 136348770959472) (lf 15100797081) (lf 15100797081)) (node (lf 12027736546106338197510) (lf 1153030364848504844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139654017663150) (lf 3342701)) (node (node (lf 7181017123) (lf 8265105207707556298792) (lf 7181017123) (lf 7181017123)) (node (lf 8120967253) (lf 107764756545596) (lf 8120967253) (lf 8120967253)) (lf 1121531563521933496) (lf 864776899690758172))) (node (node (node (lf 1335443) (lf 109962840858670) (lf 1335443) (lf 1335443)) (node (lf 12953526453) (lf 135802839924748) (lf 12953526453) (lf 12953526453)) (lf 15504007331) (lf 70926621089889)) (node (node (lf 7895918115861830975622) (lf 126457260564582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 1153030368271532102) (lf 4362592287) (lf 4362592287)) (lf 1117020816129425608) (lf 3359031)) (node (node (lf 15235063971) (lf 9150539907251877609496) (lf 15235063971) (lf 15235063971)) (node (lf 1486246157188972610) (lf 15570108430) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2007267) (lf 3449251)) (node (node (lf 59926403915789) (lf 9150593962542034059310) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569883) (lf 122059079008326) (lf 14698569883) (lf 14698569883)) (lf 70926889492573) (lf 1135014318951071772))) (node (node (node (lf 4764803079) (lf 98965375549492) (lf 4764803079) (lf 4764803079)) (node (lf 855787295844221082) (lf 11006828580) (lf 855787295844221082) (lf 855787295844221082)) (lf 130307766132933) (lf 1157564759124410560)) (node (node (lf 8043618172539944263818) (lf 1135023667417153620) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11806492703664705601592) (lf 15838576648) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 59930565189677) (lf 3162439)) (node (node (lf 125905692565637) (lf 9297996768450533867548) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430150867) (lf 122056126218266) (lf 14430150867) (lf 14430150867)) (lf 8121131061) (lf 85771235647516)) (node (node (lf 130854635823270) (lf 1135012667536048192) (lf 130854635823270) (lf 130854635823270)) (node (lf 123709890928797) (lf 140753058660456) (lf 123709890928797) (lf 123709890928797)) (lf 141304224719037) (lf 1116979578335592478))) (node (node (node (lf 43433863667727) (lf 1026927929907249210) (lf 43433863667727) (lf 43433863667727)) (node (lf 35738221977629) (lf 14764925020) (lf 35738221977629) (lf 35738221977629)) (lf 108203214782563847118798886) (lf 3178765)) (node (node (lf 14832607389) (lf 1135030260728823904) (lf 14832607389) (lf 14832607389)) (node (lf 1728707) (lf 882795691481792524) (lf 1728707) (lf 1728707)) (lf 130307833233580) (lf 3342685)) (node (node (lf 11745419399) (lf 8486276985408123666472) (lf 11745419399) (lf 11745419399)) (node (lf 16443416773) (lf 103365099356196) (lf 16443416773) (lf 16443416773)) (lf 16443416757) (lf 1008889888743620632)) (node (node (lf 12416622757) (lf 8265105231896812109908) (lf 12416622757) (lf 12416622757)) (node (lf 105785658228184424664121374) (lf 9445723865418042146884) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 115457138711704186634747998) (lf 1008913530189774888)))) (node (node (node (node (lf 1106053) (lf 1026915282369413164) (lf 1106053) (lf 1106053)) (node (lf 9076653869361316282518) (lf 90163376324616) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15101321437) (lf 70927023808625)) (node (node (lf 954862087250788484) (lf 1116998270033264704) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 103915996946589) (lf 1112497972765573188) (lf 103915996946589) (lf 103915996946589)) (lf 66528037642281) (lf 3326245)) (node (node (lf 12953297049) (lf 139651063988336) (lf 12953297049) (lf 12953297049)) (node (lf 963880284776317062) (lf 1153043558988234764) (lf 963880284776317062) (lf 963880284776317062)) (lf 70926084202605) (lf 3309935)) (node (node (lf 1342130966160048162) (lf 8486529186987256873000) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1549291054145634328) (lf 127555966140476) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8389615675) (lf 954848892238331932))) (node (node (node (lf 1089541) (lf 107214061568046) (lf 1089541) (lf 1089541)) (node (lf 12953526441) (lf 2023438) (lf 12953526441) (lf 12953526441)) (lf 59930430971941) (lf 116061638510497148659695712)) (node (node (lf 17044376608787) (lf 138551888011388) (lf 17044376608787) (lf 17044376608787)) (node (lf 8523341871) (lf 1062971569863491678) (lf 8523341871) (lf 8523341871)) (lf 1117020815994978472) (lf 3350935)) (node (node (lf 55528894308389) (lf 900812294920142876) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794187) (lf 882808885621522446) (lf 1794187) (lf 1794187)) (lf 2023603) (lf 3219847)) (node (node (lf 129754989961380) (lf 8264979113515059462196) (lf 129754989961380) (lf 129754989961380)) (node (lf 51133398294557) (lf 140750776959046) (lf 51133398294557) (lf 51133398294557)) (lf 68726792364093) (lf 878294296917508126))) (node (node (node (lf 13355901063) (lf 1135014320561684532) (lf 13355901063) (lf 13355901063)) (node (lf 1126004372998078618) (lf 1112496871106445348) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 134706081079493) (lf 1157563659344150720)) (node (node (lf 33537051025421) (lf 1035945575126450262) (lf 33537051025421) (lf 33537051025421)) (node (lf 1441222253865304120) (lf 1044942872669356040) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 68727060930605) (lf 3293511)) (node (node (lf 8412526037914533249156) (lf 9298023790048298139676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698569875) (lf 140747824168986) (lf 14698569875) (lf 14698569875)) (lf 7852564565) (lf 702645114081869848)) (node (node (lf 417827) (lf 9372081002112122585152) (lf 417827) (lf 417827)) (node (lf 1008927827197329564) (lf 7305793462074738245692) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139104664527069) (lf 1144021518340046878))) (node (node (node (lf 1216014783430770703) (lf 1116994971498381370) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 68723839311901) (lf 15570108467) (lf 68723839311901) (lf 68723839311901)) (lf 131407143526599) (lf 3293453)) (node (node (lf 52228882915351) (lf 125353654616164) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463387459588) (lf 13153894412) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1957999) (lf 3539297)) (node (node (lf 1384489) (lf 8412580081105698816040) (lf 1384489) (lf 1384489)) (node (lf 122609976631495) (lf 122056797306916) (lf 122609976631495) (lf 122609976631495)) (lf 974951) (lf 1035935126880305176)) (node (node (lf 417831) (lf 1117015860944175200) (lf 417831) (lf 417831)) (node (lf 140202699612375) (lf 9445723866517553774662) (lf 140202699612375) (lf 140202699612375)) (lf 141304358985951) (lf 107213658914856)))) (node (node (node (node (lf 1597573) (lf 107213927350316) (lf 1597573) (lf 1597573)) (node (lf 3825639449) (lf 103358119960584) (lf 3825639449) (lf 3825639449)) (lf 17248821469) (lf 70927023743041)) (node (node (lf 2080579607) (lf 1144019867797536832) (lf 2080579607) (lf 2080579607)) (node (lf 7084401006900703232156) (lf 1112511166905303108) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 128108608659625) (lf 3195179)) (node (node (lf 15101075613) (lf 1144050657881211000) (lf 15101075613) (lf 15101075613)) (node (lf 128106595147973) (lf 999883785980035086) (lf 128106595147973) (lf 128106595147973)) (lf 1657395039200723052) (lf 3482023)) (node (node (lf 1417261) (lf 9150620980841263448104) (lf 1417261) (lf 1417261)) (node (lf 6376087579) (lf 108864805060676) (lf 6376087579) (lf 6376087579)) (lf 16980599003) (lf 1008892087766876188))) (node (node (node (lf 2483134469) (lf 837768496066019380) (lf 2483134469) (lf 2483134469)) (node (lf 16711622825) (lf 140754065293326) (lf 16711622825) (lf 16711622825)) (lf 107598678076773038304280612) (lf 141304358969569)) (node (node (lf 50031738740763) (lf 1008922874092453972) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114341567) (lf 10334978056) (lf 17114341567) (lf 17114341567)) (lf 909419) (lf 3522881)) (node (node (lf 88255274414894044026257412) (lf 6641602571436743295004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7449731143) (lf 1071964470836232206) (lf 7449731143) (lf 7449731143)) (lf 1859795) (lf 3539325)) (node (node (lf 129754989961380) (lf 8265006138411358617658) (lf 129754989961380) (lf 129754989961380)) (node (lf 68725987057693) (lf 130856648556636) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768237) (lf 837756401438113822))) (node (node (node (lf 1188972292462395396) (lf 109963646165050) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35738222026781) (lf 16577429564) (lf 35738222026781) (lf 35738222026781)) (lf 9003074085041039229124) (lf 3252619)) (node (node (lf 1286299) (lf 1144031966183538774) (lf 1286299) (lf 1286299)) (node (lf 17248559293) (lf 114700) (lf 17248559293) (lf 17248559293)) (lf 13429788193594314407980) (lf 3244363)) (node (node (lf 3154452519) (lf 1008892085954936860) (lf 3154452519) (lf 3154452519)) (node (lf 6241820741) (lf 8117450182627737239578) (lf 6241820741) (lf 6241820741)) (lf 16712114405) (lf 837753102903230488)) (node (node (lf 1466531) (lf 1117015866312949856) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 9445615774628938547260) (lf 1826911) (lf 1826911)) (lf 9445872513900345131228) (lf 878304193193394216))) (node (node (node (lf 1728659) (lf 1144021520219095098) (lf 1728659) (lf 1728659)) (node (lf 106115557187765) (lf 15839158380) (lf 106115557187765) (lf 106115557187765)) (lf 9076843046387410583718) (lf 3244303)) (node (node (lf 10671579287) (lf 1135032459752079460) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 15570108428) (lf 117111478853765) (lf 117111478853765)) (lf 61030076833839) (lf 3539301)) (node (node (lf 128105521160357) (lf 1035937876733116456) (lf 128105521160357) (lf 128105521160357)) (node (lf 1108007568553853078) (lf 140748495257636) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023639) (lf 1134990678310223896)) (node (node (lf 1515687) (lf 9372063005305799114848) (lf 1515687) (lf 1515687)) (lf 1144037465621479638) (lf 140204578824383) (lf 1144021519011135528))))) (node (node (node (node (node (lf 548869) (lf 878304193461829676) (lf 548869) (lf 548869)) (node (lf 1466519) (lf 1135043453861691504) (lf 1466519) (lf 1466519)) (lf 6510338141) (lf 9445881518900173848766)) (node (node (lf 12147957893) (lf 1008911878976176192) (lf 12147957893) (lf 12147957893)) (node (lf 103916399599773) (lf 17180917811) (lf 103916399599773) (lf 103916399599773)) (lf 57731273498665) (lf 3195163)) (node (node (lf 999903581552459926) (lf 1117019164512288870) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276495052932) (lf 1044938474622779404) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140203773452463) (lf 3178861)) (node (node (lf 127555698237604) (lf 7896161319033439420456) (lf 127555698237604) (lf 127555698237604)) (node (lf 8120967255) (lf 8117450188125295378468) (lf 8120967255) (lf 8120967255)) (lf 1153058410315284712) (lf 878300893853155356))) (node (node (node (lf 1204363) (lf 1144021519279570988) (lf 1204363) (lf 1204363)) (node (lf 3825541145) (lf 1466380) (lf 3825541145) (lf 3825541145)) (lf 15504023779) (lf 70926889525345)) (node (node (lf 14429642899) (lf 123158725681248) (lf 14429642899) (lf 14429642899)) (node (lf 9298023808193998979228) (lf 1071964475467087940) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136904835899561) (lf 3391797)) (node (node (lf 1008911880251736216) (lf 9150296712871999160344) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 745539) (lf 13288128526) (lf 745539) (lf 745539)) (lf 111830139851395718072385586) (lf 3375481)) (node (node (lf 7315365933) (lf 7084387488397454164012) (lf 7315365933) (lf 7315365933)) (node (lf 14967070931) (lf 130855037943876) (lf 14967070931) (lf 14967070931)) (lf 16846250171) (lf 1116978478823964700))) (node (node (node (lf 13221798021) (lf 1008913530995081268) (lf 13221798021) (lf 13221798021)) (node (lf 94905178124558541550665754) (lf 891797393312735258) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 130307497681061) (lf 141304224555201)) (node (node (lf 10404369013426501148690) (lf 1117009265149542484) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 17114325167) (lf 14764703752) (lf 17114325167) (lf 17114325167)) (lf 16846282987) (lf 3260741)) (node (node (lf 125906229469349) (lf 7084360458003596869660) (lf 125906229469349) (lf 125906229469349)) (node (lf 1843401) (lf 107762474844186) (lf 1843401) (lf 1843401)) (lf 8389599349) (lf 3539327)) (node (node (lf 12752117926) (lf 9298167925027583557696) (lf 12752117926) (lf 12752117926)) (node (lf 12839492372788973043740) (lf 140752387571806) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067049149) (lf 1008913529518686238))) (node (node (node (lf 147337511141389) (lf 1008908580441292858) (lf 147337511141389) (lf 147337511141389)) (node (lf 33539064438813) (lf 16577511494) (lf 33539064438813) (lf 33539064438813)) (lf 9003074085041038983332) (lf 3211529)) (node (node (lf 121508719730843) (lf 123158389456992) (lf 121508719730843) (lf 121508719730843)) (node (lf 581699) (lf 1153006175592333324) (lf 581699) (lf 581699)) (lf 139104127639725) (lf 3195229)) (node (node (lf 15503532199) (lf 963880282023968798) (lf 15503532199) (lf 15503532199)) (node (lf 134705007206597) (lf 9445723842328297963546) (lf 134705007206597) (lf 134705007206597)) (lf 16980549813) (lf 954846693215076376)) (node (node (lf 11363716799950966136882) (lf 1117019164847833190) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 69825364418591) (lf 8191345268403510935620) (lf 69825364418591) (lf 69825364418591)) (lf 9445872510601273245884) (lf 954870334661230632)))) (node (node (node (node (lf 548883) (lf 954870334929666092) (lf 548883) (lf 548883)) (node (lf 1368215) (lf 16576307208) (lf 1368215) (lf 1368215)) (lf 1585337444088922204) (lf 70927023841393)) (node (node (lf 810733705035399300) (lf 1035935129564659776) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 106115557073053) (lf 882808893070671932) (lf 106115557073053) (lf 106115557073053)) (lf 66528037642341) (lf 3178789)) (node (node (lf 1581215) (lf 136352529055856) (lf 1581215) (lf 1581215)) (node (lf 127008023060679) (lf 999920069864292364) (lf 127008023060679) (lf 127008023060679)) (lf 139654017630382) (lf 3211631)) (node (node (lf 7181131821) (lf 9150548923247225389096) (lf 7181131821) (lf 7181131821)) (node (lf 6510256153) (lf 108864268189756) (lf 6510256153) (lf 6510256153)) (lf 1153058410315186360) (lf 878307490923020316))) (node (node (node (lf 1597587) (lf 109964250431534) (lf 1597587) (lf 1597587)) (node (lf 12416622761) (lf 140749501890572) (lf 12416622761) (lf 12416622761)) (lf 8634112179769926238370) (lf 70926621089857)) (node (node (lf 1253401) (lf 13423370352) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 1062970465587003443) (lf 8523358271) (lf 8523358271)) (lf 1117020816129425576) (lf 3424567)) (node (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 1794243) (lf 15838576654) (lf 1794243) (lf 1794243)) (lf 2007251) (lf 3473785)) (node (node (lf 59927477723149) (lf 9298167915131978907694) (lf 59927477723149) (lf 59927477723149)) (node (lf 16846119067) (lf 127556637229126) (lf 16846119067) (lf 16846119067)) (lf 70926889492541) (lf 1144000076588236828))) (node (node (node (lf 1543626759) (lf 107214464221236) (lf 1543626759) (lf 1543626759)) (node (lf 1126004373065261234) (lf 16577232932) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 130307766132901) (lf 9482770506747171569856)) (node (node (lf 8043618171440365453450) (lf 1008923973604081750) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 15972810760) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 68726792478765) (lf 3211591)) (node (node (lf 6641602578041397330052) (lf 8265006121918684200988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698586323) (lf 127553684439066) (lf 14698586323) (lf 14698586323)) (lf 8389566565) (lf 86870747275294)) (node (node (lf 1466419) (lf 1144019866925006912) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 130857722298476) (lf 139103322218653) (lf 139103322218653)) (lf 141304224653533) (lf 1116999920575774750))) (node (node (node (lf 1215997190170861574) (lf 1035935129162006586) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 68723839311925) (lf 16577691740) (lf 68723839311925) (lf 68723839311925)) (lf 131407277777123) (lf 3195149)) (node (node (lf 14832607389) (lf 1135030264486920288) (lf 14832607389) (lf 14832607389)) (node (lf 1859779) (lf 1044925280483049484) (lf 1859779) (lf 1859779)) (lf 138554371817644) (lf 3277151)) (node (node (lf 15503581351) (lf 774711502401011752) (lf 15503581351) (lf 15503581351)) (node (lf 1098999269653364932) (lf 107763145932836) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9298276040562678857908) (lf 1008913529116033048)) (node (node (lf 12685058213) (lf 9150548947436481200212) (lf 12685058213) (lf 12685058213)) (node (lf 140202833862875) (lf 8560289157077627813956) (lf 140202833862875) (lf 140202833862875)) (lf 115457138711704186634747966) (lf 1026913083346157608)))) (node (node (node (node (lf 1138821) (lf 1026927928967725100) (lf 1138821) (lf 1138821)) (node (lf 1515577) (lf 417800) (lf 1515577) (lf 1515577)) (lf 17248821471) (lf 70927023808609)) (node (node (lf 954862087519223940) (lf 1116999922857476160) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 139100905971885) (lf 990899676335603763) (lf 139100905971885) (lf 139100905971885)) (lf 13282196226605860028456) (lf 3375401)) (node (node (lf 15100780697) (lf 1135043454868357240) (lf 15100780697) (lf 15100780697)) (node (lf 1035937878814244998) (lf 1062977062656868364) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 70926084202601) (lf 3408241)) (node (node (lf 1342130966965370924) (lf 1026913081534218280) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1794139) (lf 129754989428796) (lf 1794139) (lf 1794139)) (lf 8523833403) (lf 954870333855924252))) (node (node (node (lf 872488965) (lf 1116999921649516590) (lf 872488965) (lf 872488965)) (node (lf 12953526425) (lf 108863664209934) (lf 12953526425) (lf 12953526425)) (lf 57731139018789) (lf 141304359002361)) (node (node (lf 32437673631771) (lf 138551888470140) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575611) (lf 1112519965414375528) (lf 12953575611) (lf 12953575611)) (lf 1925227) (lf 3375425)) (node (node (lf 55528894341157) (lf 8486258964412544385052) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925259) (lf 999906875724562446) (lf 1925259) (lf 1925259)) (lf 2056419) (lf 3391869)) (node (node (lf 15839109284) (lf 8265006135112823734324) (lf 15839109284) (lf 15839109284)) (node (lf 68725718605853) (lf 122060555403356) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672658419804) (lf 774706006654812190))) (node (node (node (lf 13356032135) (lf 1144021519816441908) (lf 13356032135) (lf 13356032135)) (node (lf 1548349) (lf 891802890870874148) (lf 1548349) (lf 1548349)) (lf 134706081079461) (lf 3162371)) (node (node (lf 51129237069837) (lf 117660831318102) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575613) (lf 1062957271447273480) (lf 12953575613) (lf 12953575613)) (lf 68726792429613) (lf 3342663)) (node (node (lf 8412526040113556504708) (lf 109961632677916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043744303020015894674) (lf 7231970438291049119770) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852564533) (lf 878287699444989976)) (node (node (lf 417811) (lf 116561655234644) (lf 417811) (lf 417811)) (node (lf 1135030266232520860) (lf 8117450201319434911804) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139104664527037) (lf 774711504212951080))) (node (node (node (lf 9961593105864873598982) (lf 1116999922454822970) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 33538661785629) (lf 15570722920) (lf 33538661785629) (lf 33538661785629)) (lf 131407143297191) (lf 3326221)) (node (node (lf 34636696870927) (lf 125357412712548) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459221259480481796) (lf 13288128524) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 69826572574823) (lf 3375461)) (node (node (lf 57727112224777) (lf 963880282695057448) (lf 57727112224777) (lf 57727112224777)) (node (lf 1108007568553951430) (lf 127554355527716) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2040055) (lf 107212585173016)) (node (node (lf 93696104730989123072213014) (lf 1135030259722092640) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122610245099679) (lf 8560289170271767347292) (lf 122610245099679) (lf 122610245099679)) (lf 141304358887647) (lf 1116985075893731368)))) (node (node (node (node (lf 1138823) (lf 1116987274916986924) (lf 1138823) (lf 1138823)) (node (lf 8120639541) (lf 107764152565768) (lf 8120639541) (lf 8120639541)) (lf 1843421) (lf 70927023611969)) (node (node (lf 5838675991) (lf 1144021520621748288) (lf 5838675991) (lf 5838675991)) (node (lf 9298023808194401697964) (lf 1044942877702815812) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136904835915977) (lf 3244331)) (node (node (lf 1581209) (lf 1144052853146370172) (lf 1581209) (lf 1581209)) (node (lf 15638012103) (lf 11006148622) (lf 15638012103) (lf 15638012103)) (lf 1657395039200723048) (lf 3539313)) (node (node (lf 4094009381) (lf 1116985074618597416) (lf 4094009381) (lf 4094009381)) (node (lf 14967087323) (lf 120959433146436) (lf 14967087323) (lf 14967087323)) (lf 16980598971) (lf 1008913529384468508))) (node (node (node (lf 4630618117) (lf 878304193998700596) (lf 4630618117) (lf 4630618117)) (node (lf 16711622809) (lf 738675004706947098) (lf 16711622809) (lf 16711622809)) (lf 130307766132963) (lf 141304358969537)) (node (node (lf 10404224882845128286226) (lf 1008922877850550356) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819325103) (lf 11006148616) (lf 12819325103) (lf 12819325103)) (lf 16040960235) (lf 3547567)) (node (node (lf 99517413499043) (lf 6862963500321660567580) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302181903) (lf 1153029265336860686) (lf 5302181903) (lf 5302181903)) (lf 1859763) (lf 3359103)) (node (node (lf 1433647) (lf 9298167921729048674362) (lf 1433647) (lf 1433647)) (node (lf 68725718556701) (lf 140752253354076) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768221) (lf 864777999202385950))) (node (node (node (lf 1269899) (lf 109964250529850) (lf 1269899) (lf 1269899)) (node (lf 68723839311931) (lf 13154803780) (lf 68723839311931) (lf 68723839311931)) (lf 9003074085041039229092) (lf 3318163)) (node (node (lf 12684861595) (lf 1026943869671735392) (lf 12684861595) (lf 12684861595)) (node (lf 17248559289) (lf 10334978060) (lf 17248559289) (lf 17248559289)) (lf 13429788191944845590572) (lf 3260747)) (node (node (lf 6912548903) (lf 9150593952646429409308) (lf 6912548903) (lf 6912548903)) (node (lf 7852433477) (lf 8191237158922709663770) (lf 7852433477) (lf 7852433477)) (lf 16712114389) (lf 864774700667502616)) (node (node (lf 1466515) (lf 1144037464077221984) (lf 1466515) (lf 1466515)) (node (lf 69825498701911) (lf 8560280145480326545468) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513900345131196) (lf 878307491728326696))) (node (node (node (lf 10403111059) (lf 109964048818240) (lf 10403111059) (lf 10403111059)) (node (lf 106115557187757) (lf 16577822828) (lf 106115557187757) (lf 106115557187757)) (lf 9076870067985174806694) (lf 3260687)) (node (node (lf 12819095707) (lf 1135032463510175844) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 15838576652) (lf 125907571875973) (lf 125907571875973)) (lf 69826438324271) (lf 3359079)) (node (node (lf 101166412513444) (lf 109962437984296) (lf 101166412513444) (lf 101166412513444)) (node (lf 9076798001593970114710) (lf 7231970443788607258660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929) (lf 1135014318682636312)) (node (node (lf 1515671) (lf 1035953266137808996) (lf 1515671) (lf 1515671)) (lf 1008928926708973726) (lf 140203773386943) (lf 783720902490964012))))))
set_option maxRecDepth 524288 in
private def p23341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x56c20f8bbe82b72ccc02f8b551606035c088811b0f0203e420c8bc681ef1cd436140bd8e9a1e0c3c4806d0322062405e832d1822019a079c00116662a2c02f8b55150e0cd43e0879101ee03cc07c811302322f1c3b1887f0802088c16986bb0e5a1abc0fb815b038220b416381c699230cd400083ff06e22ccc581833f00a60c2c36787350cde31566478062855700043e28c5516060aac5d4803f16661ee40e18bd30e9e0cdc568804b0a1a1aac3de818900ca19dc33786b50e6a1b2c33382f5071e016a155cb330f72070c5e9874f16660cdc568831b0096142c5da8469067e0aaa647cb03006e2b4262ac0010f8124ce342866c8f1b0b94030c03f00c2018a344c4ab126519fe05485ed869a0dea162c2e500df0194030c2f5009f19dc35a86ca8003017c5aa8b03151a005c0138001009e034c06a80d717362efc2ed85d90216023c5e8829703d606a42c580519022207c1c98758809f03c45998a8b150e043c084810b0eaa1e3411182c50e6a19ec027834517a601bc030878318aa07043cc809f188d013e038807500a2013c62343e396060cd401f8c3f17510b1602f8b5516060cd4337868700c6000c01f80c117520e6c61f8bbe80df042c084800101e206fc5688b3300be2d545818335002e009c01b804b00de19ec39a866f0d86018c06a80d717362efc61f8091011e176c5d4835903de2f4417282f908722df2155c30d00e2030e36887250cf90006084800080c30cdc2864001991a01845998a8b0f5e1eac2c98c9301520b141ee8001068a17b439f87410d6e043c085878d0eaa0abc11182d28003323403087af192602a416283dd00be2d5419a83d7177e0e6c58187ab0b261d340788b3315162a24000832d097a17b439f87410d6e0f8c3c480c305821a24126871304ae043c33f878d00ea0aac16843e3991a1d34581833507ae2efc02f8b5507362ccc000832d048606446488c0d00e90b1602f8b55066a0f5c5df839b160632343ce874d01e22ccc5e3810707c60b0416280010f12323c0c8832c99271e743d7833507fa1e641ef8bc6991b017c5aa8b03066a034c646406198aa042408587550f3a0e243cc40018db21b6c36f87330e6a1c4c336867b0d1201d40388001001201840c480be9923017c5aa8b03066a0f5c5df80d70736019c3c4818f0659323e02f8b5516060cd43c18c8d87ae035c5df4c8b8d7a1afc39e4c898e5a1aa2358c7410d61321e16281c6990b017c1428c489907059c23e4c81887e150a63fc577094e162262ec57718b931f629c85e098b30b1c28548e598b2239448686311121316662c8c7d0c5a221a63ec62f0c622392356c2bd05c11a5e0bc81f70d5a1a5a63cc79d0c461eaa355c2c318f1198633086aa83cf07440f34c7b8af21664300491192221894310889092232444317889898f3017c0ed85a504a931de396872a98eb009c00b85990bc215942b3809498e7158c2f04c7180be318e0ed8c6298df16642ef4c6d8d4e1ca2635cc6b11da18944434c6b8c4618c444c4c698a6e177262ac2c918a9319e2b385e098cb198435e4c63856e093262ac05f01523152390c5770ac208cc2c446638cc61c842934c61884e11f235cc6b90d4f1ce43534c5f8b4a181234cc6bb0e5a1a6237fc7410dfd31762ad85888e371c7438d4c5b8b32150a62cc8950c6623a262bcc570c52183c44e4c579132187448f4c5587f6041a629c1db0af216942a14801900204cc09888489003205409a880083e707640f94c51974a16b45cf491b98a206840d18afe8c27245c48d8613112931465bc81a915d1313e3158916989b1bfc3a08696989706a425d84dc8397166430141c9839208240e545e7874a032a2f1c5e70a56178a624c1db0b3e094a621c1db04991fae2bb8c428fcb1fac3fb838d0fc9311e1558c4585a607dc35686b6930f15dc4c344678af605ac216847a88c3118429684669823304436c4c43847a157c2c64c41939227e431789fc940f272c5038613141130fe075836907a930f62b4845c8e0b08ec0c2465f8cbe1c12384c7090d8b1c9436249938472163a18bc2eb062d26362bb8933847a163a0c3c1870416181a498c52b0a720dba0c3c57906f214e43004183830607f40c3492d847a1632495c92b125a24c41c08932931708fc2c74987847e1632497c92f131e264c1c0898a925f24bc4c68383131124be1c3838d130d24ae494892f070624aa494c387071a24a261dc55d0b0d30e6399869a986f0b9433686c105ea0d6403480d307b130d6172843300760bda32ec0650ce2197436282f6986710cc26d4c318ce630be38986e8985b0b9421c804105ed30ae1a78542985305ac0b4850a984f00e40bb805c984b197c3504c23806200a4610c4bf0671307e02082e505ee04f436486f10d2530761d38542983712fc276469d8e6a1a72604cc090d3930661d583388d2300f43488064982f013402e4c158ab6162a609c23d02fd1b3639986cc8d5b1d043564c118e6619b2607c05300e50fce164859907e50c9634d867900e60c940ca4c0d8cda302e39986788d0b1ccc3424c098e6a19ea603c70b0de219d2348c13b0ce21c9434843f38af20fcc31c8604980b0b0c2d28250980715e42838a0582de11fa4cfc99f140a12444ce499f8906121c4cf4c018906109421e4bff814a0de25fec21904b20b32236c42508d9) (q (ReplayFast.packedGroup 6 0x15fc2c581070f7e02dc15382d510b1162e04d806f027207dc3e880b7054e21e416ac6ab0c9d041e04d860b04ea095c11282d50d7a1afc39e86bb0e5a1aa42bf806f027207dc2a381e7020e1aac32782a70f761f4c0f782810b261edc2dc84c912350a9e20d84210383070406b8b2901f22eda0e0cadd02e703e457d41078136182c037813904ea095c06981f705460a840f781b7099216ec2dc80d7077a165456e88670f7a03e420d8afa813701bc09c81f70002026c15380b7020e1aac42c88790c4a21d2083c6130c122264306889c813709d40698017004e15dc2c581f10abe025a037c27501a607dc037817303e2026c10681c1020e00020e0c09b05920702304c6190c4a247a04dc27503ee034c037817303e203c404d80010e9a0c92083c58b1222225448b86291219026e13a81f701a601bc0b981ef01360a8c0db8027002e017c08380b10122083c0e3821303e2076419b81c109d6182428585f3084e150c1b284630932044432a4609866e09d40fb80d30c7e01bc0b981ef01360a8c0db805f020e02c40e084eb004e005c048821303e21824498844d0b1a108c32a41c183ee0444328409b80de017c083820f038e04e431f80b1013609d40fb80d302e607bc19b86ab05021434277891b104a206c3ff84fb18ae2c0406b8b2914da29a45b981a110121d643ff82230382311a0b9c05f002e009c150808f058202c4083406f84ea034c0fb805f020a01bc298852b03e20954150406f820604140fb810b022205cc0378655000105ce00b802701a6023c0ec8577042a162c2bb81f70b1a00a400f83490ca212ac24f81730bee0722349c0710cf3016c33c87330cc90c96192806f80de31ac62788e88c7f0cd4069811107ad0c9608882a78f7e1f4431287cc848710541eb413981a609d40fb824302720a9c02f8b19002e009c0478abd009602bc0ce813d15bd04e602f8b1915be09d412181ef1686068409c80af157a0646025813d80ca19bc39a866700b504e602f827503de2d0c0948adf034207ac0f081f701a62c6409e8b4d0486290c5228029003e2af40258419024e0414081821500ca19d433686f10e661a4c1928139037e070c0ba817716a605cc2398b4e827b034c02f8adf16320d0c31f8b4b04860e6419b8191168e0b943a78b43034204a403286750cee1bc435a86930d961b8419684bb16a21d440f0813d086213aa3a8c2e5002e009c04b835905e91d3e02f80d304ea2b7c58c83430c7e2d2c1218191168e0b941cc81f703de0a9c0ce81b100ca2d44361c67709761ad4350c6e10659090e02f8adf006e2af20c8c19100be2b7c0698b19068618fc5a5839904ea07dc03286750cee1bc435a86a10dc21b0c5a884bb065a00443a88199036e090c0f782a08d87064419b84eb00be2b7c218844d08b22d3c5a181290d2205dc55e463f866a1aba0c8c05f15be0cdc0ce81a9034206445a8427581a60cd413a863f0d5f107c1eb427d8466023a126c2c1049909d635780d3066a0f5c20a81f7022209f406a8add15f603e43df82750fa109f619a83d7024204442108001082a0f640fb8017004e2c8c52e8b9301f2023c1b587bf0fa218943e682330b1507de19a812502320f5c13e81f70c7e1abe35780d901ae2bca357caf901aa2e4231fc05f0d5d07de13e8c71021e047c08c81250f3a1d543c481f700021b0c31f83930f4d1b0e3c0879d066a017c20087af07ca2e4c16dc245169907de3d5860b0d8607dc11c86ac84fb049408c811f002e009c16e82db000209f463c87a70e9a157c048474d8aee162a13ec27d05ba0004092833502320f5c087811f0e9a103402f8017004e2be45a5808f03de0a2c5b981a1100a02dc3db474d80be005c01387c510ce02dc56f808f03de0a2c5a181a1102109f608c811f002e009c13e808e8e57091406a87888d1315dc34446698e4a19a2361cc790f4d1ae60e487b88b1f15dc2c746af968a2b7c06d8b4a8a0f15dc60a43e38d72079a155c23f1829091e18f834883ef1e7430887ae83232d0c22c84f082b7074c12340f38182182c355863d0f7a1f2c3e6859504be15c41128547059a1aec35e872d0d7e1cac39e85830b72125424784c909aa1ecc3e487b7028a06da060c2a9055e1ef435587d2817b1d0439f406f98d62252036c39d01f20302000c0f301d6056c07983e300020cd402f8b55166601bc07c8bc708021aac58183d7017a02dc06a80b90ea62e6c2ed8bd1035212ec03286750cee1bc435a86a10dc2065c036832c817b2a340ad83350002017c5aa8b3300de03e45e383ff01e60f541a68a8908020f5c2cc85650a8616ac1f186ab16060cdc01580290f12018c122867517361bc42ed870b17a206a425d84df017a10c40e48507085d03ce0ad805f16aa2c0c5df80d701e606445da81f70e9a323c031867706361ad45d486cb06ba0bd20fbcbbf02b6000419a805f16aa2ccc03780f9178e10043558113023203a45cd8c75048a21e44338859077209bc430808d107906460ad8b0300be2d5406b8b3300de03e45e382e7192101be0ad800100be2d54581819100de2efc06b80e90f0101be0c8815b000201bc07687808323056c155800100be2d545448b9b048a1ef415f824c80df056c0008c8f0e9e017c5aa8b03066a034c06a8c8d07aa2e6c2ed835906d22f445d481a900dd0626027806482b7) (ReplayFast.packedGroup 6 0x21843e8854299bb010c0a9802d0121336e15f8676913b19ec33e87ff01ee19a444e85ba99b303e40384cd7834216ec66ac66d18161d2a669c45918bd33461c483c2999f1ffc0344ccd8b9e13aa005c6750cda3094605800a99970d441fa8378999316ac2754cc78cda01a2662c04708b20c1a640c44b1901330e213847a998318dc2f0474b868a1d2a65fc34d06f132f61cd80c499430e646504cbb8c26018a65cc30b196f0bd436686c0996b10dc17b489d807e227409982f687d70fac37786d299671b3c3ff8062996315942f04caf8d9a1992656c03b0d8a324a655c5f707f932a66058070981301dc6048194994f04a40ca4ca58a7a1192651c4710625328620383c2993f15a422f4c9d832a1a8c3504443825a110a64dc49100b9326606e8c6a992f070c0ca4c95807e324e1ae82f4992304ac0194c8f86ca150a39bc0dd0e6d3236224845b0a85320e1d582d498ff17dc3284c118086304263cc46b06191b5622886d498eb012c02d4c6b80f6032a630c03700c5317e0228369060d315e01f82f4989f0dcc3924bfd89761962494c04b00e11e0e05880b30429110e221846f085d1d2e0258749838601ca39cc04b00e51cde03d80908e6b0e841d184490a8501b62d282c3049d002607c806d001201c2399c02d011d1cb623883168e4b014c1854723809619b46058072801701cc00581948e3b0dc41854227806e089a389c2e50f051976172865c83e315d40f841878af2061a2c1c393125111b62ba846c85eb0b9417a42f985ca0be2179c2e505e50bde17282f68ae315c42c145f18ae617c22f7c5730bdd0c36173830c83c707440f141e583a207920f4c1d103d10c2e173830a8df30aa45fe467783b619da293c72d0a4d1ad639686f88d471ad435146958d6a1a52346c6b50d191a0e35a86828db31cd436c40138e6a004a37dc71d0df51bc639c87368d671ce435946e38de21d2a36fc7130e911b7638986e28cb71c9432d46d18e4a1b4232cc7330cb1195e39986568a4f1c8c293432d8dbe0cb236dc6dd06591b6636d832c8cb31b6419640138cb2004a32dc65b0025195e32b8012981f0cfc60742ab8aee0aaa060c2b501810d4e2bd8c8282730d4c09c41cb8af2072a626c23d18fd30ee2bd8c608bcf017c2f3498b8aee262a5ffc5771875264e2bb8992925b15dc49640cd80be0332064c05f0191033e02f80ce81a3017c068431985d60c62189c2eb062518062bc860084ab076c12a425383b6094a301c5790c05032e02f80ca86af0bb41ab458d8aee16322c4c5770b11161e2bb85868c0f15e4303447d8af611f2502c57b140911fe2bd847e88f315ec23c447b8af611ea18ac2eb062910be177842e86030ba4180430785d20c1a182c2e906092f762be8bfe86ef15f41bb437f8afa0dfa1bcc57d06f10df62be837c8a6b0ba45ee44dd8a6a1372623c397182b0d641ea46ef8e261bba608c215016607b40474c0581ee199a5eec04706ce116c1834861874621825b0c1750862054a38ac373065a0c2c36d87350d9d114637887148883110422885428cdf1cd43374ae38086054a04fc05305ce199c33d86cf00b6017403880730616027c159815d044d197601f81ad08721972337c66f0d2f06a40324227881e016c113869694db0e7c20a83fe948b31340bc49dd8e12136a48fc38500b50936174824c8cd71ad433549178b022772488c5b507892276026840e82b305f410a415182b2006c0a848998ac6179211bc22d046e023a44ac34f076121861d08542905b003406246b98ca21ae432946878e6a1a1a412c3630a850c0e17483029013199c3ffc7350cdd1f4e0a281828fa30bb419c47cd85d2011c18247cb97ae16b45ee47c583b63012374c6e90e261b1a3e0c39f07a91efe1c783c68f731ee458780d915c51ee606a80db16c11d062d180f28d371d0434d425183b60b0412847b38a861cf417783388e071cb438147af869a150a3c4c0c5001a0662002c00503311e0e01f84330cb91e061ac83d88eb30c841a4475386ba1e323a7c2e90e9d1d4660380688e9f0114183467f8afa19fa1bdc3fd0afa02a41bd47418e661b02127c1db049d090e1cf82428e7f1cf419c45ed8afa17b239ec4c7098a150a385c39f082a03ac1eb46f5881a0f02373c0eb07a91b86057809085ab106c16a46bf8bfe100235ec5f70a191ae62ad85e48d53105461f46778b3e093a327c2ef0a8518fe20483c48c271ad433b46098e6a1b9a302c57d06f517361cf85f7082610022e0c05f00f6179a2ddc03700c9162e2be857907f91376102853f08f5103e01b805c85ab17dc20042d18b8217342a1427584ea0192153c1df03ba00ca13acc0709b909360228369060507c60af846c83831bc43854139814e0de2083c5790586317a079c5790c0903062c985730c1e13ec2f7409b80be076c126406f802e009c069827500de07ac059808e80df09d412b81f700de026c30581070f7e1f4406082d10d6e1d0439f813901e61f2c3e985730b2617bc27a84fb0d7104e604d860b03ee01bc08387bf04ea095c06082d10d7a1afc37a87d101a60cd41eb87c5077a049c57c8b29015e2b1c01b804b081e0d0c3494107820e026c037813904ea034c0fb8335016e0a9c1eb81f1080207020f8c3370af21aac15182a110ea07bc0f8858d036e13ac2528348820f026c037813903ee))) (q (ReplayFast.packedGroup 6 0x191411c85069bd303b46ee4de78ab6161a6b5c4fb0c3a165c6b54255857e0952496c8c111f2158449648c1871a0e4c460808b0ee1379648d81b71029378e15f850c80df01bc3d04de18052005c43cccf1131a05520b9c05f15ba05cc56f483d80be0a24624482d90b220f41378878832f30e4342819703260cac4164ddf882a049a6eec5d307ad318601b804b18c201726edc28b0371376608d83489a0f10c468c4ccf8cf600dc66748ed863e1cb22cec56111d905e6110859d02f123b6119858c919708cc2b081f28f570cfc68343bf828606ca1dcc3b911da0efc45e43bd866a107c1ea43bb8bb613ba1dcc3b907760ef446543b98f2a0ee43d54dd78d8a1b6a6eac2eb05da36826e9c6370a0d37462af89868de71a0c37945d98bb2150a6e6c39f1b99373e1eb83d5067217642e383630c9d37362088400934b0d0c4d24d1b8a861cf41778d5c995f014c63c4c17866200ca301c0f1015e049a233c6d70d06180a011c02308ce0c5a3a4c0391a351a2e01e8cea8653302c3a44327809a305c6578c78801f0c9c00783291b9a09143458c250331373612280d9018901fe03f80fd0195372e0f7814e9b9330c40334dc788ae111c2a14dc5808607bc0aa802d03ba04ae0958c108e4b0cfc3924dc38bb6107c07684f107ae115c22388609a0f014c60586cd1a0e01ca6e0c04d06e60fac185430186360c02392c6cd1816014c392807106e235fa6dfc04b180930560698c148dd30bd437483c09b7b1b240e084d89b7702a41bc4db986360c0a6dbc3c5197732ec3764db5882e0d226becd7d00d136ce06b87529b631b141794d4d873e104c6a64daf9afa019a691c0551a4536b6004866c9b57042c1ff4da9873e0ff26d3c02d003602526d2c1311715368e17583389b430294302413d809600dc09e49e7867e1c924d9c5d50b962f424d2c0f91251268e0d5806881130224040803292830de44954277991a09c6023830684cf09c413b8267136524f64d18263127a09644a042639346097413189a492fb279c4c0848912f902ee02580bb00b9268e49f89a304da269a6cac1db03b236526cecd9d1b3f06a40d38af29b3b2c5c57f4d839b062bda6cdc0eb06d2011404b4d99807e019233cc04b0cf201ca6cbc0ed0ba60f6a6cac0ed05ba174c15040098d0a302c1a180089a3300fc68c40a7814e00ca6c9c47506313646199857b0af2144258bcb9703562de2577caef08722c5a6c7c1f90b1901de029833f00ed34d62a68d3492c312344b049e7892a122c4f342c5807e0b126c6c3331b1715ec2bc85089b13014c0258ac49b0f012c02e4d8580aa0c5a6a1c043011d01e603c808e93e30cbc19a820700b20a9a4f7c49f0b1924ae495858313db27b41c4838513e127b64f7838f13e5160e1c88583071627b24f1c49b187527860218093012207646a1497b92f6278c4f0849313d1278e248849513c525ee4bf8981091e25ea6c1c37315f5360633680649aff03c41ff4d7d98620f0a6bdc35d078135e6029830c87db17ac1f64d77875604041ff4d758dd20f1a6b9c2f50dd20f0a0aec03700961ce4038840f00b60acc04e815d044d07ae0f5808e9ae301341854d6f81ae35b601f80628d3312ac496416980660a9c0b482148b3b1a64169459b8b36167419c4d6b856a17ba6b4c6530ca2156c49644db807a10d426d4d678b2e056a6b2c5930bdd358e13781e69ac312fc2774d5f8b3203ca31fc3990c7d351607c839d1a8a01c26aec39f0671356e01e81ad00c9353e1738d4e9ab30ccc2764d5781c20e941ea4d5586660f52654c4131955323e1b68c8e817732a433240058d3a1ffc25d81a90db2019c03280bb00090cb61968c2f078131ae06e810118d5354e2bb84ae9aa3196c3384d2f889a306a386cca1073234ba34ac6950e19353e63c84b91a7535362e783d2827704a409d4c07806e136e26d8c0700c91cfe175873e9a9700ec6494d49897e14326a3c6c10dc1351634186a09a7315ac69c4d4380f2085267bc33d19ed35061d483a71a6134fe1d483389a7b014c19f80709a771b4436d46e180760bd402d83590dc134e60a581f29a6f12ec36c4d1d819e34740654d35843e15c2301c1c3181d0b0e2d282c30c0534ce1d783ad1a63111422a85429a5f30bc196469188621a42696c3410cb134ae1b18d0a9a530e7c1e94c618cce1ffc6304195897a0652693c047075e0eb4646830698f30cf463c4a4582be29140f84d2585ce018260cc73d183130861758c209a47015c10a4d2180e230340314d1f897e306602f8c189a3b0b0433b4d1b82ee305a68ccd0d00c5345e0d48712881310241e04d1588e212c2689c5cf0a0d33c62b08cf08bcf179c06783d701fe19da030c35d00c101d61a180f900e9344621083d69a1f0194686c04f05ed342e26184c10a85342604780910ada07ca24bc5810a2e125a683c30d037e11a42854d0586e60c2a681c1a1192f12f40948c969a03009c0484cff90c2150c261833899fb082c0e54cfb85d20ce267cc33d08d60c343678cf7897a1b6267ac3430e7133ce022830499b30d0c66c4cf184661d32677c07d06ad33b622c87cc81330c340618c0e8127026400c809299d706840324ce9833a0192602c03702ee32d4602840e99cf111422a82fb10c20f64672c4e30671338e0d085ba99c30eb42a14cdf901201923e8c5d50b86) (q (ReplayFast.packedGroup 6 0x354a496c5db01da090a47ec56308c51d0e19e87428f030d0c6a242a398f60a8a141c54f050515363128df284cf0cec6e0426384ce098a26dc1ad09b5087e10f854c8773034c1dc459797fe3782008c6210b2d003e008800e8e5b0cfc6274583815e160a370c20513e101060208cb48d3f00e465a428789060a1a342c33f1af1196e2af89ee888710846cb43b58202320a0f8c48703e10c364ee82f683af0a346f641d58c860aaa0cdc0a50bd904e62628442817f15f409c406b8aba3132009c03f05ca075c0ea8013033a019450b866d0096195a009c06b0026176c0e981d5017e10c42778d61096e0ccc540830d007e1a7c61286c50cea0be46b680d30f0106660f78150817f01ac00985db09e501ae009819914c62964035803f1482017c1d281a5184202fa0ccca59007e0b940eb81d500a6195c33681a500c902fe0328a810cea12f461281d303aa06940cc406b80d6035452c406b85ca075c0e981d518d635b433a866d184a1a1405f80c500d60cac0cd40618b9e0f5a009c01314d100861d280e107ad004e64a86cb0c2635b406d82e5007e075c0ea86c10cae012c02986850042004c5408a13144228744248a2307320182186c1c30335018606e807b00be283c1a282e5039e07541248049142a12f40e181a11939012602188fc8043035c6364013807e0b940eb81d50026014c32b86c11929004e0098933007e0b940e780611442283c5098a2500f60c7c39680150092015c63580d301b6287401082491259018617281d703aa012c186401385ca004c03040218042073c5108a0f142628741248d228027004c370430d8cae1b046494013807e0b940eb81d500a60cfc32b865b00261b0433e86cf05ea303c18683b5037e11a436d84b70a151b860698933007e0b940eb81d50dc2307c5238a130096301452b8657147e00b433686650d82019402e82f7033a2d8260fc043183e012c6028a48983f07540e88c1e948f01ec069803f03aa07445238a57183f285421b81a1183d295e17281d703aa012c32b86651a8d291e03d805f01b6034c01f82e503ae073c0ea852306ba315c36086570096283c50e81ef04921e0c04746e1807e0b940eb81d51442291c0258c0500f6195c52b86650d82010c370493381ae35bc4998c6d83ae074c65e4c6b83ae075401f8d511ad9316662c8508982b062c039492d8f0607aa48fc41507a924060218dca91fb07bc29187831a85170662b8c151ad9039607285c08493037c12480ff019123e60698d2491eb08fc3a648df923e0c2a460c6c10d96302c335815c91530d740d482c4911732b4338464f85da193a435c55f0b0d114e19084530f9921261d58c6a906301341df4815864211341824801809a0b9c67c47ef99ee1b3a3e4c04d0cda1b341df47a1868601c23b8c35918ad1d1e190824c8e87014c6a746f9869a0dda35dc3991a591ace02283028d630c8467945f18512336a2a6cdef18da34d22a4c07b0191148e175805719210efe19d8d048547181c08382bd05450b3e2a7859509a216e2143c16109f211b2141c27309ae16e20fbc5490926056e1148570810707bc0ab406f80de0cdc27680831116056c14141e3823e023a0adc083111619140fb408380de020c014801702b623e467881e280df01bc47c82871116056e041815a80df020c00b802719e20b3c03782ab0536023a037c08319e20cdc014801709d606dc0aa806f0d123762167ccf1066e00a400b81b90366055411e850709d50a1e0418337050e37ec47c864504721d342af82cf09d606e2167c017004e0a3c04b4287810633c4141cdfb11f1056e47a862f0001020e0ad808310d60a0c41e81b9050e01ba141c08310d6056c02f8815050631c4624888b11fa09cc57982bf83522e5a141c08310d6056c014801703c63214141806e84470afc0e340838106222c1678223051a07da111c15b0106222c1678ddb102a00a400b82231b390b3e041888b02b60b3c16e81b8859f056c014801703c7055c6f240838106205412d83bf0552212410c860b059e1aec64481e703c615142a6880111f21fbc34c88a8877f020c40a815b1236020c00b80290447054c21188df1152230449684ab11f1020e47a815b0372056c11180830a461aec64483be8b2f151c24a8570877f0efc0db408384be096412e88fd10921e8431c86370106237c6fa88f88a470aa430581b90a4601bc14a86f91091148e30581b9052e212410c82ce877f04bc1df82970c6e212447c82191bdd0efe09788fd00de0a5442482190aa60792169c55303cd088e3058901077e1d1c63287430d660b2c11187a10236237c328829b05a5088e154825d0445056e305833700be23d427585d1189221ac0ad88f90c8a18dc321888b1202237c15482d30f4209741df87430e8e1acc63282239ace0b3c05b82230f92042c3b843bf8b2e0aa46b585ef106213d40e442d380be312443585970552044c08487710f92088c1f285f10e8e3194169415b80be0cdc27585d1189221ac27688f50c1637e4445815b0f42046c0898df682b70aa4112825d059e1aec35b8c8918ee1ac46fe815b0a46079c2b88849092a0efc3f74dfd816e1f24088810b1bed37e619b84eb0c8e37e26fdc1251bf3047c6fbc8df1beb0e4c3b84df3844a151c12f8595059e37c664585b89bdf15340f24ded845a37ae2b381f28c8b) (ReplayFast.packedGroup 6 0x39ae2d08338831f0d9422040c58d522e4a001c06300ce0e6c00186d9031e0312734c3a5008a0da40728c3f021a1cda733c3e11725399602985f70133143428481bf08d2026263bc2e718ed398e09684751c7539860a580949cbf31640e34e5d8a1231643a0431d808a0c7272dc423069139664988cb09a0719d46128d0284eb06b428a84b904e9395e5ff886b0e9d39561b48e53808a36e26e0c1a91b81119e2338cae9ca30c4c6c28cbe9c9f07ec0e349c1939a28344e04e2593ce0e647124e4d974a2e8c28c8ba89c9733c404749e98b0214644f449a381b6268a36accaf0daa144c23584b9067a1412724c39b080e0fae07c83ea9c8f2d1c5d080f916493136626815298d3158c6348464941b282c50389d1941628324e6c9d1140e282c4e649d18c2a187430789d0941b18a45064a0b8c5e186450549cd8c2a18344e64a0b8c4a282a578c2070a820de2577caef086610dc5784e458ce21b1464a4e439b3a37ca720c3a51b39038e1d780e29a23173c6884c9f88ea327a354c39f0d5129a62088a688d43005402b8cc30609001e00386a098ff106c63f4e3f8ba2358271ec0ef07ad10b60b5842d08f90fae1a1837307d6279a607c2390aba19243a649fd8c4a303a4a5cb8d03562dba49ec5410a620dba131c93d04c6252c4a2825b128d252e1358261129527264e48e3d138a18744fe4e3d8c3618cc4e949c98c5e18b430a89c88107010c0414e3b898210ba71cc1a91b8909d62d682748cff0e7c655867f0b9938de1748d5c8f430fbc19c478981ae018a351c04b0f411a362af874c800f1a343518788800b1ffc34b8007000938d6298854103b2077c1b780969c6707740ec804302a928860bb8a18854b06c415240e181c22882718c4bf1ab938be10281f9030a07740ec845902a90c76226831d06090a960ed81d90bb603b41524e2d8342292a715c44d09d5389e02381b11c4d38a60d28dc49c4f07740ec845902ad389669b86ce92ab2554132894a94430e94510424b812208c404b40e380f6092c071442b885611ea711c56b0a851cce39989009c430cf41b988310bd6387e36986ef07d1387609a82f69c3700e470d4d4f809a0cf46a74e1b82ee0c9a70cc2e70732385e69d88308fdf0b9c41883990fdd27ce2c0837313e5385606a89a3807a268a576c1a303522bb263ec803026a205a052c0a506f923f6177833109de23f427645d98a5e31f20b6c03f01ee05b417b4195832a0102073c5db01cd171e2e385d8962f06a458b429d81d207bc14e49e586c601f4048497d92fa27a44f2848d12fd384e2b4836f0a7a118a708c2f51c1f0d6448f407f81d601fa706c2950129382e07f84110cda1b042e0416d886213ca0b4c16902da0852590c1a51641341e0d28b9a948313cc5208d0707ad37f60788dfc8013035c0044e098c6e0ff26d3cda3064503fe20880fe803700b400d8da70226025a48fc39f01d6247a31fc5b10c7d371625e8dc49a0f034c68347c188221f02590c1a116410fb61a2839d01f20fb2703c2bd0a1912ce2bd85770965371601f8dc49c0b07640ee814e9c0703c469e413b82ee04ea700c5070e9a157c1ec4d238cd631d2512c64319e10c3625c84330a260c3234dca251a45065634d81949bdb03746f64cad995a352a6ffc3430cb1138627082f69bfb06fc03b4dfb8b561aba6fcc4b90a261362349c04b0d2537de2bc850e98f307bc63c4df5805a006c04b4df38cce19ec0ae4def83b2076c14e4d15863e34526f6c07b182131e663c890081ff0e7c392407f874a01fc075804300be0e9464c807b01fd37961ac87369a1f10c46874de1861e24aa6edc5770af2194a6ecc613035216ea04ec345009619b43388c0b0cd201c4039809d00b50ede1db80689b971b3c3964dc5868a37060e1800b80160192663c67d0da21cb2159c4bb196903f607e8c10844f035c63041c58bf2143a04ec09d056607141134cad995a1b020cbc24501aa065c6634d9d8ffe03dc2e04d97807e0f4c1eb835901a6013a073c3a501ce0f5a52cc1ef14b1237e02688de9af310741a44d29882234a267cccf906f135d632e8abe9ad703a46e24d6785ba19426a9c4b90a2630ca066c0e10199354616e80df024d351e07583da9a8b0bbc09680329a6b158c2324c4b8b56312a696c35d1aea352a691c6c11a95346e03e836e9a0b05640aa4cf9869a02420f6c1ed012533de4248ade878b16d406c83c499c3058c0c04cdb85720b8265ecdeb012532d617b870909bd32b63668830992303c40724c85869a2f740474c838ad20dba63cc02d1a8531de25c833d0cb131c615e860698db0dc46b84c6b873234da2e5c5bf0b96346a2d3c5a704a50c6623b8318989f04b42174c4d852a055260fc36f0129138636481c109c1303e137821e980b07640ee815496c307640ee85310a7e11740aa4a8181ca2b7a071c0e3019d29a607783d494c700b40a74695897604ec34a84de82b305ec0ac4a5980f6038c6a140cd874a033252bc1d903ba055a523c39b01ae0f12520c33309dd28fe1a6836e809f01a402782f4832b04a40ca4a31873a1962512c399097a34b2511c04d18f128860ef81db019d004e0098a30943b0d741624a1780f6038c02181ef012d28561d78ce081ff03fc509c5231821283e00e8031029d27c62b581f293df14ac29b846293bb17446af49338af6)))) (q (q (ReplayFast.packedGroup 6 0x10342d68a468b832b0457980b517222c8c6d98b450ee216ec05a8b9110922e4c1cc83431582012c1728d4b0d82302c60a8658831b0c4c18a842702e2150c66183af098e368a062c36d04ed02d605a8b8d164606345c78bcd0189063605a8e55171902d605a8ac0817303c435140b595e600ec05a877117a62d1205acaf3007601940ce8d6d01a62c8c05a8b93017219943608c751b0e0bd417b80af02ea0d642188133176902e660589a5178e1a8a05acd6d01a600ec032841f05ca2c8c0258a5d14b60e7c1218bbf0b820f546ce8565171e1b04362867b10920d8c5a280b5068a2e6415f81a10b862db47318542816b01c405a80b90cae063436d4bd3964619b43388c0b0d8a26947088b928ee319c43628771083e2f4a3b8c6710d8a1dc45e94be99816196403883971afd2f4e6a58b9097a30cfc4f38e6506e20ccc6554bcd958220c436b86831a7a26945e3c0f101ca2d125dfc39f1c152ed666e8b6c975300ec68685ba8133014c19f809896fb161c5ff855b09d52dae0a18e6e8b4316843004041873e173c6a683d706b201023a8c03f0ea2354a5aacb73177205dc5634b33887210d45f446d583861b524ddc9bb04b2271a568c53d0a6e0ec209dc03902752a3625d8e18951712ec544c33b1c3129a6295853708c927fe2458998933729a44ff8997090a266a4ffc493091a27fa534c4950912123c4ca49a189420d4a3a2c48b0a3f13dc28f473789f6147e2f7851f085f1c6c3a243b7973609145b543959a82139467d404181a61e32000c395177e01045e3891f06b203ac1218b0300022ea401f82c518ae341c36585db0c2639e21cacb0300022ea47228b0318aa01045e380d710922d52000cb0300822f1c5448001151a0ba40228395177e10bc5348bb505ce2ccc19f832108a62054181830516fa2f441b2836d007a06b422083a90b360ce40db84b70e7a04a45e981c9192e070c6128c9d134219d41db442f872a2efc5818041178e2f344248b5501ae2b4439b8bd1085e0c6c6768a8a996705dc630442f95a22ed45998c61192a05dc2358b7d17a610bc662473780822f1c5688bcd1cae21245aa839b01ae13245348bb51a9e2f4c39b8a8b96fa05dc6308b328e6f2ed40208bc715a200dc20c884916aa035c2178b33067e1cdc6b88e7106e2160c0c8442f951a00045448041178e2a2c5da8ad105d20bec1b2836d0e7a0ce41d48543025a10bc2348b33192b00dc6598684951701141748303060a0d941b6873d1a7e3232534c041178e26ce20c804892b712fc67d46dd863633b2345c50d0a1205bc23e439580822f1c000839f18be0da41748a691a5233ec2b1859b09c6177a024c31b069101060208bbf080e1a2c5e88395176a0e645688b03006e1b740248ba9008a0c0c1ac895b16aa035c65086ed0c261e224adc045060a03745e88bbf13662e6c2f180db0b6a256a4d9c36d06ca0e545da83dd15122a340718543084e3942024cad1160600dc5448001151a0d746b980d701b62d545cd807b0492012432e8b7c8dbb2b44581803715120004546831b063e2ea45e6835d1ae6035c06d8b55173601ec12480490db91a2e5998ad116061a2c5e68041177e0e545da8a8900022a344d9831b175236fc3a98b7d01ae036c5aa8b9b00f628c612480489367012c3458bcd072a2ed40208bbf15122a344d98c0b134a1a8c5aa80f119320ebc1d68a310ce21b145438d4b17512a1e0228d31060928c603d80371512000454685bb00c6036c5cd8249009206845be49b3806e2a240008a8d0cda19943c4806316aa036c03d8b9b049201246138b7c8d1701045df8395176a0c745d4848115a22c0c599834315162a1c1ae8d4b058a03dc0d08df280830e545da8041179a0f6e20f824680830e545da8e5515a22ea40208bd1186a1b046058b3307b61a8a020c04106862cca020c395176a2b4472a8ba9160600dc1758a8900022a34020835906c60dac62b8cff1a161b2c29b83390c260e941e48b550d162e6c6e186dd96fa36fc599468b95122a3406a8e1500d22df40ce8dc709e101062648395176a2b4472a8ba905ca2c0c01b841f01d62a245468d571a8e0f545aa89b30bb621845cd8d0701aa01a4336867114621b140208b7d1cc612f45e943db81e203e40728b54872b2c0c7398373192a2ea41ed8bbf080e1b4c36e86cf0c121ffc39b835919420e5406b80db015e2d545cd8a590d162df239bc6d70cd61b3c3ff804515a2013401b805b0f1202bc39b8b5487b70ba45448001151a0da41268c5f01d6107c1ed83d506422b442cd83a11ce62f340268c8d0dae2df43358c26992b0cec173803f192a2efc075841f1ce61b3c3ff80f71b3a019462b82f7072e0d6436c83db099a39ec6834c95992a1b043668e729cf7176c5e84e798d2e2f4273bc72506661eaa73ac41106911dc63b88d569ce71cb45994e7183522f4234fcd870cce03dc34f4c8b8c52097c1668c8b059d27f6249813513f939be1178dea988b15d4110815f1889282e20f834893730dcc4dc48a391620e2c4514a07939a281c50589ce962f2c5c5794e6d86b20f02717c43916ed0afe0d282be939b17a44e649ed808e38ba47ec2e911f91536154854c8b07160c4f64e63888e398a008c2290021027e19f809e9b9f03bc6e7404981d20122673c2e919cd370e0d88dc2993719a43628c9b05ed) (q (ReplayFast.packedGroup 6 0x1fde57188ca8f43157c47a47638532319a055c63b051a0b82053c0ab014d0cae19584071af51ac62058e208313067421881888d230f341b7468f87960dba2dcc1a11b8906560e181a1032913960e1803d0342002a26ec7ab0cd910ae4518762854b303435141cf9816269209dca190856297c09d8a4b040a07e40e78a7d144e137453284e5083e0a941a48a5b063e06940c28b6d17511396513842b0276292c02185b889bb289c21584dd14d6297c09d8a4b008623e471a44dd8856297c09d8a4b039e29f4513803b01c20a945198a4314b62efc0d280d514e236b403241cf8276292c0218a270856132409d8a4b09ba1204272831f0b7229942158a5f007604ec50881cf083e28cc3708d9d013d139626484e48b7329ac52f875301a638d2272c53b0a62080c0fc83491416108c20c812500021d342ee80f31381137610281f9030a2d82215c13b149608140fc845314ee28644f6818514fa2e644ac819d09ba10ac51344dd8276292c2298205008e080c0e384dd0276292c22989ed14fa12ec0fc8205030a2e640ce8959143229dc5138a47180e137e28c800089bb14fc10281dd040e077c23e805915e6142a215ca830972144c6034191939a28344ea413b832204ec53b84df033a10ac53284dd15e2328c18a8a83002a0d242728815060a29f421884b91432289c60384230a2a0002272ca8309be06745c744dd8322117a215c191085629c422fc419069110ae2158a5f040e1504184860514320b9c0c8813b14ee081409781f902fe076441889b906760dcc3678977026a276c2268a7d049a31ac535442b840e150418486051432064401c8205025e07e40bf81d9085629c441889b906e61b3c4bb80f71c3910ae0c8842b1cea29aa215c4df033a10aa0c8c13b14ee286426f819d0a6207e42a08207063e0c845328a5f0c0a01340c884a50e9a108c26e83bf14e2117c2728a6b08570d7421544e5873e382469444dd8a6207e43a6803909be067436786cd01ee352c6168a6b14fa344c6668333186e289a0c8c2070a8204ec53b831f0c0a0c8450c803909be0d1c0ce8a1908be160c51381911465117e52f835908570b14513413b840a04bc0fc817f09be14fc2988541040e1204510813b08be118c27484e505d210ac18d89e305f616343028a65125e108c00085810fee26744c78b9506e614243d08a7088571204298853f08be132410281f902fe076c0ec842b12fa137427a897112e625fc4c189810aa6165413286210a3a16e43788716885714c46c7413b8902081409781f902fe14c409d843714be10ac2c6897a8857120429f8531040a07e418d858d08fa1efa09dc69114fa2884102812f03f205fc4cb84811432137c0ce813b0d1e30e40d986b109d612dc25f842b194e2a0c27c89948d63265c29881f90ba20a442c4800112ea18bc4cc4691825e137c26481b689bf04bc29f8531040a07e426f8a7703021a4453e845f086a28840d1896a8d2304bc5138e2d025207e410284df030229dc510869112de0814276896b097e10ac241896c89bf04bc26f8e2d144d137e513803d09be28643588a8319ae28ca358cd2f1836343c52f44df944e29f45da86b10862068c190824d14d612ec50c85bb0cea07041a484df0b5a108c0004bb594fa197452f4b998a7e14c40ee81d9029e0544023845c945706a4515448780761d2c33d867d01ee19a424382f68e471c8c2dd4959886208140fc8a77086a10cc5258a5f030a2562243c4871b0d2e56541846b14c92e46306861113592e3e5198a5f1b8a289a5b6c4311c6525660238c0492af0fd43a0493592b224d424a8956968b06a457a4189807e062417c4b238b52193a58ac30308c52c1e15e80f296072c0c2d68afe95e70cdc60b4ae5866a0cbc019409d813a1a5a560cab915fa05dc5744793881a101c58a47918f221e4c0194a8d89a210be217851a94bb12942ce4a03866a0f52500c12d0a8527fe05a80db01b22b7a3dcc7b91725065e0d281968f2b1e543d3431980ae0c623cac795071a1e724cfc7950f4e0e0c3cc499b95ca2c1c06c8b1092c70cbc1ea496181aa036c5b1493b868a24e625c8dc084f709ec5cb47cb92721f2c5cb49398b6216bc5f549379276258449b84891271258624a8960927724ec4b2848b12c51f861388322892310c42488493091e1fd2248c7f9121e124447d47bf9336267c50189ff1401093e15b824e8b8316b42e0471d8e3a35da2e0c58113d50f0620b8758816b17045c68ac115e600dc05a8b9116460f043f08b8f067e1efc5c98849168a1e241cd80d70cda19c433986cd0cd230bc46f89e719a231d23f0c045102a2e545608a5d14b60c6c6dc830519da0db41b28d3116da060c68581770fc231846d180d7075e2d123dfc3431582012c5798037016a2e444188e190d9e1b5c3ff8683182a01921e0cac116462bcc05a8b91172e1efc06b8b4510922e4c1a183c1151a2e3a1e0c0b517222bcc5cb87bf01ae2d144248b93080e0e642e08b8d008a2b0401b8db906b2291c5cd85ad07821bb430982bf00c9291e18d8e5a8f7f17045c6804515822bcc01b80b51722018c33686730d9a30bc3df8b93194220c41ac8db9171d1efe05a8b9115e62b0401b80630ce630bc33886690cda1b3459185c1171a212420c8b45073631d40248b8f067e237c66889e68ee30e6c3df8a468caf) (ReplayFast.packedGroup 6 0xfcc24e847f0aee317224ec2e90af2317223fcc15185a224a164c2c903950fce5da82e9093a08d219ecc0d05830cc425384ea846b2e9c0e18b2480ef00045da812900ee08d213fc23d0a0d08d617481b31296329c666880b104239bc30c882700da201c5b68b8c80ef2ed4198832f089e01dc275867718920b0464c4077976a08d4198844f09da2dac197801d005e01dc068827f0a16128c1a4811b0242023a13fc2e9171a05ee5928ba7168e070c122882880ef0cc422784ed033a05ec17782e900560bac078827f0a16297c5ce8a6115ea2c945618ba70fa22d740e18ccf00ed09fe17782eb08fe128c6a483f3069108d6227817f866213aa094cbb506620cbc1768bcd046a05fc09482e1041a080c15e82b70b522f1a094c17f199a0ba40d88b6f005e2ed45e6817f199a09fc197828f019e067417482eb173a2d1c0948cd1093a2e9c592833d097a014c0e18c09105202dc3c24cd18572058c0e3449d8662142c24e84ea999b0cc4277417f979a08d45da817f05c20a4c2ed82e9003a333471a898e999b0ba45304ca78662129c276417f846a08341018209131e05fc5b58c9b805e0074635c11f0232023a0bfc33109da113c0bf4bd3826e2dba5e6cbd30ffa2f3400087f50c2a19143fc4bd397a62f341748579057a0b8462eca5f131d2f4e5e6800103f608e43fc87f50c2a18b43fe87ed0832357a5e6c0010ff61fd431381250fd91bf6312862b11d5198621d86fd0cc2079a5dac1810e070ba45d1449187e20dda0c0c48106622df4174800118ba297c2408bb503020bbc1758703181a30544c78c6b17320d4c2488bd311192e66483848f11e51c0e24082e90002317428b8ba70e062ed40c082ef05d62f340fe823508fa2e64483470386620bbc1758702979b0ba452f8bcd000131760008481176a060417782eb120a0d4c23e820503fa082462e849117a6224c5e6c2e1131e122e0928622830333742458ccd000212045da8cdd09161234234833105d2326c2448a5f194e225c47d8c590a1608d41708163179a05140c04c9b800233742458581121d2ed61988d8b193512365da848d121d122e2408c5d19a208e4449848b0fbd3376240833116fa2f4c666c4850906243a5e9c2cb000233345e94cd1847a31725e9c48105d20bb44878c0d11f630542748a5f14c22f4a666c5810001330e2bc8a958b32193a4a5c94b15e911ae17482eb152a11ac5544839907220aa653c2e905d62e9c2358b9c993b15742314c9b85d60bbc23c82e9152a2a84554846b0a2e241264bc06b029d123624687f498bb0cc462e85890aba13aa635c33105de00ac3e8859918e531560008c67119630e62cc8c14984b067c61284a51019309619882ed09da30942cc8c80981b3034489890f0c4a224a311c62311d623bc31088e68c47188c489862d1231188e3138623121d229e45388b70c4e22ba61bc599185b305448a8619121d211e423861f10ad3096413881d0c2a208260acc150c3a18bc48e4c17894a22ba60ac89f0c2a225a606cc071136188444b4c078c5e18a448c4bd78c5e23aa5aec32f05d200bc0698b5d1a3a2f5c06b8b5696bb0cbc174802f01a6036c06a8d1d16b92f4e47e85991b8d2f36198898f09dd2f1e64084ea8187030c39c4679806e19e25dac48909161fe25ccc4950fe52e560b3847e971f2104132885a96db2db4405826110812db612d8259100509a65b6880310aa09a441f4b6d96da201c13c887a96db0984132882296c3226c42a825910f5232645f88c912ab0bb41758393070e1da46d088ba8d2b068c34a4149827e0524019494d92aa0964137894c96670f4c04683d695e7024c68d808e95c7113c57e4733808607bc0d880e90e652a0e1cd8db694fb05bc61d850893830ea46e34703841211f462c4525812a270446543d185360f42236c8311a461b5a0fac4250e06149c0fa846c892716642ad86370bbd0f461e88cb0850704cc26b854f092607dc39787290df61bc421e8525050517962cf85e4907320e431288368db736c436d4a77869e0dba538c6a703d129ae31482cc913313a444c4a65852e2daa52dc495043f04c410f42d3804e005c047421d843a0b4a525c55703d1290e116828b05c105be284816f0a1906ae22c84ec80cb00f40d58064946710b423e82ef0065289e25f85088f670d8c1b587b294432fac5998b86943310cc7174a1186ba1ba2279c1b109e5138621984e08e6b317c61f85350e6928061d1859b07b126762e285d7198a11641b28a01133928364fa89f70c4a270a4f9c4211bb927b616e8c7e93b715f42bd831282db06740b649d588ea313a1b0c86106c21cf467d49c19c1a02424adcd4112b526e667484ee933b06c404149998aca0dba4cbc5bd0b92193a4cac6891101263e2e285d70c9d10261cc85ad08110eee01f85db077613ac0ce8d0e87ef0fdc6dd416182c214042364681897e2df2282c39f1bd1136e1cc8dfe87570eac06544878972136a228c74b0d02114433e8037009612f40e18345090e326c282497f8bd214324bec3a706710106209804092eb00fc4ba4977881627ca02bc05708ee0c5a4bac7ab1b0125ce02288148d3f05dc34f415d9ab605724b8c03d19be1d22289c1ad0b75136e28984da92df36e400a83148d370b9434d496d86420c124b5c03f01ae0e6c6b949598b6a36da47cc6371abd))) (q (ReplayFast.packedGroup 6 0x18cc47b414f826600040a788ff0c5223da0a7c00105d201dc230817b02661e3c603849c826705ec03b800105de0ba40a7813308ca11842b1817e826705ec446814f00d60f640bd807700020ba444981e9113630342688b8b0eae1f7c09a8133108208fc405475782f626520f4c2ef05d20bb41e788890c3618b444f88970af2124c2e3829b154628ac405414f87b200c400e814f03d21d5c14c829b02ad07a60f4875782f6053c0008c0d0f3633c43ab479b8062007443c41e980d60f640bd807700020f3c44488930c3618b444f8493112d053e03583d902f601dc000814f03d20f3c2b185df111216643c3c89f0c36224a0f4c17b00ee00040bf889b05d22e942d782ef17b211742ae8581112d053e1ec814f053605ec03b800105d2224c0bf8e4c829f05ec03b86fd101501ae1ec817b00ee0004018801d03d21e6c44d85e305320a6c3c3814f02ae158c03585dd1872224a3c3c17b0f36226c03b85e30536202c14c884105d231a43c3888c8f3705ec03b800105d21ea43cd8461111a28842d68ba48f370ba400080770f521e6c3e5817b0f5a1e3c44688290fbe04d40998816905312ac440481790160a5442047a98f521eb600085ab0b1d1ea62d58cf102f6224c03b82e91c9a1d5e0008031003a05fc44084ab02a907a63ab81e88f3f1e143fa479b971616b45c347858d1222ba248c2ed05d612423abc00100ee0ba462841e987b205ec03b8001006200740f487570bc60a6414d878502ae158c61b85dc8f0b01dc2f1829b00020ba434787848f2f0ba45b74785904218bc40e475783d200042c7c17b181914962b58464836f01dc0db41e987b21d5c3c2866103d208fe14a88ca83d3198442a82190f2e215403b878f11fe155c00082e90ff604d45c58525047e163c45b81e9093e1a9448989090dfe14540f8452585d20bb4292855f8abe0dba292c01d005e14923c7c2ef05d21e3a330c07705de0ba43cd855d0cc211723cdc031003a33c40aa87978d1222da3c2c75700ee0ba441187850f2e23fc48984d317491e5e018801d00d633c40a747858eae208c03b87848f1f1574232478585d21a3a3abc3d900ee00041748031003a178c2ad829905361e140ab87570f1e1a3c40b478f8c3a0a64427861d05320a6c018801d0ab61e140ab881d0f0f0ba45e9475787b201dc2f18299053600c400e855b0f0a055c2ee859905d2209c42b87571206134c414478585de0ba422e8465094e283a3abc55b00ee17742cc891487b305ec03b80010f1e0f643ab87a90f0a18ac30f87ad0f62156c2cc85dc8f0b1d5c3d4878519e21e1a3c2c79f003a00bc0f0808f0eae1ea40bd878f000207543d686290f491d5e0bd878f0eae00021ecc17b0f1e00041ec87a90eaf18bc3d243d982f61e3c00083d90f3e18cc3d243d982f61e3c1ec81d50eae0f2c3cb832f05da0bac70081ff0c0a0e143cd43d980020cbc00e802f0f5a0f6431287a90f42392a306c90f122a1834489417b823205ea356c617121d05ee3c2832f021e326400e802f023e023c1168c630d5a08b40bd8785905604643c2801d005e078a3c2c07705d20a34094800119e21e12415c28b051e0a44311c001003a00bc047809702461e84311468f95da1a3a15cc2b91c0d20a609b8b8a8ff3134440b478590462084310881c8dfb0ba4094468f961206845c541cb95ea2e940d78b8c830323dc26b891282532d145d24117816e2d5a03bc331030213ac0c082e914c2297c094807702ea000419882ef0062007401587d1131e045c44688930d1e2dbc0aa8c670b3233c40e5468f825e04d462a8840894331f409881331095045e1748a5f14c2263c177833100561f44000811705c20af415b817a822f08e4116811682f70ba45c68331065e00bc1708cdb05761434068817a83030ba45308a5f03022e8c000844f16de12844c784e9184a2e32250c001025206041748ba302fe128409288a689430ba40c08ba300021294245417f9102129460641298302000417482cb02522e8c250817e8cc3129445b417f825205fa250cc0d094a22dc31488ae893b305c606447f8dfa246431888ee87e70074017809482530004174812907e607642b38a610c9e16641658c2c87e70ba452f812900020cc417782e9005629843e8811785d22e7c176840d13320074176802f05d6025404b8da1022e23ac46483f187062342160c849168d01de16080770253156c2bb833105de0ba400e82ed005600bc2838cf1055607e43e88c1e80ef0fcc1608077176a0604264800106620bbc17482ed05d611fc0948c03058e13b42578d5f0be2299424e86310c5e239c1f888d707060cf4462449d91f6241c43b8853084a086412c85570cc104a600083f3025230b223fc3f30252000461682c1176a0ba417685790b32297c64043f382521f7c160800111260fcc13f8c1487e704a416087df112601dc00082c71abe0fcc13f889687e70ba4176862d11120fc4442838311060cf62b2868e858304a45da8001067a04a400083f30fbd01de094800100ee1f7c16083f38ff618a43fa42c1800204a403b87df058215dc174855b0fea18743fe8a5f15290b063ef87f90c5e1fd20e5cc15112501de0948bb5000201dc1f9882b03960b0441c41cb800211fc41d85790662263c10181cb106a142c31784a1106d11fe30e883487e701dc094800105d2) (q (ReplayFast.packedGroup 6 0x185447545018d5a239a19ec2e905da0cf227dc84f0262207226bc6150c5a23c223cc2ef05d610f423c428589ae0a1448a44d789f6140448244a7842208144cb44a391c60e1c46a44a19baa0e1c0f288d3011604d442241f18dfe13dc0f8449d85d20bb42b6836e8923233426888c48917052c1fb4485866213ac69c84ee84fb09f45b0447f88c204d442784d110a911863fd84d10fe910f6198801d0056009401782eb02de28cc28443f785de0ba429243f385de0bb40ec8e2287b3202c137880284fb09f45c743cd8aee15e432643cb8796243c1e58905090a23da1e5cb990906122447d41e9894e07a21c2c2ef05d62e520b3c167094611f21bfc8c906fe0e441c788ea86ff1dbc0f2877a85770dfc3b582bb0ed10dfe1bf82bb071222fa1bfc8d1071e22ea16bc37f05ae23441c988d886ff1dbc3bd83870ed502a619782ed05d60ddc30280a908010b5e1c5838911d50aee1c283810edd0ade2b5846281df03bc08e889a83d30cc417782e903d215740a284ef08b90ad60c088230ff220720c0c18109aa134c47f429f8552322a14cc3e111b90a1627c890a84ff13dc419427d84de097c41f423f84420aa412f8a6a8437120408e860b05de0bac502849909ea22ac54685ee84330aa412f82cc83d30bbc1748c9c83cf0ad439b4077880a01da0f2c38d12a9074607689f2837b15640f341b785da25f2055c2bd0155066e209850482ff18744e8417b807e0bda0a7c35107ed04762d5811c813f00dc04f4137867e3992070c4130cfd01fe070807e82670bbc17589a0824712843f887db026e1f6208ec0ef023a000409188890c4e224a091c11d01de05fc05b8133113e1244442812111060e143b0411d82fe053c08e80b7005e00740918090829f05fc099832f05da0bac0a7820b04060af415d82b702f60b5c478887d0faa10042b0837f10ae23741328e66829f05fc0cd8001036e0cc4277814f123506de40986271039066e0bf823905c20a3c5218622829f33c40a7417f836e122c000417b86620cbc10682b7164504ce09980010bd2183430a860f123104ce000813302f602dc0cd8cf1037a21542ac8993181e12040bf88b6837b00040bd80b70336154430781331326303c24088af02ff1a2424f817e8337233430788c482ff00040bf88ff122621543fd8909043604d427b81f114e21c020bfc5730c1e164c42788f70fea24140e8821b026a10940bf8dd511ae0d2c33186a50dee07942d7843c82ff0d641f9417b82f6183c30888e682f7244c30d88ee826703bc000889b0c1e224a086cc5310f503be086800101de0d1c45b40b7803a00bc3d0868d016e09f2086c10d000218a41a388ae821b03bc00040b785d20bb41e6855e80ef055c3c3406b816e01dc03580d3003a00bc04b87a1011d03be07789130c6623ba077c6290c56239a05bccf100ef00042c780b702fe01dc099806b02f6000417480ef0bc60a5c0f7819b0d1e186440540ef83b2159c6618c15112607642b38cc3005e034c19780cf05d2007430c81e910fa0f2c048819b01de04343ea419b83b2159c66182e9052e07bc347882682ff01ac069817b0002007401782eb012e023c0cd817f079606f44428387111105fe03580d3003a00bc04b81178aca0ba4176836e81df097408b40b780d6034c0bd8001003a00bc44b823f01de0f2c04b800100d605ec44b823f079601dc09980d3003a00bc05b80908267159c2cf82850bbd02de11f80d3065e0ba401780cf10ee09740998b57016e04343e7413385d204ca077c2e905da26640774133852e07bc0bf40ef80ee178c03582e9174a03bc14b8b45104103be069801d005e025a035c17b00020f64035813301de30341e78219047f09fc4754219800205ec1ec806b026603bc60683cf037b18c431788e6836f303400040ef836e04cc03583d900ee000407783cf0926055e23086330c3a23c2077c15701de04cc0bd807700020bbc1748031003a33c40aa86610aba18a40de4157800204cc0ba823f02ad06de0db813300020f6410c80ef0cc218a40bd807705de0ba4018801d189a15740dec49d08b906de09980010432055e07786610c521e120a7c031003a325c0ab40ef80d60f640a781b701de232a0dbc14f026601ac1ec817b00ee00046068001079e0a642b38c6f03d105fe3478820829f01ac1ec807705d2053c0bf85c7174a06dc48c84d7104203bc0de41b782fe053c21885c707b201ac000813308fe0f342b7817b00ee0bbc17686250c3221544908c5310f609643ab81b7053d1d5e1748b7f026e06f441145c782fe04cc03583d900020f3c29dc27f17ae239a13fc6330c62243a0f4c1e911e2186447541e98c62187c48e417f82fe07a411fc3d900d60f3c099800104fe08fa230c9150c3e239a11fc7f50c661fb210cc57700d60bbc17685c703f2141a0f4c17f0ab60f6403583cf029e10c4099807700020ba40f4853b14a6177c14d84a083d3156c2bb82ef05d20bb42e3864f0926167c423813516fe0964434861f10f905fe0a7817f10aa22dc0f486890ff507a6099821900ee00041748135171607a45bb849f1226242428a8a4483d3000428c891282ff053c099806b07b200040bf862905d2213c137813501de2dfa0bfc133000218a43cf414f826601ac1ec80770002053c17782e9079e05fc69a88e10c6223ea0bfc78f11c2) (ReplayFast.packedGroup 6 0x9b614781b884d70bb417583fb06ed08f6197823b811a0f5c24e40b7803a00bc05b42258eee13443b94213868e04720f0c4a509d5055e00e802f023e02de08c809080ef01dc0088347016e159408ec2ed05d60fc4464837f11d60e046d088d8816f01dc0088347016e152c0ea40b780ee00441a380b70c76045e054811f05ad02de03b8011068e00040f0854b016e01dc00883470002055c2b2811912c502de03b8011068e00040f085790b3204740ab8213003a00bc2f181170526025a03bc6450ab615bc05b8001046e01da05bc0b70aee0bbc17680cf82760b4205bc2250c86182c1098493047a1ae42c880b7016a0cbc017822b019e156c1a483310a4a261c240849f0a1207c4135826d04e613dc11d42798a0a2222139c89f04ba21f2136c89304ba21ca135c88f04ba21ba11dcbbd01b22d4a0f8c7b10f161e9411d87a2816f156c112864306921a6411e832f0426124c05483fd045e08ac01881f1016e1fda0f8c2130b560b8c018801d05d605540f8812304362e5c5c08b93170612ec19d835d0732101c196423d8ab6084c1128643069208bc1158577003a16fc10e811d03f216342558c05047a07c4091821b14a108f62ad8213044a190c1a4822f0b7e087400e81f90b1a12ac6028577023a08ac19783d506b206e411e821b162e0b1212dc4a5002108f6018801d02aa06e4091821b15d508ee158851e844b084c2498001046e0892109c213046f0d1c00842138426166411b8561043908de11d8001042615e40ab82bd0276263c08c823705c108ee10985790479084e11d85bd042604ec10e42138476173c19782ed03aa02a408b83fd0276265c109811f128108f609d8996847700040f08225000108be17782e9094a1172115c1db0b3e0872112c64500ed08762bb855b0c9d086e5b6885b0ab220fa0fbc2ef05d234d20f8c29b037107a619785f507f9079e3f687e907c21ed205ec1e7113602f442041e783ce2154135882283cf09cc1ec40c1818224620f0c501123a135c48a41d582ae194c00041bd82c223c414c87d482c305843e383df0f8505861f283e711a1051619780a907f904ce23087f0823b0bbc176855e8183243c26a8820817b078413c83d8816f0a540dc40258ac6330a008c349002202dc45980bd004a08941158881023e1d92012c4b3116622bc45c86150002030417782ed059619341f987270e621bfc632811d04ae04cc42f81db0b3e009442185670a86083433b40258266217c2cf825711720cc4018801d004a00bc136826b0f2220341e785f11132143441788ab070a0584456413384b2096c4218a65101904761578615059902f64578011016e22cc06081f70c1618e432088b71102151c11285710e521a9c05e822f0476210c3b2826f0439030617782eb090212241a988ac817b22bc00880b711660cc417782eb018202f41a98705115a058c244850b105e13e45e540bd915e004405b88b303ee18e445b86411102151c112860b090215c439486a7017a0474397871b0a41047626484d5101a122c6b18842817b22cc2a38225090215c4397871b017a22ba060c0b7116622bc00881f70c8222041128639116e151c30580c11142047424085710e5e1c6c09980bd9156134405e4133816e22cc45781f70c7222dc2a386411102089430584810ae21cc463282ef05da15a4629821910bd047645b8547115e0cc417782e905d60d4c45684890ae21c9c39786ff0df604744558569187a118c0a284ee823b0bac1778353115a13441438c01105e04bc67040c18eca0e4445940bd915e1204256838509ea146a05bc0b7117218f408e858f116d02de008823d016e22dc3218506816f004409988af115a13dc2d5811d0c1e07a432488ab1102134424182af085e3592008c8af0fc6004445980b7116e047430586490c7a220445c8593055e02f423c8745115902f600888b3016e22dc08e8649110218f445c82af0b261f8c45782210c1606f453586b7017a03042f7882f09ee086c45641bd915e1f8c05b88b7002222cc08e8649110218f445c8593055e06f442184810c16095c13988cb101a052c258821b03ce20ba0dec2210aa609bc1f18a6a816f0044459801d005e075432180b7144a0252008c7e3115e15fc0de84b51156004445b81f103ef000431784b283e322bc305863903ee22e423c872703e222b2008c8ab115e125419885ab023a188400884d109d61cc463285c70c8222044fe8283047e210c406885f050201b22e3c8af117211e421e88ad09ee2fea0dec1bd115e000408e8615116e22e42d2c5630a9704ec66141bd837a12ce09288808453135429041bd8c161f8c11488af092a0bbc176813b037a22dc2b1863911720abc1f9873118ca0b3425989970a8616fc12b85630a96210c24585e5101a096c42f44b3915e0cc42bd8d8b09662adc27b88ac8a97095c2b1825904d6217c40684e90bc90fce2b8854b067a22820dec2cb045215fc45782ef05da16ac00883cd0c9a1ca439886a718ca08fc42f85a518a60fcc2b48843114209bc0de45af85d20bb42b486908b1f156c2b7ccc30ac307e46e9416785de0bac0b3455f83b2159c2a1455984d6201a29dc5990ab63302292c0a9022e0aea282c8850702220a0abc53b1112225c316889280ef01dc0ab888887e30dfc4648dd5071a0fc211bc01d005e08da280c5010c36))))) (q (q (q (ReplayFast.packedGroup 6 0x30400882e905d602142548322810b030404285a500220d1c08b81d4804b079c012834703a9021606084c900220bbc174808508ca15a410940858182021400880cf1042283c1a38813047a0792067c07700d600441a386550992122c64d40c188d204c4067815b028612bc0604143856a13240da82b502860ad4264801100ee01ac00e802f068e195413681e2834f159c66181d482b7004403b82e914c204ec1a3811d021b01dc03582e905da1594086836e819f033c0ad41a3927a0472067c07700d60bbc17482ed14c2033a0c0c2dd0ca9056e03b806b05ba0a1a042c19d010a02f40ad818102f1067e03b81a30f2d05e617480771749056e042819d017a01dc1748ba502b6069c0d1817882b7067400e8a5702b6367a0bcc07700d60bbc17482ed14a62dfc52a82d0826311a41e540c180ee1c0a05ec33109d902160ce8331017a13bc05e808502ea067403b806b05d2007417685bd01821234702844f1542371a060c1d300ee01ac2e885bd033a0cc417482ed11fa067c64080250402362c5548a551bd604c427d84f710ad02f60428175033a00c405e89010181056e03b806b05de0ba417682d1154a06a451640c180ee0ba40e540bd833a05e404282ef05d207dc534846507ee15140608257017a093c13440c18182056c0fa40c1833a01dc17480c11b4a214a0adc07700d6182c52d815b10aa1cbc38d822883eb01dc035860b121e087c42741e785de0ba400e85311c0a1192042c08500ee1bf2042c179033a004403b806b06620ba4277808509522a7c5508996810b0cc40ce84ef03a600740428e05033d02163fa846900ee01ac19882e9004a265c28480850ff9067e03b82e9033e294a0e9c07700d617441748a8f1522265a0a3c48100ee01ac19882ef05d20bb424684ef11fa158c2e8814703a6362c21e89970c76314c10d8a8e83a701dc03584a7090211ac4cb81f9030905e6240828282bf36846d5415782260f5a099c285106a0a1413f883a821b16fc32740f5844a1dfa077cbe306e62fc2042c4f7155101de11b808500ee055c07780110caa02862558282810b096c03b815701de0bbc17682eb05060a4c2c280a1046e194462980f51b42021413c8221021a235c46d88d3053e2192086c07702ae03bc14182930b0a0f3408680a1046e03d409d864f0b220bac1768da1010a09e4177865118a6120430581330a421c5c38f86f118ca057c1c0835d06be16dc477415f919a08fc431413382f2231207ac15700ee03bc11b865105060a4c2c283cd05da0bac09d864f0bea0ddc15d82ef00ee055c07782830526161417682370ca2314c086833104b613ac1e6832f05d200ac1b78b331b9e09f45cb40a1846e01dc3fd825b0fe2153c05087b502ae1f7c3fa810d050603bc1498585066213ac305832f05de0ba417680110ca2127c629826b0fe61f743f48575084a074c2ca825f172e0b3c39d852706961f9c71e836e81430434141807702ae03bc14985850662096c27583cd065e0bbc17482ed00560bac07880f5046e1944629813306ee057c05087fb0fba079c3f3825f156a0dbc6e78b9682bf057c11b80f502ae220c444808507121d82050c22102be028409982ef00ee055c07782830526161417682370ca2314c008849f021a0f34305813b0c9e16440fa81d3052a097c14c82190a9e37c214cc2ad04b601dc0ab80ef0c1631144794295855a01dc0ab80ef0c16311448441f5855a0284198825b00ee13ac0ab80ef0c1621a443783e1156631120afc28300ee055c077829305da0bac099837705de161411b865118a6096c46b888511b61fa44698865055a0884645413382ae01dc07782370ca203c414182930b0a0f3419782ed05d60ffc07dc5f50c0a081c32740f5826603d403b815701de0a4c31e82ed05d603ec20b837681f70d7c1ad835d021a0a4c141848104b601dc0ab80ef0c16235c46d88d311ba15cc2c980110b6e127c39d88d509ee07d207ac13306b203c4086828300ee055c07782930b0a0cc412d84eb079a182c19782ef05da00bc17580110ca20f4c24f8c5301a20d745588aaf16ca193c2fa837717f222143f488d501ea03ec622413386ba0d64078823706e2043403b833104b613ac19782eb07a60ffc5f9837317f1043603b82ed05d604cc6d0808502be12440088347021a134446b81798702239a0afc133010a0bac1768da1046e096c46188d307022382042c28300ee055c07782930b0a0cbc17482ed06de021411b83d6826701dc141815701de0a4c2c283cd05da0bac09983770c0a081c32785f5082e1942099c13305260a0c12d810d052a05e40af82a909a20a6447942a985260a0c14c8904852b096c0ab889309a222320bcc10d026601dc0ab80ef05060a4c2c2825b05de0bb40bc82af05520a54268890318a621b2099c25b00ee04ca0bcc25b021a089412d817911a60e24008834711c105e6141848100ee055c077860b02f1043612d807702ae03bc14182930b0a1204305889b0ff623fc158810d02f310e40bc410d85de0bb415782a9021a2482158c0770ff60a4c141815f12120a6624f8010852b0bbc17682af05522454629887284b70a0c12d829380ee055c143c28701dd09f60ab807704f90a1e00883470ca90a0e0088331065e0ba40158da684e70074017823d011d055e03b823702ae0074017823d18d5) (q (ReplayFast.packedGroup 6 0x17c03d8032845717a404c42299cbe142a077c0ef0bc1089602f8d33024507e6035850a830b07e410281851c0908861048c3b18b106ae25f81b10355087e6478cee843b06c460d40038d0e1ffc06b80028437035c55e4219806e19ba109c19d035e080663c80b483ef07bc0748d4283eb036c05a41f381c6323c50b411d998a0db41b28d0b08b204720ccc199016907c652c80b483db03c454041e98bb613ca0f3c36b1a5507961cd8ade83c70e6c1e241a38986068a0f0c4c1189d075e1a8837683ab10c40bd41d381d634420e6c8491685072e06d863e837b0b740d940e1882603820ddc03b0d3d064e0c98b50836b07b44f041a790922af20d1c3a9024506660d88198833f0ea42638122832701ec1d58bc282f30d94071844082d70e5c69b41699b1a162a0b3c46f1c7505866c58c1d024505260458154802300440a4415b802233920abc0111401054e0088168814f004405341478022347a0a2c0111c61022600880888287004415341358022166a099c0111ab904c60088c188247004419c4033802200ca08ec1b1133a13c2070c0e107a9031e1ce83ea801b09141ce80f900ea19ec343869d018e00340c941178af637da08ac2bd0c76357a086c5f714f903ee1cf8ca881eb036c48840ef8a5e0ec2068c15302a204b42b68542819f03742a440c180da194a05ec25704a6098a05bc2971bd502a607c834301ae3482050c05f075e1cfa042c5690f5d01de00882c31c62041a035c01102d605c4019406180220b1c0b4403180221d0473580f2805f0b9c1cc87148057195c00040258cda356a00ec31b062a1a841894011805e00742a28011004a00ac264822f065e0ba4176806106de01ac0188347166501ae00e85450022009401584c9045e018415a806b0aee01dc198832f05d2153c2a985b311ee240c42581d90466193c32d85a90a1223cc14084f717b501ae00e85450022009401584c9045e01dc035832f05d20bb431e863700c20dbc59980310a9e154c4254061803a018447f85551199018600e855100c100c600e88ff0aae2152015c07700d60094018863d00560ba45d0801d0a8a02da018c011068e00c2030c54f118500c6015802f003a1514012801100ee01ac19882e90ca2051411c8bf103c21632015c02f00560cc427582e905d601dc5f183dd003a0bb41bb83730062236a015c011004a0cc419782e9005612946d340318a9e234a00ec011068e02840178025002201dc035833105d20a0c252858509d602a405b801d006202f45f880c1005e01841c4838101ea022c2488084817b0cc40128011050600bc25284eb00ee0cbc17482eb017a0dcc5f180610712101c07a815717c102f603b806b004a0a0c2c285770022129405480b7003a193c2c8849f090200bc30588d711b6234446988d5080e134421285b708761ad439d401d814201dc174801d05d607645498c051536294c1b980bc816f02a4012857700ee01ac0f4813b0c9d02a6012857700ee01ac17682eb06ee03ec05440a1804a02840084031805e00942bb801100ee01ac19882e90062007417584a50b0a13ac0aa864f03d202dc5c58b8517120dcc060c8d711b6134446940b780ee01ac01285770b0a193c0f48031003a00442528155066200bc275832f05d20bb40158123017a02dc1b78dcf037502f642288d3026a1fa205bc331005e13ac03b82e905d6021423f80ee810b23841c088c2805f0094008807700d60cc417486370506127c284802f0406081455381cd026500be01280110506127c240807700d6190c31b80a9028a08ac2bb860b065e0bbc17482ed005e0874168810d0b2216fc15d810b037a03445f38b5f1726036408981f080c3239c47784d111c100960ad8287004a01dc03580610c8e173c042857b0179021603b806b00c218ec042890b004a173c32380b7017b045c4cb40b780ee0cbc174857d0b162a74087816080c3009405b84c90232018205bc22d066213bc1458484804b021400880bd050600942548167120a206447984d302f1009614180bd010a004403b82e90182126c0f38905103205e426a8909004a047c05b8a610219009605e80c1010a0a0c008849b103224140bc84d5004a2422060c0bd01820ad40bc40c180ee0ba45d280bd050624cc00e803102a601dc03582ef05da033c0ec856703ae0b440f980c104620cf40cf875b101e0e4441040cf817a00740188153024601dc3cb40bd85d602f41748130817b004406781670af60d1c03b806b05d200c400e849b174a04ec05e811d02aa04345b7865508fe09b447d87f111c2128413940cf80220d1c042890711c60bb417584a3072636843ba40c183b201dc03581a70ca902f60ec832f023a043411d4085810a033c0088347047a0472042c0cf03b211a403b806b05d2021406085d1132e08045508deb089e02f453284ae819f021408a8237019e01dc03585cf022e265c08c8dda822f0ba40d14115819e045c04280c100ee0ba408a8ba282630c8c0084115802201dc035801d005e04c404a8347022a1952098c33109d616bc19884eb089e01dc0358655051e06ca08bcccd010b01dc17480851749033e0428060818304c424081470fa61232030c01100ee01ac174801d005e025c047834700c22a8c552810d023e1952030c07700d60cbc17482ed018201841b740c1866215942b484ea810b) (ReplayFast.packedGroup 6 0x61c55c8321068a2bfc25c8a8915ee10ec0008b030a2a17ac18b84690a061c3c38886090dde1b7c16884088877108c3ac418795d20b0c0c18ab909ea2b0457d8399080e10ec21180010d6217ac57b831b003a061c4c2443b95fa25e418d8e1b15ed1086217842084eb00f45668275000110be20c8758884310842178391157e00dc4248b43087333543c44193807a0d140bb8487196602ec06980d701e2064a217c18308322ba455c8ac115fa386c57b831b1b6a10964bc840d0001108600982c308272dcc1feccd7158d0fde22a836d0e9d0fce21b84bd0db50fc61a28caf06e6387a1f3c2e7068a0e6c06b8789192a19b4605865909fa1ce21dec34505ce34ec65741e7806e24ea0cac5b5013f08dc02d4013832a1d1c24083b303ce107c1de83e7048e335c20f8b6f002629345b8809f177e36741d283e487cf0ecc0f383bd0e8e335c1f34339913a2efc4948bc301e208cc19c43e796de38e45bc43bd957e1d1c2dc8ac2832b0ecc0f383bd032a335c1f343ed97822ebc1f583e30e590f9e5bb845116dd0f8e1d28d9d0d9d06561de8abf1596065456143bd883e03ac0228369049a317c72a8e690d5230fc1de86e107c60f941f58e1b07ce299c67343eb97822ebc1198b4e87cf386c2438bb087cb2dc45a1823316e90f8e72a86a91cd206ba1f0c0370d250f7e390886b012506be5628ac904662af2034c1af00d1029e053837886532b1436a8acc862f0c5c72880151b710bd618d87cd008e00746dc8449069a0de4170c20f08f63612167c46715f90b0e57c81e795ba079c55c82c3083e2bec27a80b915ee0c7c6bc82cf000102e641882330dae2a0434180b885930b241ff42c3923e0d643548ab900960d1457a803b05860bd2167c5eb0816229416789de83cf079c57c42c386521b020f3cafd07be3954075813b15ba28a455c8af5068a0b0c57f83e100fe2b7c19e80010a2e1604170891f10d6079c486813287c32ae401d804b15822ba405d805d086e03c43338a8101ee03e417c8e0f15f50b8657d840b05c10f7e56e846715ed0b0e21982c280eb102c03a42c385ca12e41618c3487b31f0412183590b5636f417942c38d921b040e086591bf20e5c6fd4251858609446e642c985920ff21ebc5cb0f660f4a1e7c0d7034d0f3618783fc879717dc35e850f06660c3c655414f829e049a1e2c471194636141bc435386a631fa030c57900c10ede66b8b6e85c7035405a40cd8202033213bc277191a0db41718c8e8757335c5ba400f84921e0a003c0d7073612f40d28245001e001a153c4bd09c9092e022874f04960a9c04b43a999320e5c6c88e6d1a4d03d60d780f4874f05d463c4391807a340c6754385897a00ba1c0c5cf08420dfe1b48d4686df1a0c701435f835a1c4a16bc319017e148a03ac2d700e90d6e71480b486af178c07185dc86a70b7405a41d3873e074a1a5c30f0a110cf62e7822d1a210ce60728b5086632ff436042eb81e23542127c1a905d5030612780c0865f0cec70b42ef840e081402c814285db0d7465b872c83a30c4c6c281d085d71f242dd412d9b2a0b742108ddb02590ba605f8c85012d03d606d8dc901e9060621085d303010b8e39e89d483a302fc67c412d8ba614d402382dd03a2110c21083a30742218432a8c8d025a16743f5815483f717ac20581fa854f11644f841fb8c1627e46388c7b03f60a9a167c5a10c02168c09142a5854a16ea0e5c5b1059d01960328c3103950b864d282d78de60fb2168c63507060fa2142c9c9050a0b44318861f14110b4614289c9139e185c4e5428f815e020a116c33307460e846e384ea83f7181c30081fb0a561622036c5a700d905465ff8150843b15e41474211889e087208ece27023902162be808482cf10fc0b340778d5601da055c22d0155078622381e0831b017c0c6420d960e0a520e3c211041a071c08b42cf81b636da166c52d0a6e1782165cae506ad0b1e05a81a515ed0af61aa854285772c141628bd4856b046409283d6856307f4114429585720a52157c35112550ab61d389c082a31c844c68150847b0ab411e89650c62254211ec63304790ab64af895d0c5e253a154cde10a11006600c8a6280db01b46f18c42854f283415389fb0c5e271a153c6290c4e18844e2425f929a25144a4825f128d0a7e45e88e907221db2095c9af172226c2027c03f009d00b6016812a8533010c02f807b0a4637b212cc89104b22132137c871091e21d2132c265137626fa132c29904de09944de4299936a097c4db429582de071c2864293933625845ac80d717bd096e5dc8afd1746096c596428397360a4c1418b128527036c06a8b66851f159462d40cb942a032a145c5f70836194a143c565147d0a164e48c4113ea18644e1428381b22b9a0c8c7a70f320e2c3aa417f939a0644503817f0c42274a13fc1fd08ea08a2082c1050bfe100a13ec20f06f20c620b6c16d0b7509e644585ba84e718b41db426d820e1522135c04b184d09a62ae858c84b72d3c5e080d71b5a35ba0d0c1a1163d01e602181ef01d202c403c425793de08840798a7c84a717444f6423f8736035c6be423d8c5a254a119c053046508ee2cb88b0846f035c3b841f7889e020e0d881f7005a020a0cfc1050d7d05860cf81608467331c66c422782ee089a118c9ef15a20ec4297846280fb01f403d83b0845f))) (q (ReplayFast.packedGroup 6 0x4c20fbcb7b06be2f2a0e1cd171595065e262873d06e2087a050c0c50636394c05089db06ca09da098c0450636394c4ed830506da0d940988c9f04e1008e18f89db004504ae0b7821480eb144c404826a804b0b94563835d15921c345634013875a0ebc6e38d58800f065c03a812b0026070c01f835d000e012c6a5878d0d96036c33580b5081e016c0ba80af0e65001e03a81c306ba04ac01f8013000e0ecc021802505da05b406980db043638d40f4c07b00be2b1450d8a31016900960128ac8838704ac009800700ea0ecc012834509ea08d410080370e7219ec33e87ff0da2018c3c480d301b6010c71a8ba110622e740d3c04314c22d1c05a805f00f601e41248a1282db32ec650412b80ea2ae4003812b0d362bd2095c02515f501d60cb83450586004c03a812b02da070c2288e290cf22ee405a80af03ed05b6563812b832e0b0c03a812b0e9638a433d80b50bb605b2095c0750586004c0cb812b089e07a41ad412b804a0b0c03a84f5032e004c20f80eb1592072409d8a1b067a070c7148dc5000209d405a819d0816176c151812a80eb001c0d38b9f09ea001c11a820119ea19f4368883101d613d40cb8007002608d409d8a61173a0cf403f800100ea2d1a100c0071585069e00380251741065e1008025032e069c5e1869b159908060cb8013034e0b0c1a28025178602ee5dd8a7f159a107c07580bb16a20e9403f8d9d1b962ec205dc04b007e03e41528d2107c202ec0ce80d5015e05d463c8b96834f065c71c81a683f701e403d82490531069e0cb81a709720b940128afb0d761b046a58ab883cf0b9439686cf01ee1b646238c56834f065c71c82c2832f001c5d2800715ea079c561409d89ea07ea01cc435007205dc34a4025813a065c1ae8025007e004c62b86cb0cd6080404e8197004a36cc0d34197861a027409d8419002600940038345032e113c1238317038638a433c828f01690c5e5638bbf15890c36012809d061a0d7462b86c118161d2c1728345159a12e432c839b034d08060258753058a016c20780d301b60674057817504010c36012809d00260c3402582bf1c722eea15fc03f08320e7c075891f1b3a0d6433382c500b6103c0ce82bf015e0e9a186c025013a38e4566409d8026001c012813b01390b46173832e859f01e46b540a18a72028213ac98b07bd09c618d8316844f0ccc72e40c58a6203120c6c9db031905b63ff816c83770d9c1b0402f867600ba068cc0501a1028629980a0832f027409783450832065c5658bb914f229d41cf8e42832f114401f8ac710922af40e18197016a24b456681a90619027604e8ac3006e212421c8b46813b0d1427a8ac314c22e7c1cf884901d62d1c35781c9046a1ce433d8005174a0cf449685c3016a094412280d51285009600382c3068a2bd455c82e51a961b0425e8659073633da003c01309ea0094229800705ea027466981bb044e2ee45d787ef1781089e01b834508ce299c08e81c3097a0b1c00541bb9b120d145628ac9070a2b1a04ec4f508a60bd409781bb006e089c5e48a7914ea0272113c03708ce089a0f2c41f0e6a15f420f83690e6a15dc50d8a7314ce160c01b846c800f09d4676831b10921aa422981e5006e001c5dc8271175d001e1a282cf08ce299c5a4811d000e02d2167c467175509d620c804904e90a9e5a88789177509d642486a908a606ec01b822708ce2ee4138c3e7169d089e1a28939176107965658467158906ee1948aca832704d42ee40c58a5214bc29580c4830f21ac5ff8270804b004c0128ced06362bdc22982ce804b114c16184f5004a061c17a8af6830f1064161802500922bda012caff08a600944248aff15fa07943a140258972014c1a2802f15f5008e022896d02f236e2009c013004600940c38481068a064c20981bb0b72335c56141bb96de2afc5268a491182352a0c9c2c315f62bd434d8ab8830f061c0c981bb044e09d41cc83ab06ba0b941a283f284eb2f046df8ac8844f2ddc2288abe837706ec5b9418783060b0c57d8ac115fa2ba457a8ab906ba101c21b8d4b0d92197c0c38423092e00020c3c9911c262622039cc8109d90096012802300260d14039819308260a9c0c34193876e2b0a039c419068a0b0c57a8ab905ca012c6a586c118161b344248adf073619641238af70d0a13f403940258046004c0128193037621240e68db3157a36fc5a741cd95862e8c1138b4683772e7c5dc8dbf158d064e5b98b6f030f1d4c06b81cc804b2bf45748af503762ae2011c023002610840c3813b0186064c1fe802508760c7466b8274804b25cc1cc8cd7158a2b3463b80248327335c56440c386422dcc5ba8abf149e0e64203804b006e02a45a1804512da0c0c40a817916f203d405a4023802610840c384f50826030c18d8023003a064c1c882d08757335c56542d1957e012c01b80a9008a2d0c181805f069a029a0c9c3ab1591030e0c982d10732101c06183bd19ae2b121dec407068a0dcc1de8caf10622b2a1dec3990d9e1b4c3ff86ef13460fa405a85e90bd6000421185d11acd030e1a28b77157e2dc41de83f1195e13fc06142d195922eb45ba8e1b1781064e6c4819307320b4421e8bb1090e2eba21ec3450e5a00bc36b84b90cd62f241358acc85a32ddc5bc874316e1064e5648b7503262f020c3c18712e60b0c57d84070732) (q (ReplayFast.packedGroup 6 0x12ec0d48697001619b40df87ab022e131c0cb40538ffe144c5bb402f808a379200cc05f1aae0e0c26281ba802b006400a8ba4804b014c03340158032009400a8055005e02e40728ac2817310641da82471586012c01b80e10ce219cc3348c2f18ea04dc5ad8237032a16ac4f68bd4805f01540128019002a106405c802f01cb03843398c2f0002195c16040e1968a16ea05cc0550032009400a8ac3168a0ed405c8673185e04f45a38331046d02e601b8789168d015600c8055173e009400c80150832091c0948ac30b7619b407f8b9c80cf173408480e080ab00645cf8019004a005450583230252014c72680550cea070407581e680ab282c191839f083205a42dd806715aa287c56c80d30b021f0413a836b06c6243439f4053941610640b485cd01f617dc1e5837506ce321c1028298805f2b5456c840d00a900560128019002a02e45d0834301ca00bc5f18beb15ae0dcc1cc8407151200ec418402f89022e741b98053068600bc39640ed896e25fa072cb9d0e5a08cc36b86831a7a03c40728b46805f1b3c36986d70ffe1bbc3358683005e2b4c54b8a9902b900be1cc8407005e0fa425b822a817300645d28015004a00645d08ba301722b0c025803700ea2dbc5cf8b9d0732101c054846d01ea2d1c05781f081732e845d183231af2107c0f480010816245a01dc6d3096e1bbc11583e8802b009400c803b0172091c476801508e20c7c0e840b997462e94561804b006e01d409d8ba1173e02a45b78399080e2d1c07a80dd034d01562d68581043d00ee00c8ba5083e091c01280190252071c5618ba11746012c2dd80750cda2dbc605807f19b22d1a012caf50033015420c8025003202e401d8bb1177e04dc1d3403b8172197405d8dd9083200ec36586d71a96315c5d5833f1cee199446f40bb80962efc15f8b70817302e44248b51017636cc5dd40bb8832012c15f824716f236fc5e440b9817210646ec86cb186a352c1238bb88173106412380b900960afa02ac0250032015401d80ed17620e445e1833f07660ce405d8b7881db19740768b7116ea0f94656883116e61b3c20f8e4081db03b46ec86cb0dae352c5d58831176d03b609d841f1bb21b2c61a8c5707da0d6409c804301d6351c16183d51b1a21842ad81a90b0604f202ac025003201540768b791b7e07b45e440ed80aa00ec172865d16ea03b45b9835d1a96287420383990d821ba42678dfe81db107c12380b99432246c5d440558276015453f8bc3068602ec3a980d701b62d440fd8b9680ab04ec05c8dd90d9630d46a5817b17722edc5378431063e23b423883431a2a06a41e28055095a1c8c0be852f02b206fc0e2874c8173107c12380b9043219ea05ccdd90d9630d45e08a7b134a01fc5a7401995fe02e420c8019004a2bdc0768af906ba352c36086c70d9a30bc4f383711aee2b7c1cd81c317a20002076caf7083200ec1cf87250d82384205cc019004a2bdc57d8cad01722be200cc019004a012c0a88419048e00ec57782f70d9619ac0764151803205440f6c31f05da0eac1e241518032009401d8aef05ee1b2c335804b01db2ba46138afc80332bfc0128019063e282c57c8d4b0d821b1c617845f06ba328c1728afb078a136c195834d0996275a00cc02501da07b420c8afd15f230d41ae86c7185e09dc0ce80190002054420685190b0227d200cc419076a17dc1988adf07360f1c02180d313fe0b740f7828b1ad2006404b8dd118f109de57e803b05660004581827685672bf4219803b05660cc62d585b506a507b607682e515fa2be457d8c3507320d0c19840ed80762bf461a84330d9207040f68afb09760eb46cf80ed0336137c1ec43ad873e10cc6198cb50a3216ac00082b518fd07b661a86c118161a8c4d281ec804b009456643ab8a5e3292176c31f00ae11c468a8c13095900960128d75157107a60758274838716b437a4025959a2ae40e1802483cf312c12141c38352070c5628bbf03cd070e0d481c303cf2b1c1ae83cf009d0746090811b03a1009601f8ac909760d0c0128ac505da2b1c20f80eb03cd009625d813b0612070c56380250436036c0f441c3883e091c0e143a7807e2ec45dd8001067e014c1ae8c93081a1b044b586cd0e3a2d421c8cbb117760bb45e141eb81d207aa1c7cc8f1ca50e2e263818e832f1b343d589e70666065a189c4dd1ab5056e238831f062614246c28cca8027017c009815a814f10a40534385815e0d641c7829e8707017c1d2812286f7001c5674377800e2e9a1a5c3f506950dbe1e6850884c31eec3de82610f6d0d9e284830f1b51058609d816086c305fc000423592d208d41c5896686bf0d2418d897307ee12fc6c58c5f06d2111443083d30b9e0ca214dc4bf18360a6c275435b897e0ca412b81b11ac107f60fe89e304510d162b18337884e118a197c3ef07ea24aa158c2b10e9909a625f850909d61944325849b047209a2194ca7d0442357a18bc31714f90c760ec81db024a0a8218bc0f3044e082461d430d800e2ef2164c00716010a3e1cf841105920a3c67e85ec85870ddc05289e4854705bc64340e1873e038214cc39f066e131c1eb428f88220e7c1bd8dcc84ef14642704235924e248c1c18924826f17dc20b8136843f1464100c9f51bce27da09bc13717a20ccc36b836f0801063e022832112da063c18141318276) (ReplayFast.packedGroup 6 0x35842758019026e003c02f88e501da24c47098079036203ea076c017004e1f4c3f2809702962d54061c3b90185003e00c84bf09d6048c07684bf1b163584275801902460d241918137044e11dc213830f001e24ac05880b3021634e46fa80ff046209b408b40ff897e048c113831109d6109c23b8d8b0086115c71a822f006601b410a85fd01fd003e0d889ef1c2608c4231807d125614c400741378caa0b7416f8119023e34e41698093024603b62b48a76803312fc2758349064603ac6a386af06d60cd4076822700320cda076c0eb0d5e0e8c19a84bf09d635840c081b30086111c0a0803280af046c02b4083897e0ae46c5812913de384c583816f0a12109c0764057800a108c20f84bf00ae306c2758121010604b41698093024604c62b28a76825b0a5c0d940838086020c72c80930122319c013813480af108c20f84bf068e048409482571c26015c04982290ad611d423141298086115c57981ef0296358463989311a0204d208bc4bf1a9205bc2848475068a118c6b0856b04460a840d940ff9ac205fc07dc14b17360a0c12f40f583620a72076c1b5056e024a072c3490d0217dc01c826881c72fd4589897517d9037e2fb8295051503661028228818b12fc24f84a5144e316447c84ea818708f400040b9823e24aa054c4bf04d200e4053c2950ca502860d984bf09d6396c191842305ba19542ae846304fe163201ec53b0079027e25f850918b22772044caf91a322e7a03cc10704aa3522032ca1503b60322029c637007b127c51340398b9212fc31b858d1a9205bc72740339b16048c16b8229062200cc0a182bc805f12fc0d98c1b068a118c114853d04f900666b084bf09d605346c58123045a089c1888142802b09145a5400b8736036469640098bee0b5415186bc800b002c00c802f006e005400484190eb2001401e884917622d445dd82a7067e04dc06b839b0cda19c433980010d9a19a4617840d11be0f0a017c015001210643ac800515fd006600a800908321d64566800580122124005803d005e00e401b8053000a006202ac3891b5d006600c8000800b0024424800b007a00bc01c8053083200042c08519000a16b42068200800b2d2c5d5833f05ce012c0d485bb097600143368be90d9e31b2029c04b026e00dc5a48bab06621e243388673008f19a4617809e80730024005803d08322124017803900022b2c55e8ac5158e14642c0865707360b9c19f85ad081a1bac37286590dc6302c36684b70c6a279c34285e906e211a42018dfd0a2100e609b8ac4805f00f400580150012212455c804700a62bf457b8af915be00bc28c833f160610341cd8af705ce2bf425d8bfd00720cb43838ae906b2136421887e080a70004023c009007a04dc57b403d802a26cc0044019969e00645dc402f80aa2be200cc0d70b5a1034541400b80121aa400a400980122f0c00a800b0012006407283210692282c202834317620dcc41886d30dae1bbc3418cf5037e2eec1cc83e901da2a2200cc00b0012005400c802f007a39a45e48037176220c423686cf0dae02bc3ff86090cd61a0c1358cf50d4604ec5dd8b79037e03c42038a59075216ec13d8062807b2ec41198b50805f002457f4019802a002c0048aff1caa00dc0258bbb003202a45a84019826204ec050400b959a002600a80470012002c00c8453027629cc5d68b7507160c4a00cc00b0012011c00a801902760c84229843b0692282c00081210186144c336867318161b3461789a510622eac5a4802f081100660238015001604ec190845308760d245058001080a2b1c50d80c3073201942d6803d016a063c6db80e30435002e0048047002a00645e0800b159100b61cd86c30f11002e03a8b75175a031409d8037001500660048047002a02e4025803700320e6420380a901ea02d403c8baf14f62d3c418802d00a61b3a03cc407073203d405a8037009602a403a80790002395c4f4834701fd01e6203839908460b746ed8079005a2dc42368267015e0baa03ccb4908da099c0748602805b04ec02f80df00f601e452c81f3142e0924608802d011211240b282ce803304ec00c8a7b1772029c1f5401980ea03ec20f80190002395c07fc5810a32102c4fa40fb849e2eaa070c2190d9d0066211813b038e00640f283e4817304ec1a181af158a286c05382e706e6389456340a7883e0062004c01501ca0054023800915922f0403a831b16ea396c0c389e90001002607084070732005405c80670636276c023813b0002002402580370152072c05a89e9169e017c07180451ca60d941b6838f060a029c0c640098172000409d80e1002a011c729835908121b9437680090c262af46ad80a1157d038600a80b900ce0c6c0008a0b13d22ee205cca470029011e57d801501720394023843b0f260382072c47104e102e657d80b9008e101c070c39900770d0c55c8af71b060b4401d872c8173011c00a831b1cb601561d98afd00022c0c2c0805503062b044c18de7130101560c387cd047627ac22d8192808f0054023832114162be2023c01500aa2be400a841f008e317c1b480eb187e280c6aa8157062d011e20f8015008e060c62f8369008a03ac1bf84431aaa0b0c53e8493158224ba023c1c7002a011c09681b9030a1cd202ac31b1caa396c02a806790d62ffc1804055962627a4588400b867e)))) (q (q (ReplayFast.packedGroup 6 0x15c20387b900c31e9c1c3879880af015c1628b9e80af2c2c5708233161d013e02f879d10ce233c44387b906e6097415d4035812202946774033897e35842758655056a04da017c00b001e007c4768017004e0d1c08d812101221be42154013820e1be445187790ebe1d742a6877c80230a14017400f800a002c25f8123072e056c00985ab009e0d2402b80330262075c4958113026a01f408582270936306c058847300b200440968097006a01840648001001e102c2068bb680c317c40838d488067001402784bf0246002c0ad81d70026015c098892b023e02cc0588113026a01f46c580a70ba217242fc8033076215043c184730a1601840218087036602f405a40338216044c25f8d8b00660194614816680af001425f812302b6075c6c585cf0792089c495846f023e1f441018d5f050a0264556404f800a004c09a85ab097e048c005815b072e362c202841f084604c403e822708de00ec0908093012207642b38035142a003a01dc0dd01d203ba017c09917c9003e0078a11173a2b0c5d08e4704cd004e00284bf0246002c0ad81d71ac213ac22780130692126c11381bd0ca9004e00284bf0246002c00284bf09d6112c21f8d8b0846089c24d811b083e29dc090809303b2285408884051ac20674002800b097e056c1cb82351c8e003c50e803b15f5003e5d58bb7018e2d2a005c005097e362c005841906920c8c0078027002e0cd41b785fb0bee004c017805701d6013a02bc565033e24f451f8cb107fe0c64085810303d60852027c419069212fc19a836f003e0d8c02782d303b202ac10e8ddf07f6364a027c92d08320d2425f833506de1aac2fb8029002e047c085808b11ca29b45cd830f04c6142c11484e90366058c0aa402f802610641a48323097e0cd41b785f70bf6005c01386e7005e044c3b18094805f005c01380910033047c07d401388320d2419184bf066a0dbc2fb8d6109d6004c2b4801901d6042451f83fe803312fc275856908320d24191836f0bee090c7098a3f1b5604a2009c335002e009c373801301d2044c73081b28027005c0138091023e03b2007c41906920c8c25f8d8b024604cc007813100320d2c0828012801f12fc0db841906920c8c099812309d6003c0898c8300330cbc154400f897e10646b0813309d604dc0918d8b001e384c20c84bf003201e404982b91485006620c8349064612fc6c5811f022e17fc4ab8013863204ec3c1400f808638d4156400b80ae003c00c8013005e013c04180e9022639640054083809e004c0178005183600640078057097e020c498820d01f5020e02f8017004e025c048811f052e23941418794809f00140098c1b001e00bc41e806f003e009c00c805706920c8c25f8d8b0992001c30585d1036604bc04181130212046432985f9001624f4143808d063202b410a821700be02d412d826f04b21474247871910a23224525400d973e013c57c400b80be005c0138005183606742d58349064612fc495829f012a0c3c532850b0f7e06fc006840717262fbc5b4800b15b500365b18bdf001a2fda041c00500ae0d241918013183600bc00785d10366398c2e485bd107a01bc02f8029002e006425f8d8b1c6a150c0418287063202240c8809f852609bc05a89ff0029022638281488107017c0148017003e009c04b82cb14ca0c3c3df82930f2900be002801318360064007805706920c8c25f8123005e089c18781311256044c002800f0032004c60d8135097e048c03e8057005e0d241918227062200440d98019001e001409a84bf024601f40098c1b00ae00bc1a48323044e0c44008830f125602cc05b8097006a060c4978b5502160e5c2d58289019e00042068a11158207345b74011808606c40088e59012d00be09a8349064617442e4801b005d01e60a7892a8067042c3c1853f00c9006e25f81231b16010c731803303ba04fc615801a80270064007800500ae0d2419185630106004c0448079068a027c0174089823203ea03cc05f0252047c47280790bb239641418bdd133d01e62e2807901e9004e27484bf1b16048c09a822700fa31cc1a280e9008607bc0c28013112a025a041c00f0ac6001427484310032015c1a48323097e362c05485d10bf2020c355802f01120a1c18c80ff01a60424046805f016a09847238d1902e503fe00b81850f06017c0c880b501fe27fc09e4089801e158c00280570ba20d241918019010600bc22385bd097e362c2748017030a150c19a805f086216ac677830f0a1608a40b180b50272034c0898089053e101c5a68ba100162b2209cc139016a096c49b80db027b03545a5413995c624dc07fc9ff15f1020e1a480a90bf216f42e88563064600bc25f81230ac613a46c58043088e0b5c0c280130a861e0c44a82ae8033003c002805706920c8c25f8d8b01d6173c2ed85d50b86006460d819d0106280c10681b306b20d8c4728e630a8628bc1628aaa8107170c2ea85cf097e362c09183a1044e11d409d85428033170c2ea85db0b9e0d2419184bf1b1613a400c81230dce00bc00b8363030a371a00cc3a1044e109c1a2854300860612007c00500ae0d2419184bf1ac213ac00c8137001e03740898119010603ee472800081070d2425f8123044e08c4568830f0086115c0a0892b126200ca007c4bf1ac213ac00c8137001e047c041400f897e) (q (ReplayFast.packedGroup 6 0x12fc3ac8349063613ac22a81fd0b19002e25f842316fa20547158017001500360048005097e003400d83490eb20c6c00780290026005400b801918360c1c1e8801706921d6400c830718360cd401384bf063600a43548cb1052e0d940af808e80330bec00c4015897e1d641a4831b0052005460d802f07a21d3a017c349002a306c25f8e3719f61d6418d8029005e0bf465882ef03560a4414b81830062082c2f681048063362c018812704820fe4081812a8063362c04080b101661e0c0a981f8805f0d243a78015863612fc6c582ff05de256a009c005097e0034004801b0eb20d2418d8029001e0ca400980151836044c1e88082805314dc2cc868a802b001400d8013022600241a4831b001a12fc67d8135002a00ba009c005001e006c00684bf00a20014006800f0012006c1a4831b0eb212fc1948c1b19f604d4113842d002a004c3a74015800a002400d875906920c6c00784bf19f600341948c1b0bb60f2466281b2801f001425f80df001a00142de85cf0ba2002400d834906361d6425f802901a6044c0178c2319f6030400b808305f6023460d806f036605540ba805f07d606bc05a826f002a3184007402f83ae24ac06e88948053003400285bd0b9e1744004801b06920c6c3ac802900be030401782fb0df201bc04f80610f3900be013824a8053003400285bd0b9e1744004801b06920c6c25f8d8b19f600a4017889505fa01f41778033191e0b7c16c811f00623422019c5bd0b9e12fc67d807d06920bf444a834f1836174432985f9043a06cc018c4bf1b1635140f080c102e203f4064402f800a0024006801b0e9e00a61a4831b097e33ec2de85d11b160bfc17d82ef1a620d54125401b801a002400284bf0832108c0058027003e005c40a834719da0c14181811b024211141948315027632fc04281ff0b8a3422007cadf15ee392457d400b8846106420f84bf19f604d400781250236006c67984bf089a002a00dc227097e362c23a8cf308aa13a46398def142a34c444a835112dd003e2118419097e33ec113841f06360c84194800f05360b34345847d0412357a007c4bf083e10642118cfb06360c841948c1b044e10b409a800f002732c444a82fd00fa0a5c117806b011e028c02c400f8846106418d84bf06420ca43a7400d8012001425f8d8b1ac213ac7158459001a0d2418d82ff05f61f4c53e8221001e0cd404187e507a6044c08f8b550caa030a007ccfb05de168c1ca80f303ae02e432a400d8012001425f84eb088a115422c8e2b1ac2132420c8423001a005c0d98347162a049408d8121001e004c53e400f802e007c18a82e9050222c445a885d0a9a21fa006c005001212fc27584591ac206cc00284bf1b16002420c842319f613ac715800b024a046c729836506360c7454385a306c1002e53e82210061002600284bf0012002c0138017001a156c00783490022127c02982b0801b002c00b80270012001425f8d6109d606742ae800f0692129452e868101ca16344c380a905a6025411c81eb0d56034c0758359001a017c05a8265105a101c16d400f884623d4678811b011d002e0048005097e048c005855b026a003c1a4801b028a039453b803d00a603a467882ab0125006e0028009097e048c0058135001e0d24062801180721a02007c55b083e106421188f5144a29dc01d8092801712fc0918d6109d615740058a77001e0d242528a5d0d02039405489870646024c2f9801b01ba08c2007c4bf0832108c5be8499044d002e25f84eb0aba3584091841f073e282c6a383a3018a0c8c435801b0141002600284bf1b16002c0078419048e004401483350012059c01780330032159451f83ff021e03ea00cc019010500ce19a80eb123e013c1b181d9040e18146d582d2805f004419a8005001e002c25f800908323584275844f089606cc496802f147e0ffc078810f064a0002017c011000a003c6b0800b097e13ac22781b301d224b420c819d066a00241238083023e239406180e28023001400784190016091c25f8123028a068c0178033026200d40748113023231cc1978c1b050a0264008819d01c628745864035800a12fc091800f028a00cc098802f034600d408f8093051a319a01ac005097e048c0078145006604c401781b70346002c20c82471b1601e405880b31b42041401a85e118e614c410a84730a16058c2574035800a12fc00781b70346002c6c580351bde01ca01ac0050066175c0058211001e106425f8123028a04c403c80b3016e37d40b381608067001400784bf036e068c20c83490016362c275849b01b23202017c145097e048c20c83491b16094c2fb828b04d205bc16f82d90232047c09881b51979003e00284bf001e00bc019803500a3019407d404f81d617542e18825140500d60198005005e0d24005800f003e23b419a84bf1ac213ac0ce844f093606cc5138c59045203a4079820f0d5e14e4498837d1282267c08f83b911ca038a019c005005e002c007802902ce007c476833500be005c01384bf1b1600cc2e885cf0b7a172403680650ca617e401a83590df224f402b804f0226042404680ad00a213a468281b2806b0cd400b8027006a044c041c29f0106231c1c9876681070e141c68778806b38d401a854280cb045414a4057897e06741638c1b0f5610c422786c105e6252a027c05f009e) (ReplayFast.packedGroup 6 0x1b3c1ac87ff01ee355c0bd8057001a13342dd4005800a01aa007c03900da345c02540058096001400781a900d209e401c400f800a01bc1ae802d0589001603681a900d2002c01a8045000a36e4019400580d200dc0058035080e0e6400780b5003601141ac823f00ae0014182831b00672a2c018400580a60ecc17d8e5b0002395c00285c08037018409d804508a6006c4b681790066011a024c39707320e6c091805f00a900ce0d6804e805b06a4036402b80e200b42a14023806a00c44bb8000803b002c0194009804a010c1a0839907ba007425c804b00d200dc09d8009080e0b440078031016a00ac229804f035a394c011804786b208fc02b402b80a60bd4243804e803b01a4021802507320d0400e84bd0013002401c401d80d2010c025806d004a00ac02983dd008e0c6c4ed801d00921b7457880bf0236108c088818300ce25ec49a8455088a035c0658056808f014c1cc8801006100ae036897300d2010c025806d004a0d041cc8037080e00e46a5800914221b2c25b85ab0c2626e2012c00b0069006e19086b2802f10742e780788017002c01c804b002e36cc42480568017012c0058069085e106400b8053003600c436e831b009e060c6da81770849006e005842f00a6006c0218069002e288c36787ff006e386c1938063009e05d406d84590331006e0058069006e10bc20c80170692051c25f831b00a600c402b804d0f1219c43398669185e1d2402d804f046e1164664400b802e212400580d700ad002e012884900da10643ac801700d2015c01b800b06920cc418d8789006219c4339804d008d002e01b8053000210342c0800b016a395c00d402580da010c03488490832012400b805700620e6c6a78c7700a61b941e0802a803703a44af4017809601ac03b841b00f601f40cd807f0072005c0128042802f00fc05a80170036035402b407b80f601f603e806c80f701ac03b81a900a60f0403d402580d6009403b407f8d5201aa03ec06b03a601de035804b00ee06a4354807b923e0d64162803880ef01b403b807b028a010a03bc92d09ea01ec0d1807f00fa01dc12881011b9901fe49680b480fb00040d280cd073e01ec0918057048a035403e81190d5e139c49f407d882a01f44d489a70c6626aa03ec39f0246139c385407b925a105402f8001016a01ec02b82450e56219c03e811910b101f6319887080f7026c3558dcc80f329040ce8d991b2e19c419986c503aa13aa03ace3f06b6306a00cc33b0031000e0018b2080e7000c0d04071800628e2037c003167501b60018b2e80d7000c594406980062aea030c003146901760018b4080b3000c58d405780062c6202ac0031639014e0018b2c80a3000c51b404f80062c7a025c00315b9010e0018b308083000c59a403d80062cfa01dc003167900e60018b24806b000c595403380062cda018c003164d00be0018b38805b000c51d4027800628f2010c4eb031213ba00dc1a90ea100661b98e1f077d005e2198d5700420d642d582f90e1210cc6fc4015883e0d7a009c3971b39003e06d8958801b0e74168400b80d230c40f1400985ca375c6a54007897e362c11240058ac60d5a001c003000e0014007800d001225cc009800b006e2f2c5bd826b0cce19943ff86cd002a1aa44248bbd0f122d4a001c01700322124004800d198a0d64002800f000e004c005803700962a145d98b53023a0b9c19f80d70736000c05a86670d9e069463a8055061500660068009000a003c0058037000e005c6628359150a2f1408e81f502d9005e0068009000a334c1864013801a00244b98045000a0c6c729801d060a0d9422282e108be0de2004c009000e0014006800b001e004c3a980db006e352c365866b18ea02bc6c38175002e184c6718b7a802f1ccc05a4013801e002c00b8009000a001c5de8019009600140038b7b17660cfc44e8bbf00e232440094019883e091c002800716f636fc5e54017800a001c5d3800f001600140038bbd001a001407580170032247c020824306c60a3a00cc00d083e006400b8012803303ac1d2807b01ce179a00bc0eb083e010c01b800d048e005c1cf891f048636742c5835906c6170c33382c51b0e06740ba81851b8e034200bc00d083e091c075800503920b94025800702762a145e28bcb067a01fc13a800116a6102c2c080f90f0226b40c582a4801b00340038005179d003600c8419001a1d6400b4019801a005c22983210016003c00d8747008a0c0c1ac86f9000a001c5e28bbd00322ecc1b984070846276200dc453087639547298359003300140038bc516f600045de85131862102200bc00b001a005c00780190d52212401b8007000a2ecc5de8b5305ce0cfc0164019801a002c4d98017801e005c0708014802f003c002800705ea2f2c002800700ea2dea007c00506f500360058005000e003c5d38007000a00345e7400f801600240028007002e2f3c00380050cba107c56780bb178a00541f1800e802f001c0028bcf141603ac0038005007e107c18f8acf0096005c1cf891f1b3a0d6433382c518ea01740578175042607da00bc005000e2f140028007150a2f2c0fb8c3500fe1b040e78b52802b00140038bb30e5a2f12009c007000a2f14007c005000e2ecc1198b52801b001c00288a91779002e00282c880130ddc002c005001a002400587590022))) (q (ReplayFast.packedGroup 4 0x3e0068005000e12fc1c18059061213ac53e85e9003a00341ce8019009a01a2003c053001e00e40358007000a0034034804d07ee12fc6c58309068e002c024801b023a11642758065002200a42f08653006a17a420380188037012c039800d009625c4027400d80360034029401b8062001400d84bf02b623b400f8c208037006c007402192e600e200dc00d0062107c1238052801b0034010801b004600ec72a805c8047006c01080390016001472a80510029006e002801b097e012c01084810016107c0758079002e0eec6f380050096005c25f8383005a008c02b402d8002102c01a4023800a012c00b800100961604171895e804300340218023007201ac1ae8005009600fc25f800b009200842d58a11080e00d2010c005097e0084025402380d6006c0118007800a0114240804b19da0c141a48e5b0306046c72b893501ae001409d800700ad008e18d80308037010c006c00d09ea003e004806a801b03ac20f800b09020014006804507ee0e0472a82c30b0e008a006c41f001600140258035001a005c01c400d8002145c240809c800b01b4006800500d2003c173800b006a20c419d86cf083e05ac61f400f801a001472a8030801b012c01c8005001e014c036800d07b600c2006c00b006a107c034803f009a20c419d83731972) (q (ReplayFast.packedGroup 3 0x12c0038a1d1a4a067406d8069001232b403a8b92800f01ac0018a0b001a0c2417883228007001c0018039049a0d1c1bf800518be1114021800b00d200641fb800d0b86173c271800f02460e5c1d0886100561ac4013400f866a30fa001c007000a012c25f8d8b001e0fdc62f836919a6111400c88610246005449684111a52000c0c184e90022204200ac005002a00660ef81d91b35004600284bf001a0c2453e8383009624b40a28d29021a1f1400184e90d02207c40d87d7100a1254139400f801a0c24007840506460d22007c02f000a001c25f838300b2012c00785cf0bb61a0401e80410b02035420f80eb12bd) (ReplayFast.packedGroup 2 0x3480010006003400286cf10620092002c00500961ffc07b8d9902f606742188c1a800700140108002800301a4002800312e600240058043007201ac00680050096005c026803500020efc358841f00261b3a001c00b001a000c1788309000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23341 : (runProg 6 (evenMask 217) (s23341,get4 s23341 0) p23341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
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
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h74 h80 h85 h88 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4318,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1382 91),Z5854,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2432 u103 103),Z3258⟩,⟨⟨(R u74 Z489 74),(R Z4516 u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1531,(R (R Z6485 u24 24) u88 88),Z1531,Z1531⟩,Z2647,Z3388⟩,⟨⟨(R u80 Z754 80),Z4690,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1759 u102 102),(R (R (R Z6980 u24 24) u70 70) u88 88),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2824,Z3786⟩,⟨⟨(R Z1037 u88 88),(R Z5379 u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z2224 44),Z7513,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u44 Z3069 44),Z4122⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4360,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1399 27),(R Z5993 u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u80 Z2477 80),Z3275⟩,⟨⟨(R u27 Z531 27),(R Z4556 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1549,Z6556,Z1549,Z1549⟩,Z2682,Z3524⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4732,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u104 Z1856 104),(R Z7084 u71 71),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R (R Z2885 u24 24) u40 40),Z3833⟩,⟨⟨(R u21 Z1101 21),Z5429,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2307 101),(R (R Z7647 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3142 121),Z4166⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4428,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1446,(R (R Z6245 u24 24) u88 88),Z1446,Z1446⟩,Z2570,Z3300⟩,⟨⟨(R Z640 u5 5),Z4598,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1591 91),(R (R (R Z6818 u24 24) u68 68) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2732 101),Z3632⟩,⟨⟨Z916,Z5091,Z916,Z916⟩,⟨(R u37 Z1972 37),(R Z7143 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2944 121),Z3881⟩,⟨⟨(R u21 Z1160 21),(R Z5716 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2350 u38 38),(R (R Z7678 u24 24) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3188,(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4478,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1505,(R (R Z6456 u24 24) u88 88),Z1505,Z1505⟩,Z2590,Z3339⟩,⟨⟨(R u80 Z701 80),Z4652,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1654 u88 88),(R Z6926 u70 70),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2779 u38 38),Z3670⟩,⟨⟨(R u27 Z954 27),(R Z5183 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2148,Z7383,Z2148,Z2148⟩,(R u121 Z2976 121),Z4080⟩,⟨⟨Z1307,(R (R Z5775 u36 36) u120 120),Z1307,Z1307⟩,⟨Z2389,Z7735,Z2389,Z2389⟩,Z3207,(R Z4274 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4326,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1387 91),(R Z5870 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2438,Z3263⟩,⟨⟨(R u74 Z500 74),Z4528,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1535,(R (R Z6490 u24 24) u88 88),Z1535,Z1535⟩,Z2652,Z3446⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4704,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1765,(R Z6998 u70 70),Z1765,Z1765⟩,(R (R Z2853 u103 103) u120 120),Z3813⟩,⟨⟨(R u21 Z1044 21),Z5383,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2230 44),Z7526,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3100,Z4142⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4376,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1403 27),(R (R (R Z6056 u24 24) u70 70) u88 88),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2523 121),Z3279⟩,⟨⟨(R u91 Z557 91),(R Z4566 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1554 27),Z6564,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2689,Z3566⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5021,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1883 37),(R (R (R Z7112 u24 24) u71 71) u88 88),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2930 121),Z3859⟩,⟨⟨(R u21 Z1105 21),Z5447,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2316 101),(R (R Z7651 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3155,Z4180⟩⟩,⟨⟨⟨Z88,Z4446,Z88,Z88⟩,⟨Z1476,(R (R Z6353 u24 24) u88 88),Z1476,Z1476⟩,Z2577,Z3309⟩,⟨⟨Z665,Z4612,Z665,Z665⟩,⟨(R u91 Z1598 91),(R (R (R Z6824 u24 24) u68 68) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2753,Z3639⟩,⟨⟨Z926,Z5125,Z926,Z926⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R Z7334 u24 24) u88 88),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120)⟩,(R u57 Z2948 57),Z3890⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z5737,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨Z2361,(R (R Z7682 u24 24) u88 88),Z2361,Z2361⟩,Z3195,Z4230⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4488,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1509,(R (R Z6469 u24 24) u88 88),Z1509,Z1509⟩,Z2594,Z3353⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z4662,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2797,Z3746⟩,⟨⟨(R u91 Z973 91),(R Z5274 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u74 Z2161 74),Z7388,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2980 121),Z4088⟩,⟨⟨(R Z1331 u10 10),(R (R Z5783 u36 36) u120 120),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2403,Z7755,Z2403,Z2403⟩,Z3211,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4342,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z1391 91),(R (R Z5907 u24 24) u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u104 Z2463 104),Z3267⟩,⟨⟨(R u74 Z507 74),(R Z4538 u120 120),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1541,Z6496,Z1541,Z1541⟩,Z2660,Z3491⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4714 u120 120),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1801,(R Z7023 u70 70),Z1801,Z1801⟩,(R Z2858 u103 103),Z3822⟩,⟨⟨(R u21 Z1057 21),Z5397,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u44 Z2239 44),(R (R Z7637 u24 24) u88 88),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3105,(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4398,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1423 91),(R (R (R Z6121 u24 24) u71 71) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2541,Z3283⟩,⟨⟨(R u80 (R u74 Z592 74) 80),(R Z4578 u36 36),(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R u27 Z1566 27),Z6662,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2696 u120 120),Z3589⟩,⟨⟨Z894,Z5033,Z894,Z894⟩,⟨(R u101 Z1899 101),(R (R (R Z7116 u24 24) u71 71) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2934 121),Z3864⟩,⟨⟨Z1139,Z5571,Z1139,Z1139⟩,⟨Z2325,(R (R Z7657 u24 24) u88 88),Z2325,Z2325⟩,Z3174,Z4188⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4458,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1496,Z6358,Z1496,Z1496⟩,Z2581,(R Z3314 u120 120)⟩,⟨⟨Z670,Z4624,Z670,Z670⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R (R Z6828 u24 24) u68 68) u88 88),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,Z2764,Z3645⟩,⟨⟨Z931,(R Z5144 u120 120),Z931,Z931⟩,⟨(R u121 Z2102 121),(R (R Z7340 u24 24) u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2952 57),Z3915⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z5750,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2374,(R (R Z7686 u24 24) u88 88),Z2374,Z2374⟩,Z3199,Z4246⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z4498 u120 120),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1514,(R (R Z6474 u24 24) u88 88),Z1514,Z1514⟩,Z2626,Z3375⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨Z1712,(R Z6956 u70 70),Z1712,Z1712⟩,(R Z2804 u102 102),Z3756⟩,⟨⟨(R u91 Z982 91),(R Z5342 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2170,(R (R Z7503 u24 24) u88 88),Z2170,Z2170⟩,(R u57 (R u27 Z3003 27) 57),Z4098⟩,⟨⟨(R u74 Z1352 74),Z5799,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2414,Z7760,Z2414,Z2414⟩,Z3234,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1395 27),(R (R (R Z5982 u24 24) u68 68) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u104 (R u80 Z2470 80) 104),Z3271⟩,⟨⟨(R u74 Z511 74),Z4546,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1545,Z6547,Z1545,Z1545⟩,Z2675,Z3510⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4724,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1817 u103 103),(R (R (R Z7056 u24 24) u71 71) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2870,Z3828⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5405,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z2278 37),(R (R Z7641 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3132 121),Z4158⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4416,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1427 91),(R Z6150 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2560,Z3293⟩,⟨⟨Z622,(R Z4588 u36 36),Z622,Z622⟩,⟨(R u91 Z1584 91),(R (R (R (R Z6719 u24 24) u68 68) u70 70) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2703 37),Z3615⟩,⟨⟨Z904,(R Z5084 u120 120),Z904,Z904⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z7133 u71 71),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u121 Z2940 121),Z3875⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z5609 u36 36),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨Z2341,(R (R Z7674 u24 24) u88 88),Z2341,Z2341⟩,Z3180,Z4198⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4470,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1501,(R (R Z6449 u24 24) u88 88),Z1501,Z1501⟩,Z2586,Z3319⟩,⟨⟨Z681,Z4640,Z681,Z681⟩,⟨(R u80 Z1642 80),(R Z6847 u68 68),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R Z2774 u38 38),Z3661⟩,⟨⟨Z935,(R Z5154 u36 36),Z935,Z935⟩,⟨Z2117,Z7349,Z2117,Z2117⟩,(R u57 Z2956 57),Z4062⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z5761 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2380 u102 102),Z7693,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3203,Z4256⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z4506,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1518,(R (R Z6479 u24 24) u88 88),Z1518,Z1518⟩,Z2641,Z3382⟩,⟨⟨Z739,Z4682,Z739,Z739⟩,⟨(R Z1737 u38 38),(R (R (R Z6976 u24 24) u70 70) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2813,Z3778⟩,⟨⟨(R Z1011 u24 24),(R Z5375 u36 36),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z2219 u108 108),(R (R Z7509 u24 24) u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4110⟩,⟨⟨(R u91 Z1378 91),(R Z5849 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2424,Z7834,Z2424,Z2424⟩,Z3246,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1383 91),(R Z5857 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2433 u103 103),Z3259⟩,⟨⟨(R u74 Z497 74),Z4520,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1532,(R (R Z6486 u24 24) u88 88),Z1532,Z1532⟩,Z2648,Z3390⟩,⟨⟨(R u80 Z757 80),Z4692,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1760 u102 102),(R (R (R Z6981 u24 24) u70 70) u88 88),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2827,Z3787⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5380 u36 36),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u44 Z2226 44),Z7516,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3074,Z4134⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4364,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1400 27),(R Z6009 u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u104 (R u80 Z2481 80) 104),Z3276⟩,⟨⟨(R u91 Z546 91),(R Z4558 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1550,Z6558,Z1550,Z1550⟩,Z2683,Z3525⟩,⟨⟨(R u80 Z822 80),Z4928,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R (R Z7107 u24 24) u71 71) u88 88),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u57 Z2915 57),Z3837⟩,⟨⟨(R u21 Z1102 21),Z5431,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z2310 101),(R (R Z7648 u24 24) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3143 121),Z4172⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4432 u36 36),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1447,(R (R Z6246 u24 24) u88 88),Z1447,Z1447⟩,Z2571,Z3302⟩,⟨⟨(R Z642 u5 5),Z4600,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1592 91),(R (R (R Z6819 u24 24) u68 68) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2734 101),Z3633⟩,⟨⟨Z920,Z5103,Z920,Z920⟩,⟨(R u37 Z1973 37),(R (R Z7308 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2945 121),Z3882⟩,⟨⟨(R u21 Z1164 21),(R Z5734 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2351 u38 38),(R (R Z7679 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3192,Z4224⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4480,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1506,(R (R Z6457 u24 24) u88 88),Z1506,Z1506⟩,Z2591,Z3341⟩,⟨⟨(R u74 Z703 74),Z4656,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1659,(R Z6927 u70 70),Z1659,Z1659⟩,Z2784,Z3729⟩,⟨⟨(R u91 Z967 91),Z5184,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u74 Z2150 74),Z7384,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2977 121),(R Z4082 u36 36)⟩,⟨⟨(R Z1328 u10 10),(R Z5776 u36 36),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2390,Z7738,Z2390,Z2390⟩,Z3208,(R Z4276 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4328,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1388 91),(R Z5871 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u44 Z2441 44),Z3264⟩,⟨⟨(R u74 Z501 74),Z4530,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1537,(R (R Z6491 u24 24) u88 88),Z1537,Z1537⟩,Z2654,Z3447⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4708,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1787 u36 36),(R Z7003 u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2855 u103 103) u120 120),Z3816⟩,⟨⟨(R u21 Z1046 21),Z5387,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u44 Z2233 44),Z7528,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3101 u108 108),Z4144⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4380,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1404 27),(R Z6062 u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2525 121),Z3280⟩,⟨⟨(R u91 Z558 91),(R Z4568 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1558 27),Z6566,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2693,Z3570⟩,⟨⟨(R u65 Z859 65),Z5022,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1885 37),(R (R (R Z7113 u24 24) u71 71) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2931 121),Z3860⟩,⟨⟨Z1112,(R Z5450 u120 120),Z1112,Z1112⟩,⟨(R u101 Z2317 101),(R (R Z7654 u24 24) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3158,Z4182⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4448,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1483,(R (R Z6354 u24 24) u88 88),Z1483,Z1483⟩,Z2578,(R Z3311 u120 120)⟩,⟨⟨Z666,Z4614,Z666,Z666⟩,⟨Z1606,(R (R (R Z6825 u24 24) u68 68) u88 88),Z1606,Z1606⟩,Z2755,Z3641⟩,⟨⟨Z927,Z5127,Z927,Z927⟩,⟨(R u57 Z2067 57),(R (R Z7337 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2949 57),Z3891⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R Z5747 u120 120),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨Z2367,(R (R Z7683 u24 24) u88 88),Z2367,Z2367⟩,Z3196,(R Z4238 u120 120)⟩⟩,⟨⟨⟨Z317,Z4490,Z317,Z317⟩,⟨Z1511,(R (R Z6470 u24 24) u88 88),Z1511,Z1511⟩,Z2600,Z3359⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z4664,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6948 u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2800 u102 102) u120 120),Z3747⟩,⟨⟨(R u91 Z977 91),Z5321,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u74 Z2162 74),Z7394,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2981 121),Z4092⟩,⟨⟨(R u74 Z1345 74),(R Z5786 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2404,Z7756,Z2404,Z2404⟩,Z3219,Z4286⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4344,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z1392 91),(R Z5965 u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2464,Z3268⟩,⟨⟨(R u74 Z508 74),(R Z4540 u120 120),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1542,Z6534,Z1542,Z1542⟩,Z2662,Z3495⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4716 u120 120),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1812 u103 103),(R Z7026 u70 70),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2860,Z3823⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5400,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2242 44),(R (R Z7638 u24 24) u88 88),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3106 57),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4404,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1424 91),(R (R (R Z6122 u24 24) u71 71) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2553,Z3284⟩,⟨⟨(R u80 (R u74 Z603 74) 80),(R Z4580 u36 36),(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨(R u27 Z1570 27),Z6677,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2698 u120 120),Z3591⟩,⟨⟨Z896,Z5039,Z896,Z896⟩,⟨(R u101 Z1901 101),(R (R (R Z7117 u24 24) u71 71) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2935 121),Z3866⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z5587,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2329,(R (R Z7658 u24 24) u88 88),Z2329,Z2329⟩,Z3176,Z4190⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4460,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1498 u85 85),Z6362,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2583,(R Z3315 u120 120)⟩,⟨⟨Z671,Z4628,Z671,Z671⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z6842 u68 68),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,Z2766,Z3647⟩,⟨⟨Z932,Z5145,Z932,Z932⟩,⟨(R u121 Z2106 121),(R (R Z7341 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2953 57),Z3927⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z5751,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2376 u102 102),(R (R Z7687 u24 24) u88 88),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3200,Z4250⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z4500 u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1515,(R (R Z6476 u24 24) u88 88),Z1515,Z1515⟩,Z2627,Z3376⟩,⟨⟨Z735,Z4676,Z735,Z735⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z6971 u24 24) u70 70) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R (R Z2805 u102 102) u120 120),Z3757⟩,⟨⟨Z985,(R Z5353 u36 36),Z985,Z985⟩,⟨(R u44 Z2175 44),(R (R Z7506 u24 24) u88 88),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 (R u27 Z3012 27) 57),Z4100⟩,⟨⟨Z1355,Z5820,Z1355,Z1355⟩,⟨Z2418,Z7784,Z2418,Z2418⟩,Z3239,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4354 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1396 27),(R (R (R Z5984 u24 24) u68 68) u88 88),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u80 Z2471 80),Z3272⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨Z1546,Z6550,Z1546,Z1546⟩,Z2676,Z3517⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4726,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u104 Z1845 104),(R Z7058 u71 71),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z2881 u24 24),Z3829⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5408 u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z2285 37),(R (R Z7642 u24 24) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3136 121),Z4160⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4420,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1428 91),(R Z6152 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2562,Z3294⟩,⟨⟨Z628,Z4592,Z628,Z628⟩,⟨(R u91 Z1585 91),(R (R (R (R Z6736 u24 24) u68 68) u71 71) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3616⟩,⟨⟨Z906,Z5085,Z906,Z906⟩,⟨(R u37 Z1969 37),(R Z7134 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2941 121),Z3876⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z5636,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z2342,(R (R Z7675 u24 24) u88 88),Z2342,Z2342⟩,Z3184,Z4202⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4472,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1502,(R (R Z6450 u24 24) u88 88),Z1502,Z1502⟩,Z2587,Z3321⟩,⟨⟨Z691,Z4644,Z691,Z691⟩,⟨(R u80 Z1644 80),(R Z6874 u68 68),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2776 u38 38),Z3663⟩,⟨⟨Z936,(R Z5155 u36 36),Z936,Z936⟩,⟨(R u44 Z2119 44),Z7353,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 Z2973 121),Z4064⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z5762 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2381 u102 102),Z7695,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3204,Z4264⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z4508,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1520,(R (R Z6480 u24 24) u88 88),Z1520,Z1520⟩,Z2642,Z3384⟩,⟨⟨Z740,Z4684,Z740,Z740⟩,⟨Z1752,(R (R (R Z6977 u24 24) u70 70) u88 88),Z1752,Z1752⟩,Z2815,Z3780⟩,⟨⟨Z1019,(R Z5376 u36 36),Z1019,Z1019⟩,⟨(R Z2220 u108 108),(R (R Z7510 u24 24) u88 88),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3040 91) 121),Z4112⟩,⟨⟨(R u91 Z1379 91),Z5850,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2427,Z7849,Z2427,Z2427⟩,Z3251,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4322,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1384 91),(R Z5863 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2435,Z3260⟩,⟨⟨(R u74 Z498 74),Z4524,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1533,(R (R Z6488 u24 24) u88 88),Z1533,Z1533⟩,Z2649,Z3441⟩,⟨⟨(R u80 Z760 80),(R Z4696 u120 120),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1761 u102 102),(R Z6983 u70 70),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2829,Z3799⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5381 u36 36),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u44 Z2227 44),Z7522,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3089,Z4136⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4366,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1401 27),(R Z6013 u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u57 Z2490 57),Z3277⟩,⟨⟨(R u91 Z548 91),(R Z4562 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1551,Z6560,Z1551,Z1551⟩,Z2687,Z3563⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4929,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u37 Z1880 37),(R (R (R Z7108 u24 24) u71 71) u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2923 57),Z3854⟩,⟨⟨(R u21 Z1103 21),Z5432,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z2311 101),(R (R Z7649 u24 24) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3144 121),(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4440,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1455 21),(R (R Z6248 u24 24) u88 88),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2573,Z3303⟩,⟨⟨(R Z643 u5 5),(R Z4608 u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1596 91),(R (R (R Z6820 u24 24) u68 68) u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2738 101),Z3635⟩,⟨⟨Z922,Z5115,Z922,Z922⟩,⟨(R u37 Z1974 37),(R (R Z7332 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2946,Z3884⟩,⟨⟨Z1167,Z5735,Z1167,Z1167⟩,⟨(R Z2353 u38 38),(R (R Z7680 u24 24) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3193,Z4226⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4484,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1507,(R (R Z6458 u24 24) u88 88),Z1507,Z1507⟩,Z2592,Z3351⟩,⟨⟨(R u74 Z704 74),(R Z4658 u120 120),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6928 u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2786,Z3742⟩,⟨⟨(R u91 Z970 91),(R Z5187 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u74 Z2152 74),Z7385,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2978 121),(R Z4084 u36 36)⟩,⟨⟨Z1329,(R (R Z5779 u36 36) u120 120),Z1329,Z1329⟩,⟨Z2392,Z7740,Z2392,Z2392⟩,Z3209,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4332 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1389 91),Z5872,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u44 Z2447 44),Z3265⟩,⟨⟨(R u74 Z504 74),Z4532,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1539,(R (R Z6492 u24 24) u88 88),Z1539,Z1539⟩,Z2656,Z3449⟩,⟨⟨(R u80 Z810 80),(R Z4710 u120 120),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1788 u36 36),(R Z7008 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2856 u103 103) u120 120),Z3817⟩,⟨⟨(R u21 Z1049 21),Z5390,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u44 Z2235 44),(R (R Z7633 u24 24) u88 88),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3102 u108 108),Z4146⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4382 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1421 91),(R Z6064 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2529 121),Z3281⟩,⟨⟨Z560,(R Z4572 u36 36),Z560,Z560⟩,⟨(R u27 Z1559 27),Z6598,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2694 u120 120),Z3572⟩,⟨⟨(R u65 Z866 65),Z5026,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z7114 u24 24) u71 71) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2932 121),Z3861⟩,⟨⟨Z1114,Z5569,Z1114,Z1114⟩,⟨(R u101 Z2320 101),(R (R Z7655 u24 24) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3172,Z4184⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4454 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1494 u85 85),(R (R Z6355 u24 24) u88 88),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2579,(R Z3312 u120 120)⟩,⟨⟨Z668,Z4616,Z668,Z668⟩,⟨(R Z1628 u24 24),(R (R (R Z6826 u24 24) u68 68) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2760,Z3642⟩,⟨⟨Z928,Z5136,Z928,Z928⟩,⟨(R u121 Z2093 121),(R (R Z7338 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2950 57),Z3903⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z5748 u120 120),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2368,(R (R Z7684 u24 24) u88 88),Z2368,Z2368⟩,Z3197,Z4242⟩⟩,⟨⟨⟨Z320,Z4492,Z320,Z320⟩,⟨Z1512,(R (R Z6471 u24 24) u88 88),Z1512,Z1512⟩,Z2616,Z3372⟩,⟨⟨(R u80 Z713 80),Z4666,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6949 u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2802 u102 102) u120 120),Z3749⟩,⟨⟨(R u91 Z979 91),Z5322,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u74 Z2163 74),(R (R Z7501 u24 24) u88 88),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2982 121),Z4094⟩,⟨⟨(R u74 Z1347 74),Z5789,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2406,Z7758,Z2406,Z2406⟩,Z3232,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4346,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1393 91),(R Z5973 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u80 Z2465 80),Z3269⟩,⟨⟨(R u74 Z509 74),Z4542,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1543,Z6536,Z1543,Z1543⟩,Z2665,Z3496⟩,⟨⟨(R u80 Z815 80),(R Z4720 u120 120),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1813 u103 103),(R Z7030 u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2861,Z3824⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5403,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7639 u24 24) u88 88),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z3112 57),Z4154⟩⟩,⟨⟨⟨Z35,(R Z4408 u120 120),Z35,Z35⟩,⟨(R u91 Z1425 91),(R (R (R Z6124 u24 24) u71 71) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2554,Z3285⟩,⟨⟨Z619,(R Z4582 u36 36),Z619,Z619⟩,⟨(R u27 Z1571 27),Z6678,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2699 u120 120),Z3613⟩,⟨⟨Z898,(R Z5078 u36 36),Z898,Z898⟩,⟨(R u101 Z1902 101),(R Z7118 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2938 121),Z3868⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z5591,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2336,(R (R Z7659 u24 24) u88 88),Z2336,Z2336⟩,Z3178,Z4192⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4464,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1499 u85 85),Z6364,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2584,(R Z3316 u120 120)⟩,⟨⟨Z679,Z4632,Z679,Z679⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z6844 u68 68),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,Z2768,Z3649⟩,⟨⟨Z933,Z5146,Z933,Z933⟩,⟨(R u121 Z2109 121),(R (R Z7342 u24 24) u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2954 57),Z4050⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z5752,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2377 u102 102),Z7688,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3201,Z4252⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4502,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1516,(R (R Z6477 u24 24) u88 88),Z1516,Z1516⟩,Z2632,Z3378⟩,⟨⟨Z737,(R Z4678 u120 120),Z737,Z737⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z6972 u24 24) u70 70) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2806,Z3764⟩,⟨⟨Z989,Z5367,Z989,Z989⟩,⟨Z2207,(R (R Z7507 u24 24) u88 88),Z2207,Z2207⟩,(R u57 (R u27 Z3014 27) 57),Z4104⟩,⟨⟨(R u27 Z1368 27),(R Z5847 u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2420,Z7786,Z2420,Z2420⟩,Z3240,(R Z4300 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4356 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z1397 27),(R Z5985 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u104 Z2475 104),Z3273⟩,⟨⟨(R u27 Z518 27),Z4550,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1547,Z6552,Z1547,Z1547⟩,Z2677,Z3519⟩,⟨⟨(R u80 Z819 80),Z4728,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1847,(R Z7063 u71 71),Z1847,Z1847⟩,(R (R Z2883 u24 24) u40 40),Z3830⟩,⟨⟨Z1095,Z5409,Z1095,Z1095⟩,⟨(R u37 Z2291 37),(R (R Z7643 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3137 121),Z4162⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4422,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1429 91),(R Z6168 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2563,Z3296⟩,⟨⟨Z634,Z4594,Z634,Z634⟩,⟨(R u91 Z1586 91),(R (R (R Z6767 u24 24) u68 68) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3619⟩,⟨⟨Z908,Z5089,Z908,Z908⟩,⟨(R u37 Z1970 37),(R Z7135 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2942 121),Z3879⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5656,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2345,(R (R Z7676 u24 24) u88 88),Z2345,Z2345⟩,Z3186,Z4206⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4474 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1503,(R (R Z6452 u24 24) u88 88),Z1503,Z1503⟩,Z2588,Z3322⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4648,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R u80 Z1648 80),(R (R (R (R Z6889 u24 24) u70 70) u71 71) u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R Z2777 u38 38),Z3665⟩,⟨⟨(R u27 Z941 27),(R Z5174 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2128 44),Z7356,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2974 121),Z4074⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z5771 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,Z7696,Z2382,Z2382⟩,Z3205,Z4268⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z4512,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1527,(R (R Z6482 u24 24) u88 88),Z1527,Z1527⟩,Z2644,Z3385⟩,⟨⟨(R u80 Z751 80),Z4686,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1753,(R (R (R Z6978 u24 24) u70 70) u88 88),Z1753,Z1753⟩,Z2819,Z3783⟩,⟨⟨Z1030,(R Z5377 u36 36),Z1030,Z1030⟩,⟨(R Z2221 u108 108),(R (R Z7511 u24 24) u88 88),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4114⟩,⟨⟨(R u91 Z1380 91),Z5851,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2429 u103 103),Z3252,Z4312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4324,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1385 91),(R Z5869 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u44 Z2436 44),Z3262⟩,⟨⟨(R u74 Z499 74),Z4526,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1534,(R (R Z6489 u24 24) u88 88),Z1534,Z1534⟩,Z2651,Z3443⟩,⟨⟨(R Z776 u71 71),Z4700,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1763 u102 102),(R Z6988 u70 70),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2850,Z3810⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5382,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u44 Z2229 44),Z7525,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R Z3099 u108 108),Z4140⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4368,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1402 27),(R (R (R Z6054 u24 24) u70 70) u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2516 121),Z3278⟩,⟨⟨(R u91 Z554 91),(R Z4564 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1552,Z6562,Z1552,Z1552⟩,Z2688,Z3564⟩,⟨⟨(R u80 Z826 80),Z4934,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 Z1882 37),(R (R (R Z7109 u24 24) u71 71) u88 88),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 Z2929 57),Z3858⟩,⟨⟨(R u21 Z1104 21),Z5443,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z2313 101),(R (R Z7650 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3149 121),Z4178⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4444,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1470,Z6257,Z1470,Z1470⟩,Z2574,Z3306⟩,⟨⟨(R Z644 u5 5),Z4610,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1597 91),(R (R (R Z6823 u24 24) u68 68) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2740 101),Z3637⟩,⟨⟨Z924,Z5116,Z924,Z924⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z7333 u24 24) u88 88),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,(R u57 Z2947 57),Z3886⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z5736,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R Z2354 u38 38),(R (R Z7681 u24 24) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3194,Z4228⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4486,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1508,(R (R Z6460 u24 24) u88 88),Z1508,Z1508⟩,Z2593,Z3352⟩,⟨⟨Z707,(R Z4660 u120 120),Z707,Z707⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6931 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2788,Z3743⟩,⟨⟨(R u91 Z971 91),(R Z5269 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2160,Z7387,Z2160,Z2160⟩,(R u121 Z2979 121),Z4086⟩,⟨⟨(R Z1330 u10 10),(R Z5780 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2401,Z7754,Z2401,Z2401⟩,Z3210,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4336,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1390 91),(R Z5874 u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2459 u16 16) u40 40),Z3266⟩,⟨⟨(R u74 Z506 74),Z4536,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1540,Z6494,Z1540,Z1540⟩,Z2658,Z3488⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4712 u120 120),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1799,(R Z7022 u70 70),Z1799,Z1799⟩,(R (R Z2857 u103 103) u120 120),Z3820⟩,⟨⟨(R u21 Z1051 21),Z5394,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u44 Z2236 44),(R (R Z7634 u24 24) u88 88),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R Z3103 u108 108),Z4148⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4384 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1422 91),(R Z6098 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2537,Z3282⟩,⟨⟨Z565,(R (R Z4576 u36 36) u120 120),Z565,Z565⟩,⟨(R u27 Z1560 27),Z6661,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2695 u120 120),Z3575⟩,⟨⟨Z883,Z5029,Z883,Z883⟩,⟨(R u101 Z1898 101),(R (R (R Z7115 u24 24) u71 71) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2933 121),Z3862⟩,⟨⟨Z1115,Z5570,Z1115,Z1115⟩,⟨(R u101 Z2322 101),(R (R Z7656 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3173,Z4186⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4456 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1495 u85 85),(R (R Z6356 u24 24) u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2580,Z3313⟩,⟨⟨Z669,Z4622,Z669,Z669⟩,⟨(R Z1629 u16 16),(R (R (R Z6827 u24 24) u68 68) u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2762,Z3644⟩,⟨⟨Z930,Z5141,Z930,Z930⟩,⟨(R u121 Z2096 121),(R (R Z7339 u24 24) u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2951 57),Z3907⟩,⟨⟨Z1254,(R Z5749 u120 120),Z1254,Z1254⟩,⟨Z2371,(R (R Z7685 u24 24) u88 88),Z2371,Z2371⟩,Z3198,Z4244⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4496,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1513,(R (R Z6472 u24 24) u88 88),Z1513,Z1513⟩,Z2621,Z3373⟩,⟨⟨(R u74 Z716 74),Z4668,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6955 u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2803 u102 102) u120 120),Z3754⟩,⟨⟨(R u91 Z980 91),(R Z5323 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2164 u108 108),(R (R Z7502 u24 24) u88 88),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z2998,Z4096⟩,⟨⟨(R u74 Z1350 74),Z5793,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2411,Z7759,Z2411,Z2411⟩,Z3233,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4348,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1394,(R (R (R Z5981 u24 24) u68 68) u88 88),Z1394,Z1394⟩,(R u104 Z2469 104),Z3270⟩,⟨⟨(R u74 Z510 74),Z4544,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1544,Z6545,Z1544,Z1544⟩,(R Z2673 u36 36),Z3508⟩,⟨⟨(R u80 Z816 80),Z4722,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R Z1814 u103 103),(R Z7031 u70 70),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2864,Z3827⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5404 u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2276,(R (R Z7640 u24 24) u88 88),Z2276,Z2276⟩,(R u57 Z3118 57),Z4156⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4412,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1426 91),(R Z6134 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2557,Z3291⟩,⟨⟨Z621,(R Z4584 u36 36),Z621,Z621⟩,⟨(R u91 Z1580 91),Z6696,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2700,Z3614⟩,⟨⟨Z901,Z5083,Z901,Z901⟩,⟨(R u101 Z1903 101),(R Z7132 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2939 121),Z3874⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z5601,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨Z2339,(R (R Z7673 u24 24) u88 88),Z2339,Z2339⟩,Z3179,Z4194⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4468,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1500,Z6365,Z1500,Z1500⟩,Z2585,Z3317⟩,⟨⟨Z680,(R Z4636 u120 120),Z680,Z680⟩,⟨(R u80 Z1635 80),(R Z6845 u68 68),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2771,Z3651⟩,⟨⟨Z934,(R (R Z5153 u36 36) u120 120),Z934,Z934⟩,⟨Z2112,Z7343,Z2112,Z2112⟩,(R u57 Z2955 57),Z4052⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5757 u36 36) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2379 u102 102),Z7691,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3202,Z4254⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4504,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1517,(R (R Z6478 u24 24) u88 88),Z1517,Z1517⟩,Z2639,Z3380⟩,⟨⟨Z738,(R Z4680 u120 120),Z738,Z738⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6973 u24 24) u70 70) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2811,Z3775⟩,⟨⟨Z1005,(R Z5374 u36 36),Z1005,Z1005⟩,⟨(R Z2217 u108 108),(R (R Z7508 u24 24) u88 88),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4108 u120 120)⟩,⟨⟨(R u27 Z1377 27),(R Z5848 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2421,Z7833,Z2421,Z2421⟩,Z3245,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4358,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z1398 27),(R Z5990 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u104 (R u80 Z2476 80) 104),Z3274⟩,⟨⟨(R u27 Z522 27),Z4552,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1548,Z6554,Z1548,Z1548⟩,Z2681,Z3521⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4730,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u104 Z1850 104),(R (R (R Z7083 u24 24) u71 71) u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R (R Z2884 u24 24) u40 40),Z3832⟩,⟨⟨(R u21 Z1100 21),(R Z5412 u120 120),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z2304 101),(R (R Z7646 u24 24) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3138 121),Z4164⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4424,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1430 91),Z6237,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2568,Z3297⟩,⟨⟨(R Z639 u5 5),Z4596,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1590 91),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2729 101),Z3620⟩,⟨⟨Z914,Z5090,Z914,Z914⟩,⟨(R u37 Z1971 37),(R Z7136 u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2943 121),Z3880⟩,⟨⟨Z1148,Z5691,Z1148,Z1148⟩,⟨Z2348,(R (R Z7677 u24 24) u88 88),Z2348,Z2348⟩,Z3187,Z4210⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4476 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1504,(R (R Z6454 u24 24) u88 88),Z1504,Z1504⟩,Z2589,Z3326⟩,⟨⟨(R u80 Z700 80),Z4650,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u80 Z1651 80),(R (R (R Z6920 u24 24) u70 70) u88 88),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R Z2778 u38 38),Z3666⟩,⟨⟨(R u27 Z945 27),Z5175,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2131 44),Z7357,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z2975 121),Z4078⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z5773 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2388,Z7719,Z2388,Z2388⟩,Z3206,Z4272⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z4514 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1528,(R (R Z6484 u24 24) u88 88),Z1528,Z1528⟩,Z2646,Z3386⟩,⟨⟨(R u80 Z753 80),Z4688,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1754,(R (R (R Z6979 u24 24) u70 70) u88 88),Z1754,Z1754⟩,Z2821,Z3784⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R (R Z5378 u36 36) u120 120),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2222,Z7512,Z2222,Z2222⟩,Z3052,Z4116⟩,⟨⟨(R u91 Z1381 91),(R Z5853 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2430 u103 103),Z3257,Z4314⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23341 ok23341)
