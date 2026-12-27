import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s23757 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 1026913081534218280) (lf 1138823) (lf 1138823)) (node (lf 1581225) (lf 8191020978444014092300) (lf 1581225) (lf 1581225)) (node (lf 122610245099679) (lf 130857722298476) (lf 122610245099679) (lf 122610245099679)) (lf 70927023841401)) (node (node (lf 117110136348821) (lf 1062947927477813256) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064504349) (lf 7305577264003856629774) (lf 33539064504349) (lf 33539064504349)) (lf 131407143297191) (lf 3440961)) (node (node (lf 121506572230797) (lf 13289021510) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023044231) (lf 7305649324896429572116) (lf 127008023044231) (lf 127008023044231)) (lf 110621361578709332567638062) (lf 83572212760600)) (node (node (lf 15503581351) (lf 8781343808202534502408) (lf 15503581351) (lf 15503581351)) (node (lf 121510330785941) (lf 8117414159328276348964) (lf 121510330785941) (lf 121510330785941)) (lf 141303956283577) (lf 6862963498122637312024))) (node (node (node (lf 10134610055) (lf 7084387492795500675124) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 6936714439023520940044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 141302345490653) (lf 116061638510497148122693696)) (node (node (lf 1253401) (lf 1044933529236733964) (lf 1253401) (lf 1253401)) (node (lf 103916399665325) (lf 7674584203072756809742) (lf 103916399665325) (lf 103916399665325)) (lf 66528037642281) (lf 3342673)) (node (node (lf 6375596047) (lf 1062971569863491678) (lf 6375596047) (lf 6375596047)) (node (lf 876623) (lf 8781541973183208931348) (lf 876623) (lf 876623)) (lf 62129856913489) (lf 1144000076588236828)) (node (node (lf 15637881001) (lf 8560136001704948105224) (lf 15637881001) (lf 15637881001)) (node (lf 6376104027) (lf 8191345250811324891172) (lf 6376104027) (lf 6376104027)) (lf 16846119099) (lf 8264916049926136627228))) (node (node (node (lf 1155085) (lf 126457259884646) (lf 1155085) (lf 1155085)) (node (lf 2023615) (lf 108861046964236) (lf 2023615) (lf 2023615)) (lf 64328745951333) (lf 3383707)) (node (node (lf 1270064576834273307) (lf 1112518859862933518) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 9298023808193998979228) (lf 8191291195521168441358) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1007723) (lf 3309929)) (node (node (lf 6509813789) (lf 6051171642093026263048) (lf 6509813789) (lf 6509813789)) (node (lf 7449731143) (lf 7305649328194964455450) (lf 7449731143) (lf 7449731143)) (lf 2056403) (lf 1144008872681259052)) (node (node (lf 7315365933) (lf 8191345235418162102280) (lf 7315365933) (lf 7315365933)) (node (lf 1810525) (lf 8560280145480326545468) (lf 1810525) (lf 1810525)) (lf 141304224719069) (lf 1008916278163537948))) (node (node (node (lf 1712269) (lf 806221308240166920) (lf 1712269) (lf 1712269)) (node (lf 9150449853405299277976) (lf 8191345237617185357836) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15638241445) (lf 3277083)) (node (node (lf 51129237069845) (lf 846775146571595802) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953559225) (lf 8781695092272004923406) (lf 12953559225) (lf 12953559225)) (lf 139104127639781) (lf 3473785)) (node (node (lf 125905424130211) (lf 81372987424776) (lf 125905424130211) (lf 125905424130211)) (node (lf 184724396580942) (lf 8191291202118238208026) (lf 184724396580942) (lf 184724396580942)) (lf 16980549813) (lf 136352864755832)) (node (node (lf 1062952877763625100) (lf 5682236762817187397644) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1135030266232520916) (lf 120960238452816) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023726687) (lf 1144000075715706908)))) (node (node (node (node (lf 1335435) (lf 1116985074618597416) (lf 1335435) (lf 1335435)) (node (lf 1532083) (lf 9445399575458545303564) (lf 1532083) (lf 1532083)) (node (lf 9371954918371161129118) (lf 8707863122861712195676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023808609)) (node (node (lf 954862087519248530) (lf 1112470481216372748) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 68723570860061) (lf 8559955861018387841038) (lf 68723570860061) (lf 68723570860061)) (lf 9076870068535266164902) (lf 3227975)) (node (node (lf 121508719730837) (lf 13960110160) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575462789254) (lf 8191093040436098662420) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 140203773452463) (lf 774704907143184412)) (node (node (lf 10920940896786378424328) (lf 7674584199774221926408) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 134705007206549) (lf 8191246171619522560036) (lf 134705007206549) (lf 134705007206549)) (lf 1121531563521933496) (lf 864774698855563288))) (node (node (node (lf 13356032135) (lf 9298023806540972556346) (lf 13356032135) (lf 13356032135)) (node (lf 466983) (lf 8117306059743079727116) (lf 466983) (lf 466983)) (lf 140752589668572) (lf 141304358772929)) (node (node (lf 101715094446217) (lf 806229005224329230) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557138605) (lf 8707601871202370748430) (lf 106115557138605) (lf 106115557138605)) (lf 128108608659625) (lf 3195229)) (node (node (lf 122606218076303) (lf 5239505895649074839560) (lf 122606218076303) (lf 122606218076303)) (node (lf 1925327) (lf 122055723565076) (lf 1925327) (lf 1925327)) (lf 70926084186193) (lf 864777999202385950)) (node (node (lf 3959808045) (lf 8117459179931387346952) (lf 3959808045) (lf 3959808045)) (node (lf 6376087579) (lf 8781650068370359042084) (lf 6376087579) (lf 6376087579)) (lf 70926889492541) (lf 9297933718055750565916))) (node (node (node (lf 1171471) (lf 1117015860944175200) (lf 1171471) (lf 1171471)) (node (lf 4362543129) (lf 9445624755439914237964) (lf 4362543129) (lf 4362543129)) (lf 13134604255219359170596) (lf 3195149)) (node (node (lf 102815008776339) (lf 806234503185203220) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114341567) (lf 127552879132686) (lf 17114341567) (lf 17114341567)) (lf 16040943843) (lf 3309933)) (node (node (lf 4362313753) (lf 78074452492296) (lf 4362313753) (lf 4362313753)) (node (lf 7449731087) (lf 8191093043734633545754) (lf 7449731087) (lf 7449731087)) (lf 1728691) (lf 1008908580441292858)) (node (node (lf 59926403915789) (lf 9445723832432693313544) (lf 59926403915789) (lf 59926403915789)) (node (lf 12839492374438441861204) (lf 8781695117560772362300) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224522429) (lf 8412724189696705167388))) (node (node (node (lf 10403094675) (lf 1112470480947937288) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393243) (lf 8560289126291302236172) (lf 138001394393243) (lf 138001394393243)) (lf 16443547813) (lf 3277089)) (node (node (lf 1946329101) (lf 1062947928685772826) (lf 1946329101) (lf 1946329101)) (node (lf 15369674953) (lf 6051225691885624573972) (lf 15369674953) (lf 15369674953)) (lf 138554371817644) (lf 3416479)) (node (node (lf 99517413531813) (lf 8707529810309797806088) (lf 99517413531813) (lf 99517413531813)) (node (lf 15101206729) (lf 129752707727386) (lf 15101206729) (lf 15101206729)) (lf 991351) (lf 1117015862219309152)) (node (node (lf 11745419407) (lf 7674485122781442850828) (lf 11745419407) (lf 11745419407)) (node (lf 1826911) (lf 130855843250256) (lf 1826911) (lf 1826911)) (lf 141304358985919) (lf 1008893185466564638)))) (node (node (node (node (lf 172041) (lf 8264952087519248678956) (lf 172041) (lf 172041)) (node (lf 33538661720085) (lf 7674539165976971395084) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510338141) (lf 9445777921807710224476) (lf 6510338141) (lf 6510338141)) (lf 70926889590897)) (node (node (lf 10671562903) (lf 9395658764) (lf 10671562903) (lf 10671562903)) (node (lf 35738221912093) (lf 6936669404126758780942) (lf 35738221912093) (lf 35738221912093)) (lf 66527500755045) (lf 3195211)) (node (node (lf 990895282651873428) (lf 14899634270) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13490512009) (lf 103364025614356) (lf 13490512009) (lf 13490512009)) (lf 1076488969238724782) (lf 864776899690758172)) (node (node (lf 15637749927) (lf 8560027915313891016712) (lf 15637749927) (lf 15637749927)) (node (lf 12618104422856248672278) (lf 8191291207615796346916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114833147) (lf 900812294920142876))) (node (node (node (lf 13490004103) (lf 1116998268758130752) (lf 13490004103) (lf 13490004103)) (node (lf 1515687) (lf 8781388846397831544844) (lf 1515687) (lf 1515687)) (lf 15504023779) (lf 141303956119745)) (node (node (lf 101165338624136) (lf 1112492471583473678) (lf 101165338624136) (lf 101165338624136)) (node (lf 103915996946589) (lf 8117414147233648443406) (lf 103915996946589) (lf 103915996946589)) (lf 1117020816129425576) (lf 3162463)) (node (node (lf 855771350710796430) (lf 76974940848136) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1925259) (lf 140747421515796) (lf 1925259) (lf 1925259)) (lf 2023669) (lf 1134993976845107230)) (node (node (lf 1342130966965370924) (lf 114358336749576) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16846135515) (lf 8560181066288524214332) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658288700) (lf 8264952078723155656732))) (node (node (node (lf 1216014783430770703) (lf 1035953266137808996) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622761) (lf 8707800028486463782924) (lf 12416622761) (lf 12416622761)) (lf 15906676963) (lf 3162383)) (node (node (lf 8043618171440365453450) (lf 12013699092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 8191345238716696985614) (lf 17114325167) (lf 17114325167)) (lf 68727060930667) (lf 3441009)) (node (node (lf 1297089471254331416) (lf 8707502788712033533960) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 14966972615) (lf 8117414153830718210074) (lf 14966972615) (lf 14966972615)) (lf 8389566565) (lf 1144016569262653498)) (node (node (lf 15906218149) (lf 9445732839631948070920) (lf 15906218149) (lf 15906218149)) (node (lf 12839492374438441811996) (lf 129755660517446) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139104127525053) (lf 9298167905236374257692))) (node (node (node (lf 7748434236364146507923) (lf 1112479277041090568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126003273486450842) (lf 8707908114877520871436) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 61029942616135) (lf 3162411)) (node (node (lf 6241361933) (lf 16577232932) (lf 6241361933) (lf 6241361933)) (node (lf 1867988) (lf 84672327663636) (lf 1867988) (lf 1867988)) (lf 69826572574827) (lf 3309953)) (node (node (lf 1026915284316102818) (lf 6936669400828223897608) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14698586323) (lf 8707854079378573721626) (lf 14698586323) (lf 14698586323)) (lf 2040055) (lf 139647305891952)) (node (node (lf 16040452239) (lf 8559928838321111941132) (lf 16040452239) (lf 16040452239)) (node (lf 105785658228184424395685918) (lf 129757136912476) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 140204578824415) (lf 810740299420041256)))) (node (node (node (node (lf 303125) (lf 9297996777246626889772) (lf 303125) (lf 303125)) (node (lf 103915996881045) (lf 8559982881516640485388) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321745) (lf 8781713150650979549278) (lf 6510321745) (lf 6510321745)) (lf 70926621089857)) (node (node (lf 10671546503) (lf 990890333708189708) (lf 10671546503) (lf 10671546503)) (node (lf 68723570745373) (lf 8559982882616152113166) (lf 68723570745373) (lf 68723570745373)) (lf 66527500754985) (lf 3211601)) (node (node (lf 2080595983) (lf 17181335680) (lf 2080595983) (lf 2080595983)) (node (lf 14027399305) (lf 8781496937186935144468) (lf 14027399305) (lf 14027399305)) (lf 62129856946281) (lf 1026906486276390940)) (node (node (lf 101716168319113) (lf 7674692286165279014920) (lf 101716168319113) (lf 101716168319113)) (node (lf 1108007568553951382) (lf 127554355527716) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816747) (lf 9150341751067296202780))) (node (node (node (lf 900812294652502150) (lf 9372081002112122585152) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466535) (lf 8117414146134136815628) (lf 1466535) (lf 1466535)) (lf 15504007331) (lf 1157564758855778496)) (node (node (lf 50031738724379) (lf 16577052686) (lf 50031738724379) (lf 50031738724379)) (node (lf 7084401006900703232156) (lf 8560181040999756775438) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1925227) (lf 3342687)) (node (node (lf 999903581552427150) (lf 8707493781512778776584) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 6376005711) (lf 8781695095570539806740) (lf 6376005711) (lf 6376005711)) (lf 2007219) (lf 1008900883859898412)) (node (node (lf 4094009381) (lf 127552476479496) (lf 4094009381) (lf 4094009381)) (node (lf 14967070875) (lf 127555966140476) (lf 14967070875) (lf 14967070875)) (lf 139105067180253) (lf 9150422815860589019164))) (node (node (node (lf 1171597) (lf 1135043453861691504) (lf 1171597) (lf 1171597)) (node (lf 16711688377) (lf 127552744914956) (lf 16711688377) (lf 16711688377)) (lf 15906709733) (lf 3293455)) (node (node (lf 1946378253) (lf 1071955127537877012) (lf 1946378253) (lf 1946378253)) (node (lf 8657575997) (lf 8560289127390813863950) (lf 8657575997) (lf 8657575997)) (lf 13429788193594314408036) (lf 3506547)) (node (node (lf 15235063971) (lf 6051198663690790535176) (lf 15235063971) (lf 15235063971)) (node (lf 14966972559) (lf 8560181047596826542106) (lf 14966972559) (lf 14966972559)) (lf 16712114389) (lf 1135012668542779456)) (node (node (lf 103915460010125) (lf 8781713103371979554824) (lf 103915460010125) (lf 103915460010125)) (node (lf 139103322218709) (lf 8707908146763358076998) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513899808129212) (lf 1035913683719208988))) (node (node (node (lf 117110136283283) (lf 12013600776) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738222026797) (lf 9445795892225754628108) (lf 35738222026797) (lf 35738222026797)) (lf 131407277777095) (lf 3424567)) (node (node (lf 86322065875085) (lf 1062947929356861476) (lf 86322065875085) (lf 86322065875085)) (node (lf 179227241070663) (lf 8707556838504631844884) (lf 179227241070663) (lf 179227241070663)) (lf 69826438324271) (lf 837753102903230488)) (node (node (lf 1368103) (lf 8117261021547782684680) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 8781713113267584204826) (lf 14698569875) (lf 14698569875)) (lf 2039929) (lf 7084252369413516525592)) (node (node (lf 1433769) (lf 6936642381429482881036) (lf 1433769) (lf 1433769)) (node (lf 123710025162911) (lf 129757271130206) (lf 123710025162911) (lf 123710025162911)) (lf 9445881521099734106302) (lf 1035937876733116456))))) (node (node (node (node (node (lf 1204359) (lf 9150611973642008690728) (lf 1204359) (lf 1204359)) (node (lf 105564794618024) (lf 8559955859918876213260) (lf 105564794618024) (lf 105564794618024)) (node (lf 140202699579551) (lf 140753327095916) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841393)) (node (node (lf 810733705035423890) (lf 1112518859460280328) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 68723570860085) (lf 7674512145478718750734) (lf 68723570860085) (lf 68723570860085)) (lf 9076870068535266394310) (lf 3522881)) (node (node (lf 121508719730843) (lf 16577511494) (lf 121508719730843) (lf 121508719730843)) (node (lf 1035945575865450695) (lf 7674584206371291693076) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 140203773485287) (lf 1134990678310223896)) (node (node (lf 8486285992611741450374) (lf 9445426594857286320136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916693) (lf 8191201135623248773156) (lf 14295916693) (lf 14295916693)) (lf 141303956185273) (lf 774702706307989528))) (node (node (node (lf 11208351879) (lf 9297996781644673400884) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 7305649320498383061004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 141302345490641) (lf 141304359002337)) (node (node (lf 1677893641) (lf 1112516660705427468) (lf 1677893641) (lf 1677893641)) (node (lf 103916399665309) (lf 90169483231246) (lf 103916399665309) (lf 103916399665309)) (lf 13282160193960349040680) (lf 3408215)) (node (node (lf 52228882915343) (lf 1112518865231642718) (lf 52228882915343) (lf 52228882915343)) (node (lf 876635) (lf 114359142055956) (lf 876635) (lf 876635)) (lf 70926084202577) (lf 774706006654812190)) (node (node (lf 15637749897) (lf 8707709954294892953608) (lf 15637749897) (lf 15637749897)) (node (lf 6241869907) (lf 8707854084876131860516) (lf 6241869907) (lf 6241869907)) (lf 9372081034554964132026) (lf 8412490002516081475612))) (node (node (node (lf 147337511141389) (lf 1117019164847833190) (lf 147337511141389) (lf 147337511141389)) (node (lf 1368215) (lf 8117459182130410602508) (lf 1368215) (lf 1368215)) (lf 59930430971941) (lf 3260681)) (node (node (lf 1270064576834289691) (lf 1071955127135223822) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4362592315) (lf 9445669792535699652622) (lf 4362592315) (lf 4362592315)) (lf 16040960235) (lf 3178861)) (node (node (lf 4362330137) (lf 6936615357632695353352) (lf 4362330137) (lf 4362330137)) (node (lf 5302181903) (lf 7674584209669826576410) (lf 5302181903) (lf 5302181903)) (lf 2056371) (lf 837765197531136046)) (node (node (lf 7315234829) (lf 8560280116893024223240) (lf 7315234829) (lf 7315234829)) (node (lf 68725987057749) (lf 8707854098070271393852) (lf 68725987057749) (lf 68725987057749)) (lf 141304224719037) (lf 1026930676673052700))) (node (node (node (lf 1712265) (lf 1112466082901360648) (lf 1712265) (lf 1712265)) (node (lf 1531963) (lf 8560280119092047478796) (lf 1531963) (lf 1531963)) (lf 16443613413) (lf 3293467)) (node (node (lf 33537051025421) (lf 1112492472388780058) (lf 33537051025421) (lf 33537051025421)) (node (lf 17248559293) (lf 9445777878926756741134) (lf 17248559293) (lf 17248559293)) (lf 139104127590573) (lf 3187075)) (node (node (lf 99517413499043) (lf 8117233999950018412552) (lf 99517413499043) (lf 99517413499043)) (node (lf 184725470322766) (lf 120956614574106) (lf 184725470322766) (lf 184725470322766)) (lf 16443547861) (lf 1135023663659057236)) (node (node (lf 1433647) (lf 6051171644292049518604) (lf 1433647) (lf 1433647)) (node (lf 1008927827197329564) (lf 122059750096976) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 115457138711704186634616894) (lf 9298275991627431346204)))) (node (node (node (node (lf 1335443) (lf 1134999473396514856) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 6051225687487578062860) (lf 1466531) (lf 1466531)) (node (lf 9371950412022486253726) (lf 8781650099156684619868) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023808577)) (node (node (lf 2080579607) (lf 806229005090111500) (lf 2080579607) (lf 2080579607)) (node (lf 35738221977645) (lf 8707529813608332689422) (lf 35738221977645) (lf 35738221977645)) (lf 9076870067985174806694) (lf 3293511)) (node (node (lf 121508719730829) (lf 16577593424) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575865442438) (lf 8707601874500905631764) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 140203773255855) (lf 783712106397941788)) (node (node (lf 11342766245) (lf 90169080578056) (lf 11342766245) (lf 11342766245)) (node (lf 16443416725) (lf 8707755005684329529380) (lf 16443416725) (lf 16443416725)) (lf 8389615707) (lf 6862900449926877265948))) (node (node (node (lf 7305658333200028598407) (lf 1008911877164236864) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123072213014) (lf 8191093036038052151308) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140752589668560) (lf 141304224751841)) (node (node (lf 84122707067016) (lf 1112473779885522958) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115557138589) (lf 8781388847497343172622) (lf 106115557138589) (lf 106115557138589)) (lf 136904835915977) (lf 3277149)) (node (node (lf 122608365592731) (lf 5682227753418909384712) (lf 122608365592731) (lf 122608365592731)) (node (lf 1695883) (lf 127553281785876) (lf 1695883) (lf 1695883)) (lf 70926084153425) (lf 109961767116830)) (node (node (lf 7181131821) (lf 8191246156226359771144) (lf 7181131821) (lf 7181131821)) (node (lf 104576584825608357357961242) (lf 8781713118765142343716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70926889361469) (lf 8264925057125391384604))) (node (node (node (lf 148437157003279) (lf 1135030259722092640) (lf 148437157003279) (lf 148437157003279)) (node (lf 8120639529) (lf 114358605185036) (lf 8120639529) (lf 8120639529)) (lf 130307766132963) (lf 3260685)) (node (node (lf 6862900449933387776138) (lf 846775146168942612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 129751902421006) (lf 12819325103) (lf 12819325103)) (lf 16846282987) (lf 3342701)) (node (node (lf 6510092317) (lf 8117206978352254140424) (lf 6510092317) (lf 6510092317)) (node (lf 14027448519) (lf 8707601877799440515098) (lf 14027448519) (lf 14027448519)) (lf 9224480056518695862450) (lf 102263910432826)) (node (node (lf 59927477723149) (lf 8560289124092278980616) (lf 59927477723149) (lf 59927477723149)) (node (lf 12839366271999406669852) (lf 114362497499206) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104664527069) (lf 8486511165991677591580))) (node (node (node (lf 14161191059) (lf 806229004821676040) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221082) (lf 8707863078881247084556) (lf 855787295844221082) (lf 855787295844221082)) (lf 9003074085041039229092) (lf 3326241)) (node (node (lf 4093878293) (lf 1112518860668239898) (lf 4093878293) (lf 4093878293)) (node (lf 1736904) (lf 6936669407425293664276) (lf 1736904) (lf 1736904)) (lf 1135037413930598572) (lf 3359103)) (node (node (lf 125906229469349) (lf 8781316786604770230280) (lf 125906229469349) (lf 125906229469349)) (node (lf 123159329751240) (lf 130852219371546) (lf 123159329751240) (lf 123159329751240)) (lf 1040503) (lf 1144037459983581280)) (node (node (lf 16040452263) (lf 78074720927756) (lf 16040452263) (lf 16040452263)) (node (lf 53332690001951) (lf 8191345275000580702288) (lf 53332690001951) (lf 53332690001951)) (lf 141304358887647) (lf 8264916056523206393896)))) (node (node (node (node (lf 303113) (lf 810742498443296812) (lf 303113) (lf 303113)) (node (lf 103916265447589) (lf 84671790792716) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510338129) (lf 8781713149551467921500) (lf 6510338129) (lf 6510338129)) (lf 70926889590849)) (node (node (lf 10268893319) (lf 12013633548) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311917) (lf 7674539167076483022862) (lf 68723839311917) (lf 68723839311917)) (lf 57731273498665) (lf 3260747)) (node (node (lf 990895282651873420) (lf 15570722920) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128107132035271) (lf 8117414150532183326740) (lf 128107132035271) (lf 128107132035271)) (lf 1144045712696787118) (lf 109961632899100)) (node (node (lf 12416524453) (lf 8707601867903835865096) (lf 12416524453) (lf 12416524453)) (node (lf 122609976631495) (lf 9445669804630327558180) (lf 122609976631495) (lf 122609976631495)) (lf 16980599019) (lf 8412471988117571960860))) (node (node (node (lf 92919001325703) (lf 1135012667536048192) (lf 92919001325703) (lf 92919001325703)) (node (lf 1515671) (lf 9445471633052583362572) (lf 1515671) (lf 1515671)) (lf 15772459235) (lf 1157564759124410592)) (node (node (lf 1269787) (lf 891811142040076302) (lf 1269787) (lf 1269787)) (node (lf 139100905971885) (lf 8560136005003482988558) (lf 139100905971885) (lf 139100905971885)) (lf 1049465172316979368) (lf 3211615)) (node (node (lf 999886538786652302) (lf 8117197971152999383048) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128657491869834) (lf 8707854076080038838292) (lf 128657491869834) (lf 128657491869834)) (lf 2056437) (lf 837761898996252712)) (node (node (lf 163834346553388) (lf 8191291192222633558024) (lf 163834346553388) (lf 163834346553388)) (node (lf 14832853147) (lf 114361826410556) (lf 14832853147) (lf 14832853147)) (lf 141304224768237) (lf 9297969746852769595420))) (node (node (node (lf 11745353871) (lf 9150621013826612281444) (lf 11745353871) (lf 11745353871)) (node (lf 12416622745) (lf 9445669791436188024844) (lf 12416622745) (lf 12416622745)) (lf 130307497681061) (lf 3211535)) (node (node (lf 8043618172539877081226) (lf 990890334245060628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 8560280120191559106574) (lf 17114325151) (lf 17114325151)) (lf 62129722712109) (lf 3482023)) (node (node (lf 1297089473536049180) (lf 8781289765007005958152) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 16040714439) (lf 8560136011600552755226) (lf 16040714439) (lf 16040714439)) (lf 7852564565) (lf 1008911878976176192)) (node (node (lf 12684992653) (lf 8707908112678497615880) (lf 12684992653) (lf 12684992653)) (node (lf 123709890978005) (lf 130855172161606) (lf 123709890978005) (lf 123709890978005)) (lf 9445872513900345131228) (lf 9371954881531346681884))) (node (node (node (lf 1220629) (lf 1112492471180820488) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 8781695091172493295628) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 61029808365639) (lf 3195179)) (node (node (lf 6241624093) (lf 990890335318802468) (lf 6241624093) (lf 6241624093)) (node (lf 1630279) (lf 8117261028144852451348) (lf 1630279) (lf 1630279)) (lf 62129856929839) (lf 702645114081869848)) (node (node (lf 1026919682362613922) (lf 7305604282303086018568) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14295916691) (lf 8707863086577828479002) (lf 14295916691) (lf 14295916691)) (lf 2089207) (lf 1135043454868357240)) (node (node (lf 131404458745999) (lf 8707502790911056789516) (lf 131404458745999) (lf 131404458745999)) (node (lf 123710025195735) (lf 130856648556636) (lf 123710025195735) (lf 123710025195735)) (lf 140204578693311) (lf 837761897184313384)))) (node (node (node (node (lf 10134560903) (lf 9298023798844391161900) (lf 10134560903) (lf 10134560903)) (node (lf 134702859460773) (lf 8707556834106585333772) (lf 134702859460773) (lf 134702859460773)) (node (lf 8657838173) (lf 9445795937305731367006) (lf 8657838173) (lf 8657838173)) (lf 70926620958785)) (node (node (lf 14429708439) (lf 999876089398845452) (lf 14429708439) (lf 14429708439)) (node (lf 95509714830349899516968988) (lf 8707556835206096961550) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 66528037642341) (lf 3244369)) (node (node (lf 6375596059) (lf 999920075568562268) (lf 6375596059) (lf 6375596059)) (node (lf 15638012041) (lf 108861583835156) (lf 15638012041) (lf 15638012041)) (lf 70926084202605) (lf 85771236016156)) (node (node (lf 128105521160357) (lf 103363220307976) (lf 128105521160357) (lf 128105521160357)) (node (lf 1108003719927611542) (lf 129753378816036) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114816731) (lf 6641602571436743295004))) (node (node (node (lf 1155211) (lf 123158725001312) (lf 1155211) (lf 1155211)) (node (lf 1466519) (lf 8191201122429109239820) (lf 1466519) (lf 1466519)) (lf 15772442787) (lf 1157563659344150720)) (node (node (lf 1270046982769180699) (lf 990890333842407438) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9298023808194401697964) (lf 8707754993589701623822) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7449976939) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 8781280757807751200776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7449747535) (lf 8781713109969049321492) (lf 7449747535) (lf 7449747535)) (lf 2056439) (lf 94567329038380)) (node (node (lf 3020201997) (lf 129751499767816) (lf 3020201997) (lf 3020201997)) (node (lf 14698569883) (lf 129754989428796) (lf 14698569883) (lf 14698569883)) (lf 139105067180221) (lf 9297996768450533867548))) (node (node (node (lf 1171593) (lf 1144050653250650224) (lf 1171593) (lf 1171593)) (node (lf 12416524441) (lf 129751768203276) (lf 12416524441) (lf 12416524441)) (lf 130307766132901) (lf 3326223)) (node (node (lf 4093878299) (lf 1112519959777230868) (lf 4093878299) (lf 4093878299)) (node (lf 11806492703664705601592) (lf 8707863079980758712334) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 13429734148749317144620) (lf 3252619)) (node (node (lf 1017911383462019235) (lf 6936642379230459625480) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 16040714383) (lf 8707755000186771390490) (lf 16040714383) (lf 16040714383)) (lf 16712114357) (lf 1144019867797536832)) (node (node (lf 130304812884133) (lf 9445795890026731372552) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709890928797) (lf 8781695123058330501190) (lf 123709890928797) (lf 123709890928797)) (lf 9335178535360133824700) (lf 9150620974244193681436))) (node (node (node (lf 99516339658901) (lf 16577003528) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738222026781) (lf 5682263785514463297550) (lf 35738222026781) (lf 35738222026781)) (lf 131407277777063) (lf 3309885)) (node (node (lf 103914386186389) (lf 12617932860) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468229559387799623) (lf 8781343814799604269076) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 69826438291503) (lf 864774700667502616)) (node (node (lf 15503532199) (lf 8191047997842755108872) (lf 15503532199) (lf 15503532199)) (node (lf 981902380739747986) (lf 9445795899922336022554) (lf 981902380739747986) (lf 981902380739747986)) (lf 113643749955258445950943288) (lf 8264843990133075312664)) (node (node (lf 1581231) (lf 7674512144379207122956) (lf 1581231) (lf 1581231)) (node (lf 123710025097375) (lf 129757942218856) (lf 123710025097375) (lf 123710025097375)) (lf 9445881521099733975230) (lf 109962437984296))))) (node (node (node (node (node (lf 1335431) (lf 1035920280788975656) (lf 1335431) (lf 1335431)) (node (lf 483379) (lf 8707529812508821061644) (lf 483379) (lf 483379)) (node (lf 9371954918371161194702) (lf 140753461313646) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023841345)) (node (node (lf 954848893111279762) (lf 806222408020246540) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 33539064438813) (lf 81373390077966) (lf 33539064438813) (lf 33539064438813)) (lf 9076870068535266394278) (lf 3162439)) (node (node (lf 103914386137229) (lf 1112516664597741638) (lf 103914386137229) (lf 103914386137229)) (node (lf 963883583378350214) (lf 90169885884436) (lf 963883583378350214) (lf 963883583378350214)) (lf 131407411994799) (lf 711654512359882780)) (node (node (lf 57727112224777) (lf 6936714436824497684488) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443482325) (lf 8707709969688055742500) (lf 16443482325) (lf 16443482325)) (lf 1153058410315284712) (lf 810731503327019032))) (node (node (node (lf 13355835527) (lf 9298023803242437673012) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 7674584201973245181964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 141302345474257) (lf 141304359002305)) (node (node (lf 3825410057) (lf 1112518859728715788) (lf 3825410057) (lf 3825410057)) (node (lf 139100906021045) (lf 8117306060842591354894) (lf 139100906021045) (lf 139100906021045)) (lf 136904835916005) (lf 3490139)) (node (node (lf 87421577519247) (lf 1062977062656868403) (lf 87421577519247) (lf 87421577519247)) (node (lf 181426532859982) (lf 8191291198819703324692) (lf 181426532859982) (lf 181426532859982)) (lf 70926084186217) (lf 783713205909569566)) (node (node (lf 128105521160329) (lf 8781496930589865377800) (lf 128105521160329) (lf 128105521160329)) (node (lf 8255152219) (lf 8781641061171104284708) (lf 8255152219) (lf 8255152219)) (lf 2072701) (lf 8486276978811053899804))) (node (node (node (lf 11611119757) (lf 136352864600176) (lf 11611119757) (lf 11611119757)) (node (lf 2023575) (lf 8560181039900245147660) (lf 2023575) (lf 2023575)) (lf 13134604257418583777378) (lf 3326217)) (node (node (lf 87421711769747) (lf 806229005626982420) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575611) (lf 120955809267726) (lf 12953575611) (lf 12953575611)) (lf 15906726115) (lf 3195245)) (node (node (lf 6509813785) (lf 7305550239107557474312) (lf 6509813785) (lf 6509813785)) (node (lf 7449862223) (lf 90170288537626) (lf 7449862223) (lf 7449862223)) (lf 1859795) (lf 1135002772938129454)) (node (node (lf 33538124849165) (lf 8707854069482969071624) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332555767837) (lf 8781641074365243818044) (lf 53332555767837) (lf 53332555767837)) (lf 141304224653533) (lf 109961632677916))) (node (node (node (lf 114358739894408) (lf 806222407751811080) (lf 114358739894408) (lf 114358739894408)) (node (lf 4094124059) (lf 8707854071681992327180) (lf 4094124059) (lf 4094124059)) (lf 134706081079461) (lf 3178785)) (node (node (lf 51129237069837) (lf 12013748250) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248559289) (lf 8781713106670514438158) (lf 17248559289) (lf 17248559289)) (lf 138554371817700) (lf 3219847)) (node (node (lf 125905692565667) (lf 8191020976244990836744) (lf 125905692565667) (lf 125905692565667)) (node (lf 1513271053890756686) (lf 122056126218266) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443547829) (lf 1135024763170685014)) (node (node (lf 3154436111) (lf 6936615359831718608908) (lf 3154436111) (lf 3154436111)) (node (lf 1135030266232520860) (lf 127557308317776) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304358985967) (lf 9372080982320913285148)))) (node (node (node (node (lf 89070240874630) (lf 6862999537914772619308) (lf 89070240874630) (lf 89070240874630)) (node (lf 1466515) (lf 6936669403027247153164) (lf 1466515) (lf 1466515)) (node (lf 1843297) (lf 8707908158857985982556) (lf 1843297) (lf 1843297)) (lf 70927023743073)) (node (node (lf 5838675991) (lf 806234502648332300) (lf 5838675991) (lf 5838675991)) (node (lf 35738221977629) (lf 8781316789903305113614) (lf 35738221977629) (lf 35738221977629)) (lf 1908841) (lf 3342663)) (node (node (lf 846763051944411276) (lf 14765416540) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14027399367) (lf 8781388850795878055956) (lf 14027399367) (lf 14027399367)) (lf 1144045712696983758) (lf 810733704162213916)) (node (node (lf 92919941079177) (lf 8117306057544056471560) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098999269653364884) (lf 114360215797796) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389615675) (lf 8264852999531353325596))) (node (node (node (lf 1122313) (lf 9150593972437638709312) (lf 1122313) (lf 1122313)) (node (lf 1515699) (lf 8560027917512914272268) (lf 1515699) (lf 1515699)) (lf 140752589652176) (lf 141304224751809)) (node (node (lf 101165338640532) (lf 806234502782550030) (lf 101165338640532) (lf 101165338640532)) (node (lf 139101174472885) (lf 7305757407988951777294) (lf 139101174472885) (lf 139101174472885)) (lf 136904835899561) (lf 3293533)) (node (node (lf 122606218043535) (lf 6936606350433440595976) (lf 122606218043535) (lf 122606218043535)) (node (lf 1925339) (lf 129752305074196) (lf 1925339) (lf 1925339)) (lf 13577380161132323242088) (lf 1008893187278503966)) (node (node (lf 163831125229612) (lf 8560181037701221892104) (lf 163831125229612) (lf 163831125229612)) (node (lf 14967087323) (lf 9445795905419894161444) (lf 14967087323) (lf 14967087323)) (lf 68727329366109) (lf 6862999529118679597084))) (node (node (node (lf 148439304486927) (lf 1144037459111051360) (lf 148439304486927) (lf 148439304486927)) (node (lf 8120639513) (lf 8117504218126684389388) (lf 8120639513) (lf 8120639513)) (lf 15638241507) (lf 3293453)) (node (node (lf 8043492070650799079562) (lf 1112492471986126868) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 130851414065166) (lf 12819325087) (lf 12819325087)) (lf 1126030764565946594) (lf 3285391)) (node (node (lf 6510092313) (lf 8190993954647226564616) (lf 6510092313) (lf 6510092313)) (node (lf 14966989007) (lf 8781388854094412939290) (lf 14966989007) (lf 14966989007)) (lf 8389599349) (lf 1116994971498381370)) (node (node (lf 12684992677) (lf 8707863076682223829000) (lf 12684992677) (lf 12684992677)) (node (lf 12839492374438441861148) (lf 120959567364166) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664527037) (lf 1008892085954936860))) (node (node (node (lf 10403111059) (lf 1112473779482869768) (lf 10403111059) (lf 10403111059)) (node (lf 1126004373065261234) (lf 8781650055176219508748) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1892455) (lf 3408169)) (node (node (lf 6241361941) (lf 846775147242684452) (lf 6241361941) (lf 6241361941)) (node (lf 1867976) (lf 7305604288900155785236) (lf 1867976) (lf 1867976)) (lf 138554371768492) (lf 3383707)) (node (node (lf 125906229502117) (lf 9445399573259522048008) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107619411) (lf 140747824168986) (lf 6107619411) (lf 6107619411)) (lf 974951) (lf 136348770959472)) (node (node (lf 12819226767) (lf 8117206980551277395980) (lf 12819226767) (lf 12819226767)) (node (lf 105784551419033653416149022) (lf 122060555403356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358887615) (lf 774711502401011752)))) (node (node (node (node (lf 172045) (lf 9297969755648862617644) (lf 172045) (lf 172045)) (node (lf 103916265447573) (lf 8117261023746805940236) (lf 103916265447573) (lf 103916265447573)) (node (lf 8657838175) (lf 8707908159957497610334) (lf 8657838175) (lf 8657838175)) (lf 70926889525313)) (node (node (lf 14429659287) (lf 9396215820) (lf 14429659287) (lf 14429659287)) (node (lf 33538661785629) (lf 84671925010446) (lf 33538661785629) (lf 33538661785629)) (lf 66528037642343) (lf 3342667)) (node (node (lf 990895282651824268) (lf 15839158380) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 128106595147913) (lf 8560136008302017871892) (lf 128106595147913) (lf 128106595147913)) (lf 1144045712428351662) (lf 954848892238331932)) (node (node (lf 11342749833) (lf 8781388844198808289288) (lf 11342749833) (lf 11342749833)) (node (lf 118211661586583) (lf 120957285662756) (lf 118211661586583) (lf 118211661586583)) (lf 16980599003) (lf 8486258964412544385052))) (node (node (node (lf 13490135177) (lf 9298276011418640646208) (lf 13490135177) (lf 13490135177)) (node (lf 2023609) (lf 7305757406889440149516) (lf 2023609) (lf 2023609)) (lf 15369789603) (lf 1157564759124410560)) (node (node (lf 32437673631771) (lf 1112497969141694478) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100905971869) (lf 108861181181966) (lf 139100905971869) (lf 139100905971869)) (lf 1117020816129196200) (lf 3277151)) (node (node (lf 999903581552459926) (lf 8190984947447971807240) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1695823) (lf 8707863083279293595668) (lf 1695823) (lf 1695823)) (lf 2007267) (lf 837764098019508268)) (node (node (lf 163834346553390) (lf 120955406614536) (lf 163834346553390) (lf 163834346553390)) (node (lf 14967070931) (lf 120958896275516) (lf 14967070931) (lf 14967070931)) (lf 141304224768221) (lf 7084387479601361141788))) (node (node (node (lf 13892837519) (lf 1117018059967430756) (lf 13892837519) (lf 13892837519)) (node (lf 16711622837) (lf 120955675049996) (lf 16711622837) (lf 16711622837)) (lf 15369789605) (lf 3244303)) (node (node (lf 1286173) (lf 1062947928283119636) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8707854072781503954958) (lf 1581121) (lf 1581121)) (lf 68726792478765) (lf 3359091)) (node (node (lf 1297089473536032792) (lf 9445372551661757775880) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 13893165199) (lf 8781496940485470027802) (lf 13893165199) (lf 13893165199)) (lf 16980582645) (lf 105562445316160)) (node (node (lf 15906349229) (lf 8781695088973470040072) (lf 15906349229) (lf 15906349229)) (node (lf 139103053766869) (lf 140750776959046) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345131196) (lf 1026906484464451612))) (node (node (node (lf 117108257235091) (lf 891811141637423112) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 9445777877827245113356) (lf 1548349) (lf 1548349)) (lf 131407277777123) (lf 3309867)) (node (node (lf 51131384569877) (lf 1112510065246175268) (lf 51131384569877) (lf 51131384569877)) (node (lf 1468229559387799623) (lf 8191048004439824875540) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 62129856897071) (lf 711652313336627224)) (node (node (lf 1026919682631049378) (lf 7674539163777948139528) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14698602707) (lf 8707908122574102265882) (lf 14698602707) (lf 14698602707)) (lf 2023655) (lf 1144050654123114616)) (node (node (lf 1071961176664227982) (lf 8781289767206029213708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123710025195679) (lf 140752253354076) (lf 123710025195679) (lf 123710025195679)) (lf 140203773386943) (lf 864783494948585512)))) (node (node (node (node (lf 11208302727) (lf 8412724198492798189612) (lf 11208302727) (lf 11208302727)) (node (lf 134702859460757) (lf 8781343810401557757964) (lf 134702859460757) (lf 134702859460757)) (node (lf 8657838161) (lf 9445795942803289505896) (lf 8657838161) (lf 8657838161)) (lf 70926084087873)) (node (node (lf 14429642887) (lf 999897532962947084) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187765) (lf 6936714440123032567822) (lf 106115557187765) (lf 106115557187765)) (lf 62129454227497) (lf 3260753)) (node (node (lf 2080563215) (lf 1112516666074136668) (lf 2080563215) (lf 2080563215)) (node (lf 1044949476249747592) (lf 8560181044298291658772) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856946257) (lf 1116978478823964700)) (node (node (lf 128104447385737) (lf 8117414143935113560072) (lf 128104447385737) (lf 128104447385737)) (node (lf 1108007568553853078) (lf 130852890460196) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114816699) (lf 6862963500321660567580))) (node (node (node (lf 1171595) (lf 125357748256868) (lf 1171595) (lf 1171595)) (node (lf 1564839) (lf 8560136003903971360780) (lf 1564839) (lf 1564839)) (lf 1053968771944571042) (lf 3318163)) (node (node (lf 1270064574955225115) (lf 1112510063769780238) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 9298023808194401632412) (lf 8781541969884674048014) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 893035) (lf 3375461)) (node (node (lf 2080612377) (lf 5460875831733246869512) (lf 2080612377) (lf 2080612377)) (node (lf 5436465167) (lf 9445795896623801139220) (lf 5436465167) (lf 5436465167)) (lf 2023651) (lf 1116987274916986924)) (node (node (lf 7315234853) (lf 130851011411976) (lf 7315234853) (lf 7315234853)) (node (lf 16846119067) (lf 130854501072956) (lf 16846119067) (lf 16846119067)) (lf 139105067049149) (lf 8265006121918684200988))) (node (node (node (lf 1712271) (lf 1144052852273938544) (lf 1712271) (lf 1712271)) (node (lf 16711622825) (lf 130851279847436) (lf 16711622825) (lf 16711622825)) (lf 16443580645) (lf 3162395)) (node (node (lf 6241361947) (lf 806234503587856410) (lf 6241361947) (lf 6241361947)) (node (lf 12953575613) (lf 8781650056275731136526) (lf 12953575613) (lf 12953575613)) (lf 13429788193594314407980) (lf 3408249)) (node (node (lf 1351717) (lf 7305577260705321746440) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 114359544709146) (lf 1712209) (lf 1712209)) (lf 16980549861) (lf 126457260105830)) (node (node (lf 130303739076749) (lf 9445804897225986129928) (lf 130303739076749) (lf 130303739076749)) (node (lf 139103322218653) (lf 8781713137456840015942) (lf 139103322218653) (lf 139103322218653)) (lf 9445872510601273245884) (lf 1116978477548830748))) (node (node (node (lf 117108525703317) (lf 990890333439754248) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723839311931) (lf 6051198666989325418510) (lf 68723839311931) (lf 68723839311931)) (lf 128108608413863) (lf 3350935)) (node (node (lf 121506572230805) (lf 16577429564) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023060679) (lf 9445426601454356086804) (lf 127008023060679) (lf 127008023060679)) (lf 110621361578709332567834702) (lf 109961364463640)) (node (node (lf 11745419427) (lf 8559982879317617229832) (lf 11745419427) (lf 11745419427)) (node (lf 1744981) (lf 7305757420083579682852) (lf 1744981) (lf 1744981)) (lf 13872528070710259515448) (lf 702645112269930520)) (node (node (lf 1417385) (lf 81373255860236) (lf 1417385) (lf 1417385)) (node (lf 140202833862815) (lf 130857453863016) (lf 140202833862815) (lf 140202833862815)) (lf 9408965512754617893054) (lf 1117002670025932840))))) (node (node (node (node (node (lf 1204363) (lf 9150620980841263448104) (lf 1204363) (lf 1204363)) (node (lf 1482931) (lf 8781316788803793485836) (lf 1482931) (lf 1482931)) (node (lf 8265145767599913156766) (lf 8560289170271767347292) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023808625)) (node (node (lf 954862087250813074) (lf 806225706555179020) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 68723570860077) (lf 8117234003248553295886) (lf 68723570860077) (lf 68723570860077)) (lf 9076843046387410583718) (lf 3211591)) (node (node (lf 121506572181645) (lf 1112518863621029958) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177416278150) (lf 8117306064141126238228) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 140203773485231) (lf 756690508633669660)) (node (node (lf 10920940888539839889416) (lf 7305649318299359805448) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14832803989) (lf 108862657576996) (lf 14832803989) (lf 14832803989)) (lf 1153058410315284664) (lf 8265006119719660945432))) (node (node (node (lf 13355901063) (lf 1035937877538422836) (lf 13355901063) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 90169349013516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709958095056) (lf 141304358969537)) (node (node (lf 84122774184073) (lf 806225706689396750) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100906021037) (lf 8191093037137563779086) (lf 139100906021037) (lf 139100906021037)) (lf 128108608659657) (lf 3178845)) (node (node (lf 105014032031887) (lf 1062977063395098728) (lf 105014032031887) (lf 105014032031887)) (node (lf 1794255) (lf 120956211920916) (lf 1794255) (lf 1794255)) (lf 62129722695761) (lf 837756401438113822)) (node (node (lf 8560118005452542083208) (lf 108860778528776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6241869851) (lf 8707863092075386617892) (lf 6241869851) (lf 6241869851)) (lf 70926889492573) (lf 9150359765465805717532))) (node (node (node (lf 94568470126730) (lf 139651399532656) (lf 94568470126730) (lf 94568470126730)) (node (lf 9076653869361316282518) (lf 8707754992490189996044) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 107598678076773038304280612) (lf 3178765)) (node (node (lf 102814874558611) (lf 1112473780288176148) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575583) (lf 122055320911886) (lf 12953575583) (lf 12953575583)) (lf 16846266603) (lf 3260781)) (node (node (lf 6510092319) (lf 7674485120582419595272) (lf 6510092319) (lf 6510092319)) (node (lf 6375989263) (lf 8117306067439661121562) (lf 6375989263) (lf 6375989263)) (lf 1859763) (lf 864793392365174842)) (node (node (lf 59927477723173) (lf 8781641045777941495816) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725987057693) (lf 8707908141265799938108) (lf 68725987057693) (lf 68725987057693)) (lf 141304224653501) (lf 1117002669220626460))) (node (node (node (lf 10134659219) (lf 1112467182413004808) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559963) (lf 8781641047976964751372) (lf 105016045559963) (lf 105016045559963)) (lf 15906676901) (lf 3211553)) (node (node (lf 51131384569883) (lf 990890334647713818) (lf 51131384569883) (lf 51131384569883)) (node (lf 1153027620231151800) (lf 9445804900524521013262) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 130307833233580) (lf 3391869)) (node (node (lf 125906229436579) (lf 8559955857719852957704) (lf 125906229436579) (lf 125906229436579)) (node (lf 184725470445649) (lf 127553684439066) (lf 184725470445649) (lf 184725470445649)) (lf 16443416757) (lf 123154631360608)) (node (node (lf 7449468943) (lf 7305550241306580729868) (lf 7449468943) (lf 7449468943)) (node (lf 1135028616763703452) (lf 129756331606096) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304358985951) (lf 6862963501421172195358)))) (node (node (node (node (lf 106505) (lf 7084360466799689891884) (lf 106505) (lf 106505)) (node (lf 1482805) (lf 7305604284502109274124) (lf 1482805) (lf 1482805)) (node (lf 53332690051153) (lf 8781695135152958406748) (lf 53332690051153) (lf 53332690051153)) (lf 70927023743041)) (node (node (lf 10268893331) (lf 1112479277309526028) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311925) (lf 6051225688587089690638) (lf 68723839311925) (lf 68723839311925)) (lf 62129454243941) (lf 3162443)) (node (node (lf 990878240020267148) (lf 16577691740) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638012103) (lf 9445471637450629873684) (lf 15638012103) (lf 15638012103)) (lf 1144045712696983726) (lf 837755301926486044)) (node (node (lf 11342766217) (lf 8191093033839028895752) (lf 11342766217) (lf 11342766217)) (node (lf 1761367) (lf 8117504231320823922724) (lf 1761367) (lf 1761367)) (lf 8523833403) (lf 6346436651858344083484))) (node (node (node (lf 145138219417609) (lf 9371954901322555981888) (lf 145138219417609) (lf 145138219417609)) (node (lf 1564857) (lf 8707601870102859120652) (lf 1564857) (lf 1564857)) (lf 6913040483) (lf 141304224555201)) (node (node (lf 101165338640520) (lf 1112479277443743758) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472861) (lf 103363622961166) (lf 139101174472861) (lf 139101174472861)) (lf 128108474212521) (lf 3342685)) (node (node (lf 122608365592719) (lf 7674476113383164837896) (lf 122608365592719) (lf 122608365592719)) (node (lf 1794187) (lf 130851816718356) (lf 1794187) (lf 1794187)) (lf 111830139851395718072385586) (lf 86870747643934)) (node (node (lf 163834346455084) (lf 9445624753240890982408) (lf 163834346455084) (lf 163834346455084)) (node (lf 14832853203) (lf 108864268189756) (lf 14832853203) (lf 14832853203)) (lf 68726792364093) (lf 7084360458003596869660))) (node (node (node (lf 148439304617999) (lf 9372063005305799114848) (lf 148439304617999) (lf 148439304617999)) (node (lf 12953526453) (lf 8191291194421656813580) (lf 12953526453) (lf 12953526453)) (lf 128108474425509) (lf 3326221)) (node (node (lf 8043618172539944263818) (lf 891811142442729492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325179) (lf 140747018862606) (lf 17114325179) (lf 17114325179)) (lf 1941613) (lf 3309935)) (node (node (lf 1297071879068287000) (lf 8559928836122088685576) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 16040730831) (lf 103364428267546) (lf 16040730831) (lf 16040730831)) (lf 8121131109) (lf 1135009370007896122)) (node (node (lf 11611185293) (lf 8781650052977196253192) (lf 11611185293) (lf 11611185293)) (node (lf 12839492372788973043740) (lf 127556637229126) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664395965) (lf 9150593952646429409308))) (node (node (node (lf 14161240211) (lf 806234502379896840) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 9445732841830971326476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 57731273482311) (lf 3457321)) (node (node (lf 4093878285) (lf 12013830180) (lf 4093878285) (lf 4093878285)) (node (lf 15302557896) (lf 7674539170375017906196) (lf 15302557896) (lf 15302557896)) (lf 1957999) (lf 3539327)) (node (node (lf 810742502202319010) (lf 6051225685288554807304) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14430150867) (lf 8560280126788628873242) (lf 14430150867) (lf 14430150867)) (lf 974935) (lf 138547794247792)) (node (node (lf 16040583343) (lf 8190993956846249820172) (lf 16040583343) (lf 16040583343)) (node (lf 105785658228184424664121374) (lf 127558113624156) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358756543) (lf 9297933724652820332584)))) (node (node (node (node (lf 303117) (lf 7084387488397454164012) (lf 303117) (lf 303117)) (node (lf 101716973625493) (lf 8191048000041778364428) (lf 101716973625493) (lf 101716973625493)) (node (lf 70925010313297) (lf 8781695136252470034526) (lf 70925010313297) (lf 70925010313297)) (lf 70926621089889)) (node (node (lf 14429642899) (lf 16577036300) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 8191048001141289992206) (lf 68723570810925) (lf 68723570810925)) (lf 62129454243881) (lf 3178833)) (node (node (lf 1302559) (lf 16577822828) (lf 1302559) (lf 1302559)) (node (lf 15638077641) (lf 8707709960891962720276) (lf 15638077641) (lf 15638077641)) (lf 9372022478413690945710) (lf 1008892087766876188)) (node (node (lf 15637749925) (lf 7305757404690416893960) (lf 15637749925) (lf 15637749925)) (node (lf 122609976533143) (lf 122056797306916) (lf 122609976533143) (lf 122609976533143)) (lf 16980598971) (lf 756690506821730332))) (node (node (node (lf 13490266249) (lf 9372062987713613070400) (lf 13490266249) (lf 13490266249)) (node (lf 1564851) (lf 103363488743436) (lf 1564851) (lf 1564851)) (lf 15772475619) (lf 1157564759124213952)) (node (node (lf 50029859676187) (lf 12013649934) (lf 50029859676187) (lf 50029859676187)) (node (lf 139100905906333) (lf 8191246159524894654478) (lf 139100905906333) (lf 139100905906333)) (lf 1117020815994978472) (lf 3318163)) (node (node (lf 999903581552459918) (lf 8559919828922833928200) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5436465223) (lf 8707908119275567382548) (lf 5436465223) (lf 5436465223)) (lf 2007251) (lf 864785695783780396)) (node (node (lf 1417261) (lf 122054918258696) (lf 1417261) (lf 1417261)) (node (lf 16846151899) (lf 122058407919676) (lf 16846151899) (lf 16846151899)) (lf 141304224768189) (lf 8264979100320919928860))) (node (node (node (lf 7600842271574514024582) (lf 1117019159479058534) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953526425) (lf 122055186694156) (lf 12953526425) (lf 12953526425)) (lf 134706081112293) (lf 3260687)) (node (node (lf 1946378261) (lf 1112518860265586708) (lf 1946378261) (lf 1946378261)) (node (lf 4362575929) (lf 8781641049076476379150) (lf 4362575929) (lf 4362575929)) (lf 68727060930605) (lf 3391859)) (node (node (lf 11208532131) (lf 5682263782215928414216) (lf 11208532131) (lf 11208532131)) (node (lf 16040845519) (lf 108861986488346) (lf 16040845519) (lf 16040845519)) (lf 16712114405) (lf 1116998270033264704)) (node (node (lf 15906218125) (lf 9445777875628221857800) (lf 15906218125) (lf 15906218125)) (node (lf 121510733455517) (lf 8707863110767084290118) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345000124) (lf 9150611967044938924060))) (node (node (node (lf 117108525670547) (lf 1112497968739041288) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738222026805) (lf 8781713105571002810380) (lf 35738222026805) (lf 35738222026805)) (lf 128108608643271) (lf 3326251)) (node (node (lf 51131384569869) (lf 999897534573559844) (lf 51131384569869) (lf 51131384569869)) (node (lf 179226167328839) (lf 8559982885914686996500) (lf 179226167328839) (lf 179226167328839)) (lf 69826572574767) (lf 774702708119928856)) (node (node (lf 1026919682631073957) (lf 84671522357256) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14430134419) (lf 8781695098869074690074) (lf 14430134419) (lf 14430134419)) (lf 2023639) (lf 1144052853146370172)) (node (node (lf 1433773) (lf 5682263784414951669772) (lf 1433773) (lf 1433773)) (node (lf 140202833862871) (lf 127558247841886) (lf 140202833862871) (lf 140202833862871)) (lf 9445881521099734106334) (lf 1026930677478359080)))) (node (node (node (node (lf 13355786375) (lf 9150593961442522431532) (lf 13355786375) (lf 13355786375)) (node (lf 134702322458773) (lf 9445426597056309575692) (lf 134702322458773) (lf 134702322458773)) (lf 123710025212113) (lf 116061638510497148659695712)) (node (node (lf 7895918115861830975622) (lf 1044912086343639052) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472891) (lf 7305649321597894688782) (lf 139101174472891) (lf 139101174472891)) (lf 66527500738601) (lf 3293521)) (node (node (lf 4228112399) (lf 1112518865097424988) (lf 4228112399) (lf 4228112399)) (node (lf 745551) (lf 8707754996888236507156) (lf 745551) (lf 745551)) (lf 70926084202601) (lf 1134992877333479452)) (node (node (lf 12416524425) (lf 8191201120230085984264) (lf 12416524425) (lf 12416524425)) (node (lf 1794139) (lf 140748495257636) (lf 1794139) (lf 1794139)) (lf 16846250171) (lf 7084324429206577840156))) (node (node (node (lf 1269899) (lf 1117018065336205412) (lf 1269899) (lf 1269899)) (node (lf 1564823) (lf 8781496932788888633356) (lf 1564823) (lf 1564823)) (lf 1876069) (lf 3547567)) (node (node (lf 10404369013426501156891) (lf 1112516660839645198) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9298010295745849426076) (lf 114358739402766) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 909419) (lf 3391845)) (node (node (lf 4362330141) (lf 5682236760618164142088) (lf 4362330141) (lf 4362330141)) (node (lf 6375989319) (lf 6936714446720102334490) (lf 6375989319) (lf 6375989319)) (lf 2056419) (lf 1135001673426501676)) (node (node (lf 4094009357) (lf 140746616209416) (lf 4094009357) (lf 4094009357)) (node (lf 9224371956933029675162) (lf 140750105870396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719085) (lf 9298023790048298139676))) (node (node (node (lf 1155209) (lf 9372081032898448162936) (lf 1155209) (lf 1155209)) (node (lf 16711622809) (lf 140746884644876) (lf 16711622809) (lf 16711622809)) (lf 134705812644005) (lf 3195163)) (node (node (lf 33537051025429) (lf 1112479278249050138) (lf 33537051025429) (lf 33537051025429)) (node (lf 17248559295) (lf 8707908115977032499214) (lf 17248559295) (lf 17248559295)) (lf 13429788191944845590572) (lf 3449251)) (node (node (lf 55528894308389) (lf 7674512142180183867400) (lf 55528894308389) (lf 55528894308389)) (node (lf 1513271053890756686) (lf 8117504225823265783834) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980549845) (lf 13422911600)) (node (node (lf 130304812884109) (lf 5460875833932270125068) (lf 130304812884109) (lf 130304812884109)) (node (lf 139103053717661) (lf 9445795924111591833670) (lf 139103053717661) (lf 139103053717661)) (lf 2089087) (lf 1134992876326748188))) (node (node (node (lf 117110136316053) (lf 1112510063367127048) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064504365) (lf 6936642382528994508814) (lf 33539064504365) (lf 33539064504365)) (lf 131407143526599) (lf 3375425)) (node (node (lf 103914386186381) (lf 1112516663926652988) (lf 103914386186381) (lf 103914386186381)) (node (lf 127007083520135) (lf 6936714443421567451156) (lf 127007083520135) (lf 127007083520135)) (lf 110620845065368920025317422) (lf 1008889888743620632)) (node (node (lf 15503515811) (lf 8707556831907562078216) (lf 15503515811) (lf 15503515811)) (node (lf 14832804051) (lf 103365099356196) (lf 14832804051) (lf 14832804051)) (lf 13872496543863466164280) (lf 711652311524687896)) (node (node (lf 1581229) (lf 8117234002149041668108) (lf 1581229) (lf 1581229)) (node (lf 140202699612375) (lf 140753058660456) (lf 140202699612375) (lf 140202699612375)) (lf 2105473) (lf 8486529186987256873000))))))
set_option maxRecDepth 524288 in
private def p23757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc92347c691064919e63478324845719e41154c57807e00f40994c3f8686013a37fc5710dfd17ee1bb85fa984315d462b45858ae2161260fc575187d05ee2ba817a819f00fc06740cb807e032a068c03f01a1034e01f80d2900f00f44034057807a015a2fbc5730bed09ce104827284e3082413845fd8ae617f22fcc5730bf1033601f80cc808f00ec02345898ae21622038c20d00e1088e1038222890f15d424344938aea124a245c5750915120e2ba84828d9b15d461044858aea1212244c5750911056e105815a895b15dc60f43998aee0e621cec57707390976256825c8d6b1b3435a4cfd870a11a41784cfb86a60cca673c3b119cd33e619383e299ef07a40c146cf8d6e1b3a67ac44d08ba152a679c31d05d933c61ad81f10a21007600d801d048d191633e864495ff005400b8afe99df15742ea4ced8b5e0f32675c371077d33a6092824699cf0ebc2a546ad8d5a137a508c0ef142119a633a86628aab18dc2aa86388cbf1b9432f46438c8619a25afc0f301b62d7a672c00b010d338e6718a0d01ba28e2671c0d901e22d42324c6e50c91327601f8c9c84df08241374ce18b3609aa66fc5af09b9337607780db01e62852363c321063e16bc3634cdb8a7e132c243851699b3106c1e64cd786de152a363c6c709b9335607c80690111334e00281709423036c5084cd186363212667c43f09b5190e3668642999b17c42a54ccb879633263548698998f0d9c362c6c50dca1a62661ccc307c133161c2837f1975330e1c28cc186fe32f2638c57718e109b6104826c829f053c32ec65d0dc6199265fc25f048d19ae33e866a992f1b9432f8c96997b0ccc65dc4cb0992152a65cc217048d1b4e1d68ca50da6102265bc5350a7e176a65ac5eb0a2515562aa85da9967157c2a54cb18b2e09b2657c387010932b633886c299570c7c05e464f8cfa193a654c5e50a25329e36686688d531b94354439b8aee0e6a363c6c70d560f32652c3ad0bd610842044ca381e60f32650c46105d9177601f80690bb9327e0778042993b01a41dc80cc993715dc2b9840a993315dc2b984048cc31b343304c9784ca02fa64ac41914a9170e2db85c30a95324e00f8311060d32462d781cb01ee137461180428d5b1b243564c8f841a082c0064c8d98461372645c41917d9322623c830f060d321e0038046834b06940548038990b0e1c1754c8388320d9a364c6b70d913206194832d080d17ee04b839884d715cc2fd422184120a84111822104d6058c63ec0690019317601f8c51841231f23b6c74f0c261d323adcc510eda1d64300875a8edb182c30987768eaf31743ab87730c2a1db234ac695064931fe327867d0d4131f6166826a8b0f15c42c34c6b98d61c3c143870898d70a2414c87348ea70cbc19584090df61012396c6e50d891a8e2b886a28dff097c35146fb807e00f4163809b02611b8637087530e5a1bfa370c6e118d61bea370c14d0dc131ee30086110ee11dd63ba86030ed931e623384ea98ef00fc01e86ed846608bc09846eb8dda1baa63ac3a9024602f2639cc290c8d31c604d836f073531be34486db0ca931b635886e30d2d31ae0a386f48e5b050c0a6872c98cf319c3a04c69807e0a946264c678e6e182c39e476b8e3a181c39047698eda1dd430687688ecf0b44288440388061d9c3b6861b0ea9100e201876b0c2e1d4a3b5c6190c361d9a304c76b0c2e18243b8473b8c221cea09dc2cf027531962b985910bed318e38886190e350abe1ee82ae98c3035c0768a1498bf081c156824f0ac2088a157c03f00760aba62ecc5d0c2618443aa4c5d8ede18643ac4765807e00f41fe8132827700fc104859d04e5023638f86110e35022e046808b0eca04ec3984c5b8aba175a3b5c7670c0e1daa370c1450e51089e1038226858b00fc10482c48da716442ea466f8cde1b4c3704c59840e093c111413781b22baa099c133047e04da09dc2d302751a0e2b085d68c7f18fc34146d596de036453142c5858a09aa09dc03f007a026c09d46418c821b542974c578862121a157c2af0225266613289989877164461d85d288071d5c30e87688277100c09d4c55841215cc2ce854a98a7081c1104225840e0892628c7730eea18143ab4c4f838612f426e418382ae060a2eec3b3019917662ee85330bb13136104859704e11e162bb809506de0e623bec7890f0a0a343be425d8ae2155c12e4c4b8a7e11aa624c20904d5311e2af85da988315c4620485b8aea05fc21c8484816314cc2a0838c815702c411980aa90b320bc4268619109d20c641888590c0a216a360c2e505be091a31ec63d0d81096e12d8c45812a02ba0bdc17b0911097612e8588988702440478407065e0032620c25f0b1130fe0c08431090916162ab85848ce31b8c3384c3d8c961aae36686aa987707542eb4c3983ce013a33ac63d0ce930de2618332986b0ed42a546738dca19ca619c04f184b309433946d787720cca351c5550b0d0e461c8852f0d461ba436b46858dc61a12618c4bd09b530be0518150985b19c437186469857013c32386518dc61942614c6e30cb9309e32f8c258dca194a611c6c90d6e193242bc44309b520261ab851484df0b3c2ce826e900f0d6c02b44938302122a247c48f10ae1274403448f891e124c4044c2182f61212223c48f085e111a60fc095073106460d08191048d) (q (ReplayFast.packedGroup 6 0x1ff424d87f69ce70d3c1b54e7189760cec33c4e6f89a219e2690cd210c8d30ae61580429cdb045c2034cb181ca32c2735cc3d079539a61d083390d1d399e17e85169ccb10340a84e638cb20132730c4bd036516560c08484819f0ee4067417d801a323c0be82468b27164c2ca83329cbf097c0574e5d800a05d272dc315003e1ada72cc33d06c6388c0274e57898613a272ac3ad1ca70d5c1994e51867614841b148098bd62022727cc890a42393634d86d89c97073c0234e498b4a0f82723c4b90b4a13a26edcddb18f539166c080cc9c870cb4273466d83c630fa223c4470d4a19b271dc32d07c52a7654e899a9bc710846914d07820e011a5c1c38b1a0d2cfe0eb84591bc52a7618e8e33175e2ecc71b83371c76004c71e8b811c3a1a5c02c8651153a01346c3811702322e0c59f8e41877238fe07c8c7a9c7b11840cb82f1039e05dc04080469c77310c230801316fd38e608b826d01a538de0088b109c6b31fc70e4e33801e28da6f1c04705e20f7c2764c818bd610b46404d2386ae348a1e4c673097a070c347839f1bc6034205cc6730c9212f40e1868f008602e40d94325864a1aac1e44e319bf238be2b884b09c5b11646214e2b8b8a13b2714c4c7098a0e141bf854a9c4f130c6924e258832046419e8e1f06c1388e32d86a09c4319e434b4e1f9a421a5a70ec41906c1191632286a09c3717141f04da188ce368270cc46719e51aee35d80d28d371a2434d4e1799920f4270ac359080d384e25e872d09b538466aa8cba9c1f0e9c3474e0d886a10c40068309060e0d442fd4e0b88420f92704c3510f09381e23e82469c0b0d441834e03877204e2700c4c30a2537fe32d86949bfb04a464e4055864e015463d4d2d9a5a03026fdc26d0b3e0cca6adc3411ab537e66b384e69bef10c42a54df5876e0ed46e84df382fa056a6f8c4bd0cf137be1a1804c9a2b01a466a8d15008d37b625e868e82ff10c40bf816502b537ae18d8d6e9bd30c746424de786a632f26f2c4bd035d378e13181b29bc303446bf80cc9bbf079c61f4ddd87ca0f8c2af85930a95376e16680d09bb30dbc1c646438c8605426ebc0b10999375609084111b19374e1de83bb1ba31144231854a9a531aa46944dcf9a521abe6c3865b0d5d37366898c25187d372e08c804c9b9311840b94dc782fe10e40ad4dc586223212054c3871886021404485650152314a6e1c55d08d537061a286789b7f094c1114dbd859609b26ddc3811acd36e602b8db7825a04bc1234d29882234a26dac0fd1b6701a40684d75811204946ba4db1866603442cf826c9b5f0eb41f04dad80d60e4c1bd4dab814205420b3c167001936a608d83a90179369e25f81ae8043008401182469b4b0ef41dd8da39a020bc2644c341191133a60938ce89b0701a46c18c7a9b4307440bb4d9f9ace0cca6c1c0d1024e360a6cec6e50815366e1d38119017a197632e81509b330e0c6804d97874e046468f80bc9b2b00140b94d9399761b5a616c4bd038606cc61680429b23102c20385eb0859363e61280509b1b361c0a88ca70cad1b9e07e86e69b17065401c4d898052091a6c3c3471b0d32ae655804c9b0f048402643898b960e241f34d8589861b5e01f86d69b071aec1f34d8187ce03446bfc2cd0d7535f62338d489af7119c6214d7986220e1c6bbc085011202446bac253015d1ade1a986b69ae707740234d71898633ea6abc55b1aad35be22c82ec9adb0d1c09180509ad7020c2b380849ad30d0423882f49acf131c262854a9acb020c042856718a5358e17c81e308da14426b0c1bb1a2712fc6894d5f99ce152c26383329abb12fc33c4d5b897e1a3a6acc5450731351e1a38d469aaf09542c34d5580d60dea6a9c00b02e1354617c8c6f187d1386228846305d2339c1f384e10665353e1dd854a9a9b13946a5c5cb19ce0cca6a4c4c303a2139a6a3c123009935162e284e49a870c446a0c46705d934fe3298649008534f62d284e49a77119c1784d398c7618e469bc5910bf91676167859d0bf934d6218848498730d2461c4d338652139a698cc2d035d34be1b783989a5b19841924d2b8986139a694c3a10795349e22d84e69a4b11642734d238bd61012690c6510099347e33086570099347623c83028947110c25146d786ae1b5a68dc56308d534661be82f09a2f007c0064d15810a15940b6825318a519de33b8694889f05642274d1383ce06ba688c64700850bee1c782fa9a1f0e8434a4d0d86aa00940f180569a17055c0064d09874e02fa683c3830a95341626e8d0386460f32680c45508d2152a67fc557094a10c42354cdb985232c61d380bc995330a4652c3a70181322623882f88d171b3c3454c7b80d20332621c38705e11dd61878c848de30d4c182444f889e11d421e46e986aa009402b46e780d20212372c59d059e09b235bc479060d067e01286b6831f063c0cf82468da70d5c36946e3812202ba36fc09318851b6e29d8cda8db30cdc1b146bf899632a22f1c357196915f663d87748ad315a42be457b8ad215ea2bfc5690afd15ae2b585e28d77082465846b786a6322233ec357194908ae36f822a8cef19f433b465b8cfa196a347c6e50d1d0eae35d83aa8d631ba437346a58dd21afa349c6b70de119ee35b867a8d131b6c34446798dc619e2348c6e30d6114be36c852e87571a941d543258d26) (ReplayFast.packedGroup 6 0x1d042b584038dde18fc16d43c78e6e01ec0a186f6858f0cc415784e9011a3bc401f803b02260f1c12782c5058e100c391811916da10840908b648807182408c8402858f00fc01e8133058e108417344038e5e1cc439384d71d1d0f1e01f803b02260cc415784e900f600f4201842118ae15f430483c70e521cbc39882930e3b135c5dd4609807e06fc5a7457d8dee1c8c0a187368807023401f8bbf16da300c1328c2c855f00fc01d82ae811b00fc01d85ff1aae0234201875718c60abe15a8f06811b17fc6ab824f055e0aac156808d0e390abe2ff82e7059215f43048769055e1dcc3b786070eed1da63b5871a8c1318243b44f0983fe17fc6ab803f0076100c3ab82b318c63c1e1ee81129e0b09442b2816b04493c0e388871b0c32355c38e44038bfe355c2014f018ab63bea77fcc570dc11be63a386f902861c9a77ec03f1dfa3a3c6f281e7177a09945b54efd9cc206cc25f8c0084ab09541114efb84aa1622747c03f1d1e2eea77cc2550ab6314a6b1c3431ac53bce1ec80849de300f4778801715453bc601e8ef31de22aba77bc2b307cd3bd615882a30e693bce01e803f152a038c1328ef3185a2b2a779c03d007e2a5413280e308ce3bcc634870f002a2a1404082f09de7119c19881d109d53bc600a8017150a08645514c6398c61c720b4c331007609440b481e118a615942b084e498b3159c0408c589ddf03640788b62858b0a74162470b81b203a457843c5866208762e384e880f700fc01d803d0e1601ec4f580d9152901ee38583c5007e01ec06c80ef169e086400b8b4480f71c2c10e83c500f601fc197803f0076292c509833d01b6037451b8a5504320f8c1f38a27081a16942e885c914b6297c29481bd097a0d84567c6c509b91c2e10e83c500f600ec01e8065006a1c4a1e1c70b066200fc195803d152a079c2898b6a843b094c10e809100c602ba10ec3c500f601fc197803b007a3bbc10e89eb02321c1406d80dd146e295410c83e7144e17441598a5b037a1c8a10eceef07860f1403d8253007a03647328705078e107c2118ac5159e3bc438f85ab155e087410c858715461c740dd86131de53bc61e2807b007a31a43878265155e08641598ef115453bce38482a90e210f0e1e2807b00fe0f0a778c1bb0e110f0e19783e3007600f41e189eb14aa046406e870487870cbc1f1832b007a036473287170e0a2b140a3841b07860f1c3888ef1159d3bbe1e2807b00fe0cbc01f803b0656284c77783e316c603c438b87050822051c20d83c316ca1c445b68ef18c4a1022777c03d007e2a5401d8a13078a01ec7778b4f037e03bc382870902422d942118b6d03fe0b643884eef807e00ec50983c500f63bbc5b180f106d21c4a777c03f0076284c1e28219168a06ec01e8a9500f601fc197841f07ce2d9415981210e453bb60dd8b949ccb03643b1c1190e090f1e08c811b158d0f1601d803f078e284c4fe83c504a60cc4056809101ae0464382810d056a0ac439887230e5e13a426b8a5a878f00fc1e3801515e11c560ea86df8ba213a21e3c0d9002a00241e3800f0086005c4b081b703862c14596819508ce05c21e3c3c5002a094c3238c751652192c65380a100120cac05680950dbe046473243c5807600f4542801513d50f0e1e183c5078e1d8a1e1c71507861c7a775c55918813ba611f83989d9f3b3c1f646b98cb61ae2773c0f100853b96109819902dd3b8e08581d89dc3040402345cf8b9e152a76fc41906c907660ec80469dbb03b461746458c8a0d9a76aced5009d3b6e1328ca89db333241e64e219c420d7a76bc11d00993b5632c86cf0a013b4e002885b060d3b4600f8306890710c42414ecf8d72196c0264ecd871e13f423683029d97099407380c09d9308640b74ec781f637f2762c18d02ae05ba05ec0e5017930f661e80429d87103c760c33906c93afe19d851d06c93aa61a18ea89d7b0cec1b14ebb88b607746954d638ca21a146b1804e9d7305c40bb81590436152a75bc4bd04ca34b275ac3a701ba02f2759c0f308223ac61d08cec9d5f1b1426d4ead86360bb2755c6511b0d3aa6342865105ee01341c78e6c9d4f11442318ce707c13a9604d83989d47116c2764ea1861a0baa74fc06f06f53a762af838c836b098c0f181b49d37171c2764e1b875a108470d4e6b9cd6010a6c4c30f05d9009e0138d889d33003c52d4e978122101a74ac52b06cd3a4e01a80aa9d230eb41a884048f631edc3de82770f613a3e1328b689cff017c4b44e058d3a0d8268ec02506aa0c125e3c3531a391a9611f822f015d15fe2bf86a50db9210e043881b801605ca40bc34305ed203e19e83608f3f0e6c702839880eb01d4006429185220a541428820851b0a343fe879b04ee1e7a3fec28d04f60a0440747f990861ff424a87f8901b070c0df8bc6851b1e74406828d102d206673f881b102a09dc40c4e7f9cfe205c141880e9cff09f4147880c812701fc73f408f8126023c0064e8d867a013a63acc2918e93a2e330869c9d131924743c69906c53a1604b800c9d0711d42884e8188fe0c2a73fc567044939f619e80509cf70cf41b147d18f621edc14187d08fb312643ec48438942125c4214e79865a0c9c73bc5750ae6143273ac027060d309e6b6883f984e31d241ec01d00711fde3fb883f107a127c422483f893a128441f47f78ff6))) (q (ReplayFast.packedGroup 6 0x1c92070c03b009600fc509807b04ca00f44f583310656078c0f38a5d0a2604ec2f58c570e4d01ee03d808b01be00ec0258a3705621bdc155873704923bd4161803f142600f44f58119029a1c8c39c81330eca0fa43a0816b0295037e045803b007e012c509803d13d601ec06f87090de6038451b82a905421c443878249058604640a687050e2e04cc3b28f0907d21c840a5c4030ad5038613a82650e1e31743b140df811600ec01f804b1426038463480df055a28dc132814983fe1cd206fc0df01c200ec01f804b1426036c045803b009628dc159873902961cda06fc0e10116012c03d803b02d2037c51b82b30dee052439b40df81c200ec01f804b142601ec00380df01ce27f47798a5482d717fc6ab8c6682d3038401d803f0096284c03d8007055a317c51b808501ce0f6452a40e181c200ec01f804b142605a452f80db146e05ac01d803f0096284c01e89eb00f6037408c8a55055e315c39481490de905ae01d804b007e284c52f80db146e022c03d82c50c620aa439f86f70e7a1cd4126854d0b1a03742b485b10d621b720b4c08b007600fc0258a130bfe355c3ab82c502d20aa451b82650e961d34308874e82d31cfc39d873c81c300ec01f804b14260cbc1f280dd14a902f61a48d8f1a25022e025803b02d202f44fe803f1426022c52f8d5701c2317c15a80d718c503860458d57009600ec52f816b14b605a405e89fd007e284c3ab82ab01ae05b2045c04b007602f44fe803f1426035c07081690076012c0b58a5b05c617fc25e8275007e284c01e89eb00f605b4151808b0e021d543a58249058606a416d867f0dd6309c52b856b0ee217ac52e83491da9022e0b4803b009605ac52d80e102da0a8c17185ff04ea00fc509803d13d6224444a807b09ae1d64381874f04920b0c0d482db0e8a1a0433f86eb184e295c2b587770bd60b4404581f502f208aa0b6c71b09ae1c7a070c1690076012c17185ff04ea00fc50980bd13fa00f44f5807b18d20ad42e48a5501c21c3c38886f3058606a412482db0cfe1bac613856b0e42188c0a6871682d705a40db83c51aae012c01d8a5f02d202f44fe81b7007e284c19884e918be0ad42e88c6301c229520b4c0bd036e00ec01f804b14260cc451b81b9038209945138a5b1a4e296427484e70ac231a47828efb02da1d2a05ec03b009605a452d80bd036e0cc4274816b146e0f1415a82ad1e06297a0b5c331036e00ec025816914b613a4634856109ce00fc50981b904ca289c3a58d2702d6296477d816d8e6612843a64169838206f45138219146d02f60db803b007e012c509833101ba036c52a8a370432289c0de86df14b5012e003804b01aa01ec01f870b010a0e1c777408d8376070c5cd404b80f600fc046820f0de602f45b6804b0286051438887170c5207ec1e1404b807e023405e8b6d041e1c1402581b70536070c1e28b688097023477880430c8e1944614804a817b083c0b4816d057a0b1c08b8c5d0e1e02f41328bb4817b0e9c05e8c7300850b1e1078e651de10af60b6820f1de2399414dc1b7041e0cc462e829b0e3e31ac0e184e917750a6e046820f18ba1c3c15e807b0de60b1c388827905350b1e01f803d02660cbc19586fb0c5e189420242bd8b1e2efa0b6c07b041e1bcc0468ef104ea05b463482ad0e1e1c44732829b807e00f409983e904920b0c16d814d0cfe1c5c37587650ad61c820b6c20f1de239940b4820f00f60cbc01f832b000e00f408b813305361c240b68219010a0df477683a7058e0af4131813b059a02fc0988c290d4e0f2c04d840d08090b1e10c808d03760b8c5cf416d841e045c14d8709011a00540b6429b82d206dc00a829b164e3ad46398ee6853706dc03d820f0de60aa4388801702d2001c10c8085172a0df40a683a71cd505a610781690e120234778807b065e0a6c1e382c707ce04642b3870518ee088a1e3c709066200fc01e81190e0a04cc15781bb03862e7c60185d118f10abe19785c91c1505b60e1816c8537001c657416d96620f145964169841e0234778832f007e00f40b482b307ca0f9c08c8705002a04cc2108387166105a60b4829b000201ec01c820f0e361c1c0038015002e0abc04282f102da2c12157c31b070e0ba4595849d0e310a6e03d820f000e003c00a8caf12c1083e046803f0076083c158810d0102005c14d82af00f60ac401f803b02263be40f08b7f173e17140ff8265078e18d409d87650df10abe01f820f00760ac4089810d02da310a14dcb4502da0bc2025c331007e01340258cab068e0d240f18b6d16ca178c5b5421b82321cd462e8722841f023403d820f007e00ec01e82af04360ad408982c70dee1ce414d8bbf0afa051431287230ea604ca14dc03f0076044c16385a50086193433d814d0535163e01f826516d90b1e0df8bbf0b8a070c5dd421b855e0f1c15582c70afa01ec19884e90dc231dc046803f007a06ec0e18b9b1806086c31d86370b1217ac2f781970262080c12181f48afb01ec37b8739029a1cda1e3c32f007e00ec086811301020f82163c07b05563bfa157cef100f60cc401f82af09d20b1c13a82ab05460f1c2be8c5703862da45fc86f90352309a2bec1c3011a00fc01d8c03037610845cd8219021d15ae2c7856a878f023403d803f007a1bdc39f87370e6a0924161858d078e1c8c099876507d2) (q (ReplayFast.packedGroup 6 0xa9615280889e1f06ec5c54f0d88b617fa785c1bb13193c260dd8992930b06ec4c24b8583762e1275ec5231d793bf60908dee99ab11b466a41eb83d63bf26b7c20d1add3c1e07d8c7a9e0b15d42b884b49e07081c105816e9dff045c6f74efd83de091a27acc3f09ea1a0277dc0f101d2258a77bc0ef01e226726bfc57d0ec635fc3b64ef5804a062c2408cf69de707340bb820305c6355a778c2e304053bbe1df83329ddb169415d4705839a1c1276dc69f078909ae23c8bc71cea14342d883990a8209aa76ac3470cf13b3e0e682029d97045c0674dbf8aca36fa760c01f0611009e013839706153ade2938e7a9d6312ec28d84d89d1f169c26c4e818ae60a8a685c2191a1539be00580889cbf081c10482b89c5f003c4c54e0d8742267a685cd0b1d9117fe0e685fe9c0b1a643968e049c1715c42b986389c0f099468446b786a611e435b8e751b520642702c4bb0a3a13726e0c4bb0a3a136a6dac1e3040536ce39180d29b5f117c2b081768d6f0d4c23c86b7096a39d40148583048e36a60f785ed0545366e012830499b3169c66c476b84321daa3b6c0fd0ed9365e20f8dae89571044255474d87721d326c7c0fd1bf936360f18c26996b019c65a4d8199d21ba26bcc159001935be10380868fab127c3ea4d4f8766034a6a4ce6f0799349e19d8d269a5b0ce460c4733883a0d9a1a2c3450e65349e25d84fe9a2b1b141af4d1186de12b4041414f8236053c1f44d0d81462c8a685c00b0105341625d83410d1d14be0e0876687570eac2974ce3874237b2448c4bd0382224266ac1e3054532f62cf82709973120418540bf81b6099405f4cb580d204d2622c5fb011202141298c44995f056421e4cab81e63412645c5f10b4531e608383e6946728cc0a94c7381f236ca636c3f9085531a600889fc98cf0e9c738429b87420a6a631c6731bc919be036800c8af719bc2bd4c5d840e082c0b94c59897e13fa62bc0a700ce02120ccc199031a091a629c0fb01a130ee08483e2984f12f40de81ae96db0e9c0738eb696cb104c6454b31862a069470383069467045c6864895825e07cc37444d7807a03f42be80690112049409384d68e8b0d543a248918b5213723fec5fb00191dce1d387728807335407c83b31a0e3bdc201477784320aea3b9c0dd07951dc61d38edf1ce21a5a3b7cedf19b61a5a3b6c3b307cd0fb608d83a907d91dae03480fb01051c0e1dc87028ed33774199476784ca39823b2ceaf0e411d8e1d98db48eb7106c16c81528eb303a406c80f115e51d5e0c9821702ed1d562498313090904de07780e9026d1d4e08a870302251d461d380e507991d3609488070006034a3a4c1bf13491d1e19684e88e8b15d42bb802506151d0e1d383a112f51d062ba830a8e7b26f429189be8e77139419683e08e730cec290835e8e6f0d640f884c319691cd64af897507d226ca399c3a90cf11cc61d084bf1b811c160c98704817f0ea408d80be8e5f081c10482be8e53083410480d08e4f0d6409481f700ad1c9603480fb04320222391c3bd1a9d1c862098ec08e330cb427547078d323b0a382c21302ed1c0e03480d28e03159462946ff8aee026c12346fb8aea38ba37cc6c104051bde16d86968bff08640bb4321864217fa37ac0e71db514f629e8e0c8de703746cb46ef81ba366a375cd79190902f60f380bc85230a443fe46e3866e387236ecd1505e118be0e8862e8d9b0e9c76546b183a2349a30dc43b0c351a061a182f88cff0d4c740467b812a397a155c2ab18b1024e1298092889f132422745fb8aee17ea31fc4bf036518c60f38121017918be0d1845b02ee35240b8815702b213b42e28631000a18ba318c3150916355c258462f80721bfc25b462987420fb230dc59f0999182627b83ee8bff0e8420784f309f23b0c2eecc6d07dd172634c82ae8b631d9c28644a9886212a4366458f88c20bba2c6c419079515f607e85dc8ad70c441764569884a0daa2abc3b11ba1153619b82f88a2b0ecc08183e684bf097c2c3450f9dbe31fc773450b86a20cca283c339081e0d8215ec3390579135e1268cb889570e841e64403820e01a41d98d811c7d0fa606b8da887bb077427543d39d5e1b621e3c37f07a632f21e2c33b0a3a0d8a1e1c31719410b6e1d0833f0cf10b36040817685970c5c6b742c787960ce43558e04858b0c4417542c3867a387c70e42bd88260d82158c121068e10441d08ece855f0cf470e42ad8a4e1b62154c1211b190a8e28a83290a1d0a8613284bf1a590a6e2078e710d4e3ac213ac069019509360148d0a84930254056421b8a0e142c199420f807e00ec0bcccdd19c505b62b3807f1b7d05ae2b08c5282d331dc371414d832a05c20a5ca79037a28ca070c2cb0a25012e01f803b14ba2dac06c80e1137a052c01d8a5d002e2e74688803d159a012c0048671032a05bc0e681d11df9052e01d8a5d009600240db81bb03862e74600814988ce05d2070c03b001e297206fc4ab094a0bb2045c557188101ee0de8a26809700ec025803f142601ec13280df0116038452f8d570292052c09d8c690eb5052e39a87470e9a1db4305861b0ac21d443a483dd1875052601d804b007e284c03d826501160b140a440e18076012c01f8a1300f6099413a808b007a27ac10d807b04ea00ec025803f1426099401e89eb023203840fb874318ba) (ReplayFast.packedGroup 6 0xc2c3bf87fc911f38344ce486189de1e2434c872d0d2e12ec1c38c43111e112421f8dc10396267c1a289708eff035402d8c4507061e141cc809b0efe04f43f446219ab639241878c8510c2188444f8025192a0d541838d2788da147419d8ebf0d3e1b3c69381e30dd2045c5098a550edf03743b746219c92356c430830f190a18841878c850a3a109c41d4861861e321402d800f10c136ae06d829302a9366e034811719d2085c044808701aa36aa6bac51d06763d626adcf791ea905f60e6817c8c87190c017417d804a0d544d18ec91da6216c18589a31d9208641aa874500b600f41cb839302fa34041db82e919ca164c19980af0b3e0b843bb49a3804a0d543a2818b0326268a682c387188604241d68dad06660f9c21985ce98a719940a8488f804a0d5401e838718860424622830b10b6223a516c06904d2314a4e1c0f31e91268e6db8f5e932311a462048a184c630b22f7c5c30bdd227e0128355061e0c1c23b847d1b360e5c01e8c8f0e8a01a40948727001a3d7c0ad846102f917061d6842107c217047b045ef8c7618dc2c185ef048d223e69a8c1f001a08f465a86e88eef07343bb488d863a0baa420c30f19411ff60e180428f13147439089b68eff1ba40fd877f027e1e2239cc03d1b363b4c3fe46e78826295a310c419082629822a9c43709091126034857d01fa35d43734325887e154a14fc05908923ddc179805b0e720a7c19286211c9e274c6798467002e2642310c2f30a3a0f1434c86490e5a34141cf84af03863cec77389c2895f147425d8c85070e310c21f8dc109b2072c2d2888f15390c9602d893708e214846f4862112650a7e1a0805b053e0c94430888d08b20bc47ae837d07060e2c34c86490d5212bc0db8d2509da169444f898510823a6c78c801707a2263244fc1971e0611ca446c9c51c3a1a6432484af002e264c7be89a290c30f1434c8649038612be7738043002e3bdc7be898c864b0d0414f805b007a218c4308933083212bc49c84591f0e0bc4496837d07060e2c25f80f31ace13942d28f47064a24d41cf8359066512be02d8341053e24cc20c851d06be1a642578db9125912be02d888c853f016c6428387188610fc22c8461095e24c47b586990c921cb4339829f03863c2214fc0431b820a7a447c10907cd1ce62248f548c43106439c45ab8b560b64310488d897e356c73483a7126a3b1c495417b82f6120c42d817088930164224455389763e42224c00f1ef23ddc179805b0892154c67984670026393c516455385e6116462182f105da0df41c1838b0aa6227c54e8013111e223478a489f8682004c514888f111a106470e80f31ace1a6427286a91edd154e24681d1032e1ac445084738df6359a224cf791eee0d047c68de91f261a6434b86a90e5a1a142a68c890ada11cc538889f14c63cd46338a19089228f407d8dfd0e6229a2224c51d097603cc2d78e05079a13641e881c707460e942a984489f1b3de47bb8f8d1f1e3df47c54f939c3a0f145324f8f86823e3a7c8c51d07a53e3e52a8a5b1b7228da7c6cf77188611847c5c013144d37a6179805b1bd13e2603580889f0f116417883831e293e1608485d1190a0e1c62184e11f070c9c1f34f8188ce34ec1c18f7f871637e27bec19708c217fa7bdcc851886118418e4f0d832e3c326dcc1c11c0922867818197114105f61ac875702e2334c6a9815702fa36e27bcc00f14953dde02c8e489c0b147420c85af1c0a0d7a409c1b910253dd662f82029edb393c52c4e15877204a470a4f6983a2119c2764e499eda3da235ec69d1dbd190667e82f1087e115426c8ce71c91112632086bd08913db60078f6c9ee7147429089d29ee30bcc70c4f6f8b4a0f427b6c05b0aa300544b043ab8aa20eaa7b5c3c513753da602d8f6798d224c27b2c5c50e753d8e0078a269ec3164c2a54557875e155a7afc1f900ad35a6673842107c218dc1bf85e70a951ce639c86990d3e1a5c36786851ad20e3c1a084bf1ab61cc427e839f074e24d42ef892b06b204a42054f5d9c3a26d27adc05b12613d6676f89b49eaf11641774f5580b626c27a6c1b91e993d4e00b8a4a9ea304a43814f4f80b6262a7a6c2650c7d3d2e1d380dd19b13ac62d38eb09e9316bc1e84f478e621a9c2554f4580d20f227a1c4431b813abe0de84bd0886149c757835e9e831bd434b4d5990b6056c6ac830a9e7f10cc266853308d53cf620e83649e771b6434d8c88903b15042ea481190221fac0af881c9e731b146e0417d807a07b40be48d591ae23541234f37837228d279ac41914c53cce06d8a369e2303c47884f3181223592797c1bb11f13c3e07480f101de2c4a2e7c5bd0b9d3c2e0e18f0e95db03a406c8aec970b070c5c2484581e203bc558484181e23c2a3fdc0f101b225e23fcc7f9108a210424c87fa9e5b1f1424e87909e57380c0684b85837e2e1258bc0e901de2c5a794c1930316091a793c1191d692f0e07780f117853c9619b8360902708444094985837e2612791c2031e3708c478d4f21837e2eca78fc1bf1775268e0df89a29e2f099478b4e078232381a5eac41d17a93c761018f1b845e07d278cc9bf082e26d278bc31f01813c560ea84ed0b9a37e274dc1d51d3536d619683e68edb0cec56e429f81de03644d1897f0ec61db413182a7053e36d40d64f13891612c2788c0d916e1)))) (q (q (ReplayFast.packedGroup 6 0xa3414886170f5a09e43d74617851609fc3da460d8c2e1834416860f109d1836306861d106d185e30c86170c0e20ba0bac21902e922a66318652914f016451b48a19ba215aa44fc3ad1a4631c433e489d9b2a00e244cc5c51cad025e1bb809700e102de726854c816b0cf405c8653097a070c021804d016a02dc33b8e609117065c44f48818c920cf40e1804301aa0f2243ec02506aa0c1a43bc1d1032e116c0bb486b9c46377a3f3c4c31ca91e1e22c8d888ef317f4319403380660032394c45909c905260ed81488c43309461341458c42051409e87bc8c431e1c0a08778895f07740a441038f12040c25745c180761812257c8b7095e170443e81b710ee18840e188f88c43072479745c1846e08ec2e080b3026212bc06c81190086191c3288def10fa222c48045c1895e22642e0800f10d6188444045c1913212bc19e87290c8e19442e0804c8e531ca402180d5086517062578899022e04842e088e50c430cf4104820d0866035402186470c96192432886ab0d3201346c381170c42034c3f3891a913312bc0db88990386220443b8f2e913301044cf487d895e003c43c47e7873e10646a48ede8e53005c46e8877039a06dc64f88e08c4308241068d4e8b83082410688e90b822482257c621067a12bc3288209041a01346c3811701a60e7c1dc8df1124112be25788e48c43188444984af0d2e1f9c39482af11ce21f407c801111a51f9e02f88928c43224c257862111c912be2578e25121912be11b823b016604c411c822d112612bc3f388d50022017c44047e7845a08ec103820d020e020c02f80ae895f12bc085c10b0f17074c02344af80be0cf444c8119045a08ec1048207041a1f9c02686530cbe22743c580d7095e232a44ec0d501751f9e06d81c10f1601143f348858d2e3afa081c7891142040c4498885116d222e00f8c8f06221caa442c88501b20cf408c8887111606dc69080429133099447d488b90ee046419e80d91a4200540218017037e2324476872f82121cba443c35d00c9221645b833d002e1bcc479886583a20522394c8e5086708dc11d8209041a032c701872882071e244508103002a224a105c1d110ed040e104820b02061d8c47241038412083444388a7118a0cf401f84330766035408180d31196045c0df80430c8e19446f78051119e079c6b888d88417267c1058865115222ec442803f0c0a22cc19b8e1d0d32192477381b7037621dc456420b9116243419e82af01e21a6434b86490ca2010c00b81b71b0e013408b8149113223220a4c20b040e052244cc20911ba1c0c47b488b867a0824445888711320abc34b86511b0e013444e81170e05267e1ae802d00c922863c488a0918709943f348a180be228419e833b10ca230c6be80131159228602f8879116e075c02388a11b96267a48dc209041a239c2e0891a933f075c023801111a203e447248a18ca21a5c00882af121a041c468489f8416081c6e44877832a3c0a3c4c0590f1121d61878f5690c3028c468478980b61e2443c47bf870e2432397c5d10e5d1e2600788928eff07c41ad84c30a21188608084328c0b082c1068d168b830ee406945858f7e0a0c3da450187b610ca257c0af0105115e0ef804688670ecc39443ed810a094c04442b583aa065c22d8ea3056a05da1a2cdf90b9613b2130c1cd0ba23a8a0dac4571abd05f614f8e491ab605f40da8a410a3a0cec25d805b001e09844d48c911dbe265c34b8ec718ce25ca130c51d0676016c1d683630d8a12ba126cc231b8106d60be8d5b1c920a7c520851d0976016c007887510ee26ac39086990e5a005c4c381b51cd226a20dacc4319fa115467384ae82fb0d147ad8345049a18840128d5b1c9213bc01e8c8f04c206d41f6817d1f150fb664a8ebf0d321aa452a8a37074e16bc79983cc836b284c64a8ebf0d3219cc25d81290e0606d43744261807a00947248d5b0c4209341a28c8f06aa1d1428e833b0976133c27783871886363c1d68d051b5a10fc199836308661a6434f86a10b821cb4367866b0b0a13646e085a5036e0f841f3840d01aa0fb43bf830b072e31b43748f5f03c607a40f681fb0a021334123853308d6085c13080a102aa36ac3028bbe8eff307c2548d350e73080c118823d05cd0fb650685a9143d0d161268621004a356c72484ef00b600f46478345001e35d434c86970c92005c39c87fb0086072c1f68c67133a05f44c6473980b63b1c09487031dee22821f6c03d004a323c02d896f02fa25c21a2c51d0676310c21f83630d321cb40e18dc0849b18847248d5b0f12016c1a2842714ae093402d834507da1b9c01283551a4e0c2a224c02506aa1ce21f6c24d0dce3afc34b869106760e3c1f68a12849b016c1a284ef0dce3afc350866b0d3219cc01283550a3a12ec01e8069001a216c185877f049a112407d87cc88931b9c75f86990e5a1aa419d84491456298451d81c71c0911262248861146d00be0c2802e90c33acc0e38f4314c511265148eb314410936012803d00d2003464783550e8a133c6bc824d07060e2c2a58399077a026c199861b01a50936012803d00d2093464787451b4a366c37481b501a50d161c3844909761b9c75f869714260d1452b478980b6003c3c486990c922184213889f0ff61ff244fc4ef00b621845b287890d32192401283550a3a00f4034800d10b6) (q (ReplayFast.packedGroup 6 0x8266b984671a7638a41ef83dc840f0df446a4085810a021c10c81128403065c0bb40018002069e0318c60800300040d3888b1225069e00b860e80031e2408189090c1e0004007801710dd00062a3848d047200042438ea106960c341b5840d0c1e21941008f03039a07fc0d38c851046140445b887912221c2c43082a8834f08ec11680af0a7212342c480410a8615241048207041a0e346238083022608dc21181a6846f03542a4853907fa0e32100c547091a08e400084871d420d2c186836b040207f411b836b0412081c24a83db1cbe0a3447d4495847608b405785390a92081c106838d010603541fec37d116e1efc6e78910846f219411d822d015e14e424685890c1e01042a185490412081c106882308460e342e980830eee044c0d3c70307fa24543df89190b4e180a000c539045a12342c485470a8608e411b834b061a1fe4181830706d607e40d388f300020fcc43283f706660a8c26642378a7208b42468589047602bc11c82370056323c01f81311072080424a83690dc112563af8761092a1d7241cc539045a12342c4823b015e0e743fc82e91ade21e400888d08c1f040c44980611211180e301860f107131860818908984b35846128c3891df079c72c488b911623ba499c4110c51215625e8c9090a7309474647e5897a0f4a3f1c30f178e132c17582ed0f8f0dbc67a47c588c634ba3c8c7c70f2212843e247e181e2037450581bd14351ee66da86de8eb31d643dc459b8b3630d23efc1191c3d1f6e19783e6831b063438d46d58daa03745b347b998c227f2143c7b90fc60a1c3d3471f81e62eea38ec1590a9518464bc893301c62672303c02906a632e2300c6070c2218043f0471b82ae05c2198c0dd15210a1638d870906620a14274871d0e3d1f660c884b68f2b3b04182835310b51d3e2b885730c651cfe22d84b68c0f1f7c3f186070fc912661078712892f125c24c8795092a1e5a24cc4a10fb1125e3cc87dd092e1f6a142cc6b0e7e1d3c142871e891f3cac065439d873a123c42a849910a5303e28e8c0e98bb2abc5d78c5d13351a6e36c869b102d31d608c8c7518a534a626583328c1334a4268c12107420cf420c86530d321acc02886091dbd12ae26884aa99673ce41e24c798a4e14ac5dd8bbf1a06130c2f583b5076e37d428682f109ca11fc65944e3875a00ec0838c43070e138c1f18c790842164c6774d898ca219e4026839f1cd935d632d8d8699c332242908ce09ab70d0c40b890d071e0cb4691490186862402643c4c302020ecc0eb8c871bc213a26a8c31b1335353e6f7881707d60d822fbc33706ae24346b18bbf0d2e14ac36c45998b3217da656c33b0a423b7a625c30d134d30de01e835b186d21462168e14900b106470b8e1c849b093402147678ce61d9a334c265017e19a4730434183ce0d02401c533189510d621a815a9003151429f83be8c2f1aa439686168fff12f426f8cad0365127e0ad85450a7e10ec7774499892e200a1cec39d0932200424888048933127c24c8850873b128424a849b0ffd0c062fd800d060202741ce4d49820a115a69bcc4904da01a41de8a0c9a5f37d46cf4d27877238fc639812b105a37ea690cdf51c85345e6f78e231e49340e2618e5299ef374417648859ce22212670c69b1cf5331679c8ebe993f32ec72a4c719d520cb46b14c6d837a344a411c41f05a30d341b541f383e6201a14cc2d11a6d0a5e2538d34852b0a6413f8297052a1eea14ccc6d0f5a0a644114c6d850e0a143d94821852e0a1c410428b84f20a4c1458822970b2eec5c281bd1441319e1188243015d318e15e8e231b0d3176719835d05e600b40088b1118ba2ed41618e25022e04845a78e3f07722eda62eca9d190930ee6c38e230e41309e188801f00712cc607880e91625197608d865c8c07177c301418b831633da3aac1810ea928ee2938e588dbb03e436e4a2d80d2376a514c3b51b59287e0e88ea2941b00fc6d8499f98ba3ae2490c32d1bb923b605188ec923711840ce82ef02ee05b401c490d8bd60d5c480c5130a1a078c2368d508cbb0fa420980d70146197247cc01f166123de1a486f2919f192434c836690bf35f45bf485d88c215aa41ac31b1941112e4678698836b112c0da46b7861e1ada419c50d0b623382418c5450a6a0e32345c3871d410c5e18b8c848c330c0c30ace751a5d184e637881686833224345851908e212ec1a084fe8c1f184c41886130c29180e30188310c2620ca301c6070c1e180c41a46158c2a217a309c6190c16184a419c6070c0220ca309c61310b923ce11d8549073123b60768dd488070e1c20148e9876603f41f145058a0a06042a948e781e2373a472c3bd145923862b58311003e14f4417451580d21baa054c06901fa0e1c05482a5854a145246ec10111b3075c02348d5887e0bc2271c2f1008e138c1f34329898e0ca400f82c511420dbc18248d38ea6033a285c3b9007e142a467c65f1e4d232e71483329193107c61d437b87060dea27ac6530d0e1a6427a48c5805234d417644f589ea39ea45dc3b5076e0cb41ab85eb1cae139c28685bf1bed22ce01d82eb115b331472a45c783be171c72b484f884639ca41bcccf05e120be2b58d1b058920b607f81d88ec704646f7461d8086193432586c90d56185e68184de854b042403482a50ec50a462ac8dd8851b) (ReplayFast.packedGroup 6 0x348c08b838f009a31bc17b45918aea3a020dac4c306b61dfc73b847503690f8e0e98b3f020e310c642838703ee117422684a705460f8c67383e70b22188c2ea43e387c638ec67c8e8319cd1a0e0dc868287d70fac17b483f83ae389a41cc6510d0a3a3466a854c804336dc010462583a221dc50f81970c4a07c47ba4823875a378a410cd2b1cae00f40f8835b0efe30dc3af8593184237441218231047a0eec40e476181ee33b20dac4c306b600f40da8d4c89bb16bc26e86c71a291a0e0f388531a2518961ad84c310ee07c40e881970a26080c2c88f0d0c4a1a0a14cc17102ee05642b3854a84a3142414c42258ace094411242b3856605aa399c40d0b8a1d3c08184130e66386c2b1845108b20dfc6b4854b05ca179c2c486328e67119c00b8b968cff14ac39942ab808e0aac17841478a92266a0a2c06114a9050e2628332827f05140a38143027e1dea1fdc03f077a379a110c56319ad026633f815a812301a463980cd145a04e43b08091013235ac110808287cb0d0c379405581fa0ecc0348de1145a15f450683e500aa0fec3b08f3102711fe63fb8c210ff1207609a80208ffb03643e3cd3f0ec51efe1a5830d060a231418147bb8a4e320a313c0ef0396010a2b8c5e70c6912be61d805182420142173c2c904b2189c173445781462cb2223c97f138a38944a843b188b60ec207fc0ff08ad08ee2b885730c69061e2238186804f08ec01343b1898e0ec210ec1d50439082625782088b3715cc2cd4795803e1e523dcc31918950a4e149882083170eb446440238046062a200c375080100a61a980288f3f0d0c486477186a23412135c35304d51d6e28e8770804f08cc013457f8636246a114c421113d053e06b814e831303cc3ad4187831208a40c344458afe1112297c6730a5d16ce13280ba8af710642d9424b849615ea1acc359007a1e6e1db8d28831f063c37c416382c600322c2c6970ca2079c73e428f8b0a09dc14787ba8f1700fc1d98d708f1314dc40e44f188b62962075c4f101de03cc07589fe89e713cc610850c8ed32a046448a8c891303a459544878ebe0bb221bc487091210dc2fa83570a2519be1878bc68b2f165c2ed44f1966213c451c457b8af6062200dc03f003619ba38ec05d053d1ae6564805b13711816565805b1375015e7448042800f001c04140218042015a0c0c5750302091a279c50d0302144a278c0ed01e627e2028c3a1067a10642688e6909e613c402886b907dd16ce19e844b06c914f620e852b06c90ec62d984e485070a0c3cd41b5836a30da1c4c0ef0ab50cbe2e8832e8703310c1c08d00865f1b7c1c487b882eb16ec2e68d3b08ce0e0c38e8174864f0b141bf83850ad6007c1888327065e0ec421e86050a7a152a38cc37f0aaf339c3b4443d8aee15d418143078aae1c62002c3af076233d41778385064e0cb46738477087a0014183478388fe32ba3bbcce719811d86119822f02710a961c382a4836b0ebc197832703691d7e6fa8d0283b304140ec475d897a06f426d417583b605d22b0c32309b1088e2b082228e1703e446c470381fe1e2a370c1bb017910062008ea48d2b1aa43478e47079918fe1d08ed4858f103c1d082c68ba7079c0de8dcc8ab7174c0f5cbb30a92266c0f5805f146d07ae2e98bb30a92266c02d804103d62ee46a8863f177a396c5d7855b176a32146508afe8c7f174c5d985491336016c02081eb177237ac5dd8aaf0c07070c0f388531bc917de644868d0cb630e22e9c061146e003c031899a8ab72ecc2a4899b0ba62abc02081eb177235442ad45d3976615242ccc05b1335156e6f58bbb17660d0c47e88fb083238940788b4f0ab62edc1dc87fd0c8e19243288699187e37bc75f8edf03c6045c5de852906ae2efc35f85eb08163ab43e382ea8ab703c41a18d8718760e84329865b0d2a1924269804283d728dc55781eb175e393c5de8c63176e16642ad8bba8b330ab42a3869902322d3c00a85988ab7130c2fb41eb946e15244cd81eb1776350c00b8b7e83d715244cd8a3703d62ef41888aaf0ab632b447b80150d322d3c2cccb1100d222020f5c54913360c4451b8aaf03d6156e5da8c850ab507ae2a4899b0622007c1a98305071e28dc19e83c101e20ac45db81eb1dbe005470f8b11022e04645a7801700d20ee4069885f04c630b45dd41eb8a92266c188801f06a60c141cb8a3711fa23ec2958527177e2eec2f583291b0a144c63c8b4f022607ac63b8e648a93174c2a48bb5001e28dc01d8603155e3894631801300222d3c5db8b7f16220d446934549801e28dc2a481b71a0e38da2a4c63f1772003c51b802d0a92341c2cc8b110156028c3c14549801e28dc2a481d7177515260078a370a9218fc5dc85270ba6003c51b8c3b176e0d442718e368c7f174c3ba8e368c07003c45345d3801e28dc016805918b9166629585270a422efc5dd88991779156e00a8b108a93016455745479bde388c1564543907e351a1c0c06b021208641c0808887130cb41c48dba8a030c346a0402980521204183449599960d7a1fec35b078d0f7e04780ac87b712f40e08cde87af0b8c31a43c787b60f5c1ef8cc28553130c38a425f870a0f1a12ac4171d2908e61788a290f8908de2ac825e818f156c12a409d813a3a1203bc36f0f3d01c61b98077018e01c2116c59918ca13a2106c1b90c7d))) (q (ReplayFast.packedGroup 6 0x2fbc02f8e3d13fe26d21eec05b15890ad619b84f1056a18b41ee8bfa8c5b13c415a833708c2387434b8651187e078c0e7819704020aac10142b5856a30346318c071b0a1c645b78c110232107468b44f1866e13c402c862d15be0f762618d7308ce34ec48d83dc8c5b3aec56544f180b22b5475d8ad2856b3aec5f8414d803615b40a682b513d6295452e841909e10ad615a862d17de106471284f10cd91d6e4be801115ed19b65bb8e4b00be03e44ea8011167118b619b8ae115a614743ad84191dbe2a6434c882d0d521cb455982078ac2081c4e142b5866e1184178837d0c5a0ad420c8e251c3a1a6435489c310be20d443880111c7a2bec3818b188c5b1184178837d194220d419b835d158a106470e86990d52270c3b98e3d153a1c0c49f801114f513c64358ebe856b217c5f9414d803615b415a84f1029a298c5398b2713e113c653b8a65164e27ca0a6c01b0ada0ad419b84f114aa27ac443819d03a2287c43b814d031a056424584b11aae18b470e82030cda1a5a593c86b0dc50ad659382b516f22b7c7128b7500be392c4e980f900222cda5bcc35d08ce017c67942b588320cdc2308835056a0bc41be8e1d0d321a5c35486510ee62ca46ef883512a2004471e8a8a965327645728b7900220b0c6318b3b022e390460c4b2797de2fc415ac46103ba35cc71e8a1f10ee065c15a8c5f04461c6c78e4a6f89da16fc6fc4a3189e233ca4ffc011164d244e7638d9c8adb01641ae829f14b915862d785610ad921c64c0882d1349090612282410262326a00dc09f14b2006c04f8871144d22ce6318a5690e3004c4988cd1003227f2247c52914bd0f8e02d89ea840b10742098a6e813f006c04f848f040a017c631810317ee26dc1f1886f80222ca2102c20500be004c5de485181462a123b3c1d71a0d123e428848f0ece042c009805f06ae138c00c89608ecf00ec1d68103173221bc45983e30216156c31088710382327c1bf8767111625ba310c0111609123e24783570216138c310485182060814009805910a122ce18d81a31e0a22ca428c94911722b2418d88b2901f3d3c551462180761f9c00c8b2c8ba7318c5cb448f80761f9c5cd42a783821d9a095c1d713fd027e00d82a7091e027c2e9805f13160044310409f80be123c095835d013d0c9633a8eda82570d7400883250255188658283259a0e310c0db8324891f2e74009805f13790a9e1538b9b00be11ee00989ba854f006c153805f167e26e2153c1d71a0e2cfc0088b2a82570a7c542409f937a0a7c4a4401b9226203c428809f188e28c400d8a57097a2f1a00dce251426289c52c862103c60d5c1dc8c4b0bd601240818acf03460c6c78286bf08f60a8c0f08dc71d5a0bac171801b19fe33d45bf863506e604ac15b82a7091d312e19b8a5f037a12f4515447b8346080c15182e505be11ec6e3801b048d2b3e00989309463214404f8913101e28c45134617838e16bc07986169463174c52e4a2b8a52169c5678ede83b7076c20546218c4230fa428c913101e27ac02d8913101e27ac6238913101e28c449881f1066e1b8c34c86970d0a153417b846d071e33c415184b91c1e004c1ae8a0b1cd228ac2f5885094630d7414f893b002628c2623c913101e295204fc913101e296a036c06d013d30e6381855a8d5b12f40e086ac986b16bc20c8edf0d321aa43968caa985b1a6434b86730ca239846f782631d952dfe226810306ba1b5c1ab84cb193608846c84b4d8706239467a480f80be203a486c091008d1d9e3b38762901f24345bf8b4d131626ec616870308320cdc0a381c70b5e03cc407880511ab1a641be88d50c2d1ab62d782eb05da0df421f86ad138530b67128976978f0cdc1d08dff1df92d361618e2518c6045c0088013177e217c00986e300221a5c16181170d32318c712833706ba2d345e38b0d16120ee41ab81db10712f1e08b8e3f073e37b25a6c3370d0a0bdc1c7835d169a2d241ab88391902358a5dfcb0b169639045d34b7f96fe2ef2266c4cd06652ef602c89488adb16bc65142f58ada15bc17a4b7f802608125a7c37d13852cc607c8a0d80d228b4506420580b22a8a0d9c20503652bfe175837d0ee52a1e1ab8e7919311a3e02c89508983130434749ff80b22aa2489c91300be37ac52c4913922627fc51ccf8b126127fe4ff8b99002626e24ffc1d7066e11644fcc04705e213b448dc0d511ef0df447b4919874e1a5248ac93d0e1624fa489c90d1223017c52a490d936a004c5ca48fb86ae164c47d49099296004454348fd969a1c2c58648fb86ae39dc61a833291ef1694402433181e60cc2479c0f301ba25c22bfccd30afd13ae0ca84ea8c3f177c30f48d1837e010a275c1d11a76119c1bf8e2909d616e414c437b80d60dea464c1cd1de123160ea85bb1cad076e2f5842d1d5105d60ed817509d522de2f584268ecf1d9c32948a7818e12c2336c6510cd9227e0dc8d1290af149c42b48538a4e214a445c10100de3912437c38508ba0bc2432cc8507c60c72430c45d044d217e6ef8e230789030e13283a9024635b4329865f0185214e1b186990e5a0f6a38cc4c30f3d1b6668f8d088c47168413844a78742103c1e643fd99fa0d6c01e82ed05d611541fe825f0e310f8e6218d07190a129c0fb8e8107c516a629485a9159e1b622eac8b3176d10861d6867d0842) (q (ReplayFast.packedGroup 6 0x236c71482ea896b25b40098b0e88e3104c1f48e8b06cd08461088471063a209a1bdc05500820d74179801b00b2392c06a805f0ae60dec25a801112a112d6020801b0022150c25a89d28ae7017c59f8e188a9b016454544b5820600ec179803508c22fe448b88ad05e1117e179897d1d7600d202ac05f00820bcc0018031006e015415686970ca20164484876315e600444bc405580820bcc0018031006e0d7402a845f002212341798e191389117e24682f31c322cca082c6970cfd015601b803100aa004400c898c80ab258c0098b06806300dc020833706ba0bcc02a800300be106470e848d0d321aa4396805908be12d40828527097a3abc6f68e69073e00c4008893f12de1d0c161885f0d3621c408b838f06ae102c2f58cf30a9a260a018c527066e387434b86850ca21a64396848d006e0d741798a7b15ea393c17b82c300620e3c08b8357081617ac6798afd0a9b10fc74744b595f200444bf445f806e016419b8e1d0d32017c02a83a71c4a37b4223801115150f762cc894286f700dc5964055806e010419b82f300be0dec02c80031c3a1a5c328868500aa004472783dd1afa00c202ac1d700b2040c02f803b127e21b46318c8900aa26043af8d2a87bb255c1e9c01315d10dee0eb8337074e011c06a841908be387206dc56505e101ce02f896280ab017c4bd4037806e041c039810b1c960152039c0371a0e06dc083804100e6392c00d8527097a0f4c21f8c4280e7036c03980371a0e041c19b810b1c962eec1bd82cd002604aa1bdc01316950b366e5865303bb197c0c140db81b600dc621843f1a0e06dc08380411c960b7400d40db80e600dc02f897f021601645dd895101b60b320c1c11904ca036c05d40738ece00de0c18073043607741ee805903060d741798cf3087e074c039821b03ba2ac401b8ad50a4e0dea01bc18300e6086c0ee894b05e60d7401b80131549077602f805903a612d419b82f31c3a1a6439686a908320d742a68e4b01f2077454e8aff1521077619b8e1d0d321cb4354810503ba2a6a2a6c54d0ab304142ad454d92a2004c55444b585e60d746a4803711b2075c06a80f900b2156c19b8e1d0d32106425a801303ba2a3a25ac919127d117e34a869886f707043f24105883204120eec65f0d990416293820680e7060c19b835d05e601cc10d810503ba149c15685470d32045c08c84bd1bda0e7c71f81d900be2d44173ccf3038210fc1e941dd820a077403981d91c962eec06a80f916e20b3608c87630ca6197c2d94105843601cc0c1835d05e60b3429382ad0a8e1a64396811905ce03e40828b4716a2110c0e38c3085cf011c02f81b719e610fc61842cd83ba01cc5d1801300be27120eec07303060d741798d4911b2017c06a80f91c3207744bc8013168d077608c87630ca6197c2d98b810026267201bcd7303ba119c6a08d3b19e600dc166407380be01ca155c39f066501ce10d8e4f055601240c1803b066e0d741798073039e040c20c8e1d18c6389434c86970d521cb43428817071e33cc02381d901f20b9c2938207153a2edc4718b5505d605346cc42e780762ca45b988eb029a34041da837a85bb149c15682cf9c261a62039c21b055601cc19b82cf0832387463182c31c4a1a6408b8bbf0d521cb429382070ab6074e0e98105008d0b3e10d82ab0092060c19b835d05e6106470e8c63058638940098699022e33cc21f82cf01f204144b88617088d0b3e20c8eaf088e32744e642ab83060d74179821b00be3864727810300e600ec1ae82f311b203e46318e25059e004c46f88fd05562d22167c97b130221b4155c75f19e5086e02082f30005060e02082f3091a000a0b1c6f70a0d05361ab879a80db0edc19940359dc6118462181cf032e08040b8871b018e05647894031951a1d8c57d401d80222cb2001c2b50556006c0a6821b14b21b8c1f186970ca237bc08b8c3f03c63bf4342844b033a113c08188170d020e3c23682a30ae6284c00e845f006200d40e68ecf1de20b741708587000612d40c18e9300da091a01ac6e5022a033c52b40318ae601a46d986e518aa1c941b88f06803b15cc0ce84b309623bcc37282e7040600c401a801d022a031c40d80ca803b00fc0348db302c6156442140038ae6000c00e85f5059e36cc50b42b58036053410d82b506ba012403244f186ae0ee46c842b58556006c0a6821b066e0d7415a89f1126e0d6c37186990d2e1a1417b8011071e280c5188a7103e212f46f68e691c1e0e7c5348a190252244c3a642b585561b8c00d814d043627ac00d814d05560ad434b86850d321aa420c835d09e211b42a644f183e2065c23084b109663bcc1788b4f15390ad600d814d043627ac00d814d0436189452d42ab8036053452a821b80be13c415a862d066e040c10d8e1d1c4a106419b835d0d321a5c6f68651073e37bc08b82ab063a1ab2155c2ab1c7e1c0c58a801113410aae4be8b530022076457b421b839e00ec19b819708c238f417882010df602c415582991c3a080c1b88697043620e2316c4f1056a017c0e7833700b2011c316894f0dc612f434c8e0f1532004407c8a888c5b073c02380d500b2106419b84611c7a0bc41be8e1d0c5a201434c80110b5e1aa453f87730e0629ea316c3371c3a1a643548419138618b441681468c5b0cdc70e86990d5210643b9897689e3) (ReplayFast.packedGroup 6 0x17c4480408d86fe34ea036c4c700d900d600d808d0069006e009801a820b0e94260401b811a00c4498825507c615cc00d8521011a00c452e8c63020915ce1f182550ae630ec082c4c3011a006c0188a570e320d5c52f8d63020915ce00d808d0062393c52e43e3811a00c41f1451786ae102c196851689a724ec02d89f4888719f44118117071e184c6f74255811a00c452d801b0a4e110c15686990e5a1d72046c00f011a153400b85d2811b023426984c30a9a15cc00b801b06ae1c646b1869704aa2e7a269c01b0a9a338426941db8d0a205c1c786511bde045c1ab81da8ae715342b9808d0036338400b8b95173a2e5c26183570fce1c646c2871512022e7c5a2855b04de14ac132874a811b15cc2a6801700360cdc5cb8b9b011a149c15680570d32035405c8c2d168915ce631854c8ab30cdc32986870d32353a2a6c017101d0dee1bd89928a0f265402d8aaa89a7005c5ce436d86da2b12247c0f1100911ee4e48737138110862478a5a87d70d5c63842db8ca21a141f58dee816714742918a788037006c00780171732108423d82db101e262c5ca8419016612d60e18ee6816723c408183370c8e192432886850d3230fc6f782111d7e078c08b8b9f01662e7216dc2db172e11ec61d8efd0ca619245ca8bc709a63b9a16dc47b090612d425e81c305b613c63238ee6896b2a9c02d898e89072a9402d898c88f7262c6688471802a2c1222fc9591bd62c2a210c98b1bd62e6a1e9c155014220f21d5c6490b910db602d89b485f72b8c2918ae085cf00c452d42dd9cd21c1a15ac56707190a8e0188a5c843700c44f542118a523cf2069cc7f0a0d02ce1ab85eb0d7e0a8c039846d05f6102a04fc015161501ce1da8cf51d5900d65138031806201cc0e78ee1006901ce01882f300820d7400d848d006a3b8446e805f036e33cc21f82dd08f62e6a02ac35b07fa027c18e403789b6162c1b683aa8063017c03982f3043612341ae8e1900aa00c401b8b330022271202ac05f00620bcc02a804100060ab434c872d0a4e12341ae8703016600444ce84bd0382333c67940b380aa1c0c01b803105e601040018527091a0d7458984bd05cd00c602f821100e601041ae82f300b20ad4246803107a600440598e1912a102ce1ae833705e610641b086970d0a0f4c0088651091a016477e804d102e322408b838f1c3220b4059810300760d741798b291106034c4e643d3866e0bcc20c83610d2e1a1402c803707a62a2c6be876887a700dc19b82f308320d8434b86850ca21234081835d1dfa013440b8c89022e0e3c70c882d0076235c59d8b3501a70ee40a68357081633cc3728d0100de034a153c3a1081e3b64761407380be0a9c1e9807300b2004c4a543d380e60844153805f006a004c059868f00b2006448a42a780e6017c153437b80b62aa2153c03700b229f400889408423084410d4073806e0a9c1bd8019002601ca1bdc2a7006e2c1c02f801113190a9e153804105e6000c01a8037066e0b0c70e8c631c9e045c34f86970d261a1440b838f06f6004c1e9801900be25aa1e9c2f30082000c08b869f0d260e3c1bd8013006e0d7400c83d300be36144b243d389e22cd21bdce4f006e0dec00887030ab60f4c02f899487a710642108ba707a60ee41ab852b081617ac5d6442180be36144c743d3974e0ee41ab840b0bbe17ac2d58bac86f72c345858d8516110a9e02082f30006149c34d838f055a1a643968547022e393c631803506ba08441bd8ba509e22e82108c0350e060ab434c872d0d52156201ac211006a016454a409f99fa113c230877705e100d6153821100aa00dc04f8ee307a6318c01a8e4f0022108457d403585e6027c02a83d3005a084401b845f006a1d6a22fc2a7013e015463183d31dc6084401b801108430cdc57a8aeb084212f40e085a915f90f4e108805f12ed027e15382110082027c15685270d321cb45a2837b88861d72153c2a7042200dc1bd801115f10dee1bd82f300aa0d742b9437b854e084401b801107a50a9e10882a700be016449f42a780aa084401d82a700be25fc22f8c631c9e25ec3f38980854f017c02a82110082027c01b897f03ae0a9c6708980854f25bc4ab8d2b0986395c44c855d0dbe260c11389710a56204a108c37b0422004402c80371509084602a821106f611c477182a70ab511c601b8041013e0ab40098697002219443b1805914f90dee1bd805900be25221bdc10304220154020835d05e61d8c08c8c630ca2151c34b801b078a017c1bd803513a90dee02f8ee305e60a9c54e88730ba9084602f805506f60844238848300221a3a241c0d70ec600442a186550ca2273434486971912205c33f89d9071e208c4ed447184220dec02a80371cfe00dc2a68037066e1d8c32986550ca2197c34486970026322433f8b0b16762cf47718421177602fc59a421186f6123402a803706ba0bcc02f84b50ae633cc02c810b08c6089c2cc847100221234179848306ba254c4a08211128511c602a837b096a16640eb805900be00ec3f38899002225344aa852b08e1166606b81d700be00ec3b180110a86195432886890d2e322433f89bd0fce22644e844b580be0dec0818055006e0d74179857300b212d453e8013127912d6179835d0ae6075c02f848d006e1d8c32a86510d121a5c644867f096a171444c831d09d2))))) (q (q (q (ReplayFast.packedGroup 6 0x12d400140b7807a00d434c80370062000c19b80b710fe02e400a897901ca258a05bc6990c92000c25a8037806200d41ae82f3006e26ec67e800108ce386404681d1032e11cc6924037816e1a64302833706c200c43718037129502de01a803100060cdc05b8951138a00f40c6c649002a25a444180c112fe03941518bba81cb01a400081cd04320e946bc84551cb9030632f864901ca0e9c70780430356030205bc03503a235f469d8467000200c4001835d05e6005405b818d032e349443b86fb0e36131c262848b1706229a0c6c03106ba0bcc67940b79afa000405b8f711e1a1c744b541879a76119c6798383071621ec4df89bd089e0ec42a5417192ee039430841378062258205bc86712a205d449e403786ba0a7c209841d08f6271a018c031106a00d2018c00300620e240c34031806e061c0d38035032a000c01885ff03ea115407880b70daa24741d240b7830e0bcc01b8035032a03540e68d0b1d9217fc10c8e6f05d211a46208ec50ff100de0c38003006e02dc07480ef162902de05b8037030e069c01a81710006149c670869b071e03a40778f0f026e318c1d188cd19fa0e445db40b78006016c00a8a84806f00dc0c38489000500de0c6818702e2000c19b8527055a1a6c05b86990ade11bc396867301e2036461d81c3097a06cc62780371bd906360c3805b000606340748a88831b00d40e6818701aa016c0ca817100060cdc29382ad0d321cb40e184bd0172005426d8a7b087e354c1e44187831a061c0ed800302e20cdc17a80430c8e192432886991bde3bf408b83e30a3a015a1f1c2111c3a2ff45fb8bff0cfa2fba17ac18703b605c4267880d0005076e0b88003066e149c02b81cb0ab5061e0c6818702e2000c19b81db038612f43e380430c8e194433c8def073e045c7838b66843f38d431341f5870e0bd20c3c18703b705c400183370a4e070c02b418d82e200b400181c30086192434c82ad0d71061e0c6800282f711842bf4171806a20d402d817103b62fec6708aca82e305c40bd8d7b006905ee6f5817a827f04fc3c6417b806a074402d819502e2076c277802d00060bcc0bd8da108ce34ec10c821f042e0df41c180810b12061c42280ef01e233845e041878206000c01a815d066e393c0fa81bf0f461e9402b878f0f4e153c0c341f5978223fc2478d671a7905c60ed84ef000600d41798e4f02e2063600a8b2a82e3074402d819508b621dc50f8171031a36bc62f81590406122c0fa84b1045e031c74d858683b7000c01a844103b60f8c2108195070e0bd40778bba8843065408180f117863c4448f84c083b711046008441006a0654016800303b60f8c1c3860505ea2eec6bf842116d10bd60e682f487c7110400182f9802a2cb20edc1db08822fc20edc443006a040c220805b032a000c19b8e1d0d321a5c324868500860be417b846d071e0f8c63183e51e3e040c2208035032a0d742ff846908aa076c5b989230749076e3288def022e30fc0f185170b36076a1f1c65f118206fc5dd85ff08aa0e941f18a9a8887016c2208443000600546318441066e0d745998b3507ca387457c858b0d2d110e00180151515110601a81d1032a35f41798deb02f636842338f01073a2ff21d1c0ef07450cbe084832e884306fc3e343e39c1e06ac65243a591ca2e0c39243a381d22c62151c0f711a105d669d838b0706359c2338174845303c40778bc4823b23945c1410581b2015a001c03106ba04740248065023a041442f8003006a00c4114862f14b508a608280311ed9041608282a2823b00c44f5856d020b00c408e88b3023a000c01a8cfd0ae6040c01882f3075a0414227846105e20dfc114842106ae0cdc1b18e590d2e078c32886851bde205c3408117071e11b464d8ccd0a2d04161d180311146041408e8003006a33f40818337088629d410886970ca21a143b1881714320e3c1c843a3806204744598003006a33f408e8573020600c41d6844306ae11041d185470d36045c08c838f1936284c1c8c3ad07210e8e001811d08860eb401a8cfd0ae6040c01888a514f219fc34b86510d0a1d8c40b8a1b071e0e4601f8d93115a3a7a10dc387054a35fa08ec11d04350bd67648109043239ba173c38719ce3844199411d8062040c001805b006a0d74179805510c600447bd8888820b15cc173400385e6000c72782a307c60bcc001803106ba15cc631810514ca298415685470d2e04642c58a14820b0bcc00183e3066e387434b86850d0211bc17a88170d321cb4161811d006215cc631859914d6226c2938105097a37b41d283a3072116661f183371c3a1a5c342868108da205c1c78651187e078c71280310ae60d741ab880903b610b41dc8d89097a286a2c5c3b903b515ce6be803487c700c41f189ea898317fc39288e51b310f8e0188a5505e6000c018858b1c9e29741798003066e387434b868505ee0e3c17c846d091a0d74016831d00221a7c3498699083200c43bf83e30982109c52d85271075130601a846d004607c41ad82f300061234081835d101215cc2168cf1150e13245c182ea87c711b43bf81f106b6106450284c10a4e20241f1458b80623d6a2b9c5f10db513065008ce314091106293852b14f10f8e39686a9140a28246f684bd1e96169c1cf89f709b204a4248861f08150e962d6844109b1015601e805484ab) (q (ReplayFast.packedGroup 6 0x76a13bc353003e0b142b5831108a21bc421e88c5044109be1a9801f09860b142b583110666118c378843d06e2374c1c685fb095a0e6408982331ac907d61a9801f0622324c3788dc706020776188810306a6130c73b81b502261c4a0dac1370ad506b602f81ac836706cc51181bf16f906b601b8b87006e06b20d9c1bb1e6d06b600b8a40831b0de41df83750c0d061e20783a119963b0a0a7c03717950306060869882770ce419e8ab681c7130c1ab88bb066502de2768e430d7500de2618003000200dc01d805f00b2075c6958e570aba04ec75d8453016e042c47d8d071132321c5d980e3128e2b045418ac31526028c16c814e827700dc0eb805900be00ec00184c3027602dc38a8d071caa321c5d981f501c7000c071413b907e00da071c3e30ca6197c39a8011164a02fc57740379afa00dc261871503aa389c05b4037831a038c05b8037007e000400184c3027611643948abf03e20d6c3bf8c370b22164c23a83bb0a96157c178413b81c600dc0018bb31e4204ec07b8be08277010c05b84c30e5216946c280030c8e192c3558be30686000c5f083a105b60f32071c003149600dc001800f002e0fac0548988806f061c0018bb3006e044c5af813b06ae038c5128a4d04ca06e40d689e903e21cdc7008a5304de0b643ce81ff0f6906b61a183b081c7130c09d83571cee00dc0018bb316be038c05b8001035a0e8c0f8877f1c0211d42f88459071106b60018f210f8d04ee01b80031766130c09d8a25149e293419f83a904ca06e420880bf0236198c330865f0cea195c35981ad1bde0fbc0f189e90bbe0d6c289413b80062ecc5af80b7098604ec1d1803d06b61164394833305e2164c675413b8006150c1f28bea81c7000c1e78037016e133c0d94037806e038c09d84c31caa00f41d683571cee000c5d9800105e6310c1c3845108c613cc2f8854b157e35541a1838f05ee0774343413b9c5a038e26180371caa0eb41ab800317660f3c0718f21021a0e44384870d03ee07fc7008711027609dc38741b3801e005c00a845e806f000c5d98a11036a00dc52780bf0cc206cc32b805b0ec627a201bc2f30002000c1ea8037074506d671681b487ab000c21041b580020bcc0da8417006f30dc261803709ca0f5417841b5800206d420bc003082e000c1e780031766038c210c543002e2e4220bc9e9002a2a0a1e7ca25003227ea1c8c2270ace172c1f3418780062d7205bc0b700062f8205bc0b71afa000c00b8b8c816f0e4400080b705e60f3c70c8187082e0d0c001842108520d0c0018121002624bc4ba8d4901ba266436c4429944a2d0c6a4811901ba2ecc13286d88843000c4d980131721105e679845109860d5c73b84f30be22e0c446418785e63864001870b030d0e461c88d7d00060fae00a801716050e4605b83cf1afa0d0c00183eb0722000c20b43eb9afa361400183eb082f0064009895e87d7262458188ed17210f8e0018d870ec62d821e7c00300be292a1d8c1190db1058e00b8b98816f133c05b8d7d02c6000c1d1c0171541058e26780b700060e8c5d980f70002130c1798163186e06dc1cf80430c961aac01b84e50b4a34641e7403786b607c42618e770efe00f43af8137006e3084121823110390e8e000800305e607540b18abe87231bcc5a1438997060bc21bcc3bf093e0de400642f58be2179421442ad90020cca14fc03f022612620edc03f18f902de05b8acb016e000c0ed805f1afa01840fac94700262a820edc0b713d504de01f8dd3066502de09b805b00ba02dc0e881d70367000c0c3c187125d06ae3cb879309361e620c6c003149502de00182f3016d04de0018136830f004c51240b78c1e016405b81638efe15d4410413780b202de02e8a50806f08f461085b08063149c60740038006003c01840358c062752018c031006a0d7417980371ef604da05ac01512d501565c18d54806f0cdc0018031006e02dc02a86990c9202d40b14055816e015401883c5137902de0018037016e13d409b8103006200d419b835d05e6377c32a8689030d02de19b818d06c204dc02a81030062271c05b89d8831b04dc01b8003020600c401a833706ba0bcc34c86970d0a061e340846d030e06344e241879a82119c69d81d1063a0e0c1c581971c6104de0018015026d058e00186970ca2005401b80550062377c4b54055800600c401a835d05e6015400a81aa80ab061c01b803100060cdc0b1836100aa005409b81c3016a010c32981411bdd02d60e180b5008603547a2897680ab0cdc0b18361081a00dc01886470c920fac02a4163830e00dc0018031066e1a6434b86511bde045c00a81630c92070c05a8ded00860e7c06a8c7b12ed058e34c8649030e00dc0188003066e258c06081c3097a255c021816301aa30b44b24187806a35f40c3418d8182063401f897e830f00c44dd40b7806200d41ae82f3082e061a02ac559136d00de0188003066e00dc02a80b712a60f140d98698816f02dc02a8031000600d41ae82f3053e00547bd896a80ab00c402a89488367070c32480b90086005449f80d51e8a24f202ac035016e00c400182f300a906ae7bd813680ab000400a835d1ef60d744348054816f02dc19b8e1d06d9039601f80e4816f1a6432480370062000c05b84b5129502de34c8649006e00c400180b70356189c4ce41ab8c92) (ReplayFast.packedGroup 6 0x126e24d8ae50e162a32250c03717a1127e55e803715751276566849b86ba00dc5654391861e0bb422682eb007619bc1c8814d04410d7e20c85270f760cd634c86a90e5a081a09dc13b0832000c19a85af038203cc356835f16ae0c3c5b34335802215240e98af082771c0c24d8335066e0cf419c8c39002203cc24f813b093a2a0224fc1c10b5e1064356835f061e2b64544849d87722cc224dcc390b5e070420c80f3100a235470e4499874e12fc33b8f4c84fb0cec17f86510d2e3872106c1c7186906e60dc820d1b4e09f4519435f8a4e0d7a248c61b0a15123e34c83158cbe3ad2170c2e11d9d0b6e1a883151da2007c16d44898772234a243c003148501de188801f1d8201dc162447b8cb63bfa21bc339086d11d60018a44846f16ec274419d86360674230858f096e355c11b889c86bf137436383231db20d7a239c003170d11be0018ab488a7382c2f7444f847a34d2222c0031799110e0018bd2888337ac18882c50ad6007c231838d06de0dcc1958304886f0cf43b6442f80062922214c2c90ef10efe01d83be884303f409c441b8d5e3aca16ec0f10672143c15384d505b90c262ba8308882f0cac2188c928823149c61d43ef8742103c07b43eb823624fa1f2c00313cd04e663d8a2d18ae04e2164c63b059218ca1f1c00317a10f560018a40879f14542be426b8fc609aa128c63b04a218e21dfc0f90e4624321b9c01f06e60dbc3ca800c811317ec688808881ef03dc61e8760876b0e8407884111cd50ec668689b0844b0c6c1128c27058a1e1476084a51d59089612e8eac8127024c1128038875f17a431c43a399761e0a1c8c30f08f20d4c30a866e86f302c4110408d8002074467e8467011a37e21b8cea70e750016002887506aa232a19fc4e105d21f6a197c54f085e1244222432988ce1c02180c05914b90bfe0f38e8c844708d40d582231cb9093e1278c49007e0cca17bc7451b01038665e80e082e301040b84073876e01ca105c20b09d504ae0e7812a85e70ebc44542c781b231d20ccc72f065d05ee1a8819882eb06740bd4149829205d2110c5770441009e1a8802683bf132c0ef413b866e04ea00dc15d003508ee11d8d68856b1d1426b42af847a10da0dec1bd0ffd00161878004855315e43004295807e349a149c1bd0cd10a3e18883288337355c351819b02ed0a2e79687c285132edc1638bb28507044c1464281903601e415a4199872e3a5a0b0c353003e06ac01c86f102c202740cc427f8c7622dc31a427b8c6e18ec2f68cbe81c31b940708c4883e70a3c3d687b304fa1eba0efc3b71915077609381f2835715dc3a040cd80d21c8c066418d852a1ea4141879c829f183442c88490c1620aa09ec1ab027a12843ea413d8fba12743eb41238f6e1e8413c87bc81ff18d421640e381c62064149882504fe20a2071c2d50516206201bcd7d006e053c0ee80e30002077a071c13d006e26c401b81dd000201640098b8f1542038c6a485c7031a2c0c5c98d8501462d0c20d86ee81c707740008059006e004c5508b8f00760d4c0eb84c31cee34ac6b8804101c623645c883471ba610a40884037850200dc0ee80ff024604f44c381d71a0e09ba091c0ff05520a040ee80ff027a00dc01d87e700b2321c0eb8e570266004c4d58973128a048c13d428183ba040c0ef80fe83eb0af474580be83bf00ec6b883530fce130c0eb8e571cee22646a5847f106503fe0ee813d006e03fc0fa8d4903be261c137c0111601077e0ee81f503be040c137818c83eb00dc07f81f503ba016454f810301c6318c5c4424f8b4209b20fac10303ba038c0ee803b1ae20e7c1a980ff0206130c0fa8d2b008e03541278b8111ea2e8409b8b4700b22a946a38123192e194a127c1f5049e077402380d5007635c41cf80ff1cae169420c83cd0d561a7415782bd154d07d60eb81dc81ff040c0fa80ff03ba077c137c4c300760d5c19983b51a5639dc3e240ff83ba07d42e381df027a00dc009826f135226ac4d780ff1c4e26b207fcd4912ba14ac761869901fe197c1f4897284df07740fa8103031b00ec6b883530b8e077c26188c51cae39dc41985cd08fe1c8c2a58371031a0bfc17541f583ea004c137427b92e6265c0dc8c4d1185038e261803b06ae0ccc0a681d71cee038a127c05903b901163f687f3008a1e5c140827b05121fc43fa880b049e0aca071c0e305e506361a9818c85e7139c62d874684ef03e402341f583ba04f40098353098639dc0eb8277007635c40818353098639dc0eb87470b26139c2ae85d701c60efc1ba860706e2236406a85a500b20e7c175837905fe144428681e30bbe07d419e8e8d0ca6195c35486b505e625e44e08b6502460fba179c419079907d64a5893f129a106408d81f484ef139c081813684df00dc09e89a683bb04f40ee898b03ba3d8a0fac3390bba0d820eec017002604f449840998c0e026209ec05b00be04f47a98b8c835b1064562413d80be077409e8103035a0d4c3c583ad04820b142b5838506fe11442a585b90be2395c0fb8e00827b06b40ee878b026607d4137801f058a0c44193837f0de235c4256872b027a1bf2137c78b064e35c41888dc5021a1c4a0eec1dd03eb040c13b41dd835a07d4081835309860c44285843d02f20774243420f8012127a0fac1ad020609bc10781f484ef09dc0d642db9b8e))) (q (ReplayFast.packedGroup 6 0x2e1e0800b00f2031c0c681910286068617c8a5a82870c3c68e809b10fa11f43a2887502860dbc0d08db70731063608b83c101d606320c8ce511656005452c418d8d2e1a8466d866b001e27dc20c8c2e83030d54012803d09de0d745b2842700a61eac09f8135047a0b4c3e984fb04021f2a09fc2430136033e100830a818f01e405583c1022a03ac1aa80250e8a00f43748f5f03da07ec0fb8c49027e0c3c68e809702862eec067828d072e031c3ec816710c1050e187887508b20a4425b413f81560f0408a80eb09de0d7401381f301a3348419980d10a0a10b418583930f8a29ba068c06d080e0ccc20483931ace17e43e285bf09d9033e1ae8b65084e115c3bd4079878203ac08a80ab06ba01e4094812716ca109c3bd80530f56029422b80cd86aa1d1401e83c101060344199806f098e359c6e882f106fa159c74e87d1051102960938129067613bc1cf83bd0bfa1f4c27b84f91c41020e136859f049d01e61e080eb022a02ac1aa803d0dd207b40fd8027077237ec067402787820d745b28427027d002e0128745007a0f04066811302f2009c187878710fa34745dd847d014a0e5c1c9814318a204bc6db819100160034175807901060784230828081070a340c682e50bb1002e1cb830f0016371c2308217010619ec3ec4143977621f419d86e903da07ec0fb818118920a3410b8b6909322e6a052c35d16ca109c3e04027878203340bc811309de02940138c51028606e40f9cbbb0676003c70e8f41143506e601e8025001a01ac1e0817902260d543a28239027a01e41fa8147037207fc20c87b0828731441aa80250e8a00f4005885b1da60c2c200813d177635dc174833308762e0c2c98143001604b46db80af02ae35920a1c23102b6085c3ab81ff03e504f6036823902862e0a013c355004a1d1401e86e91ebe07a40f681fb03ee3124013800d00d606e45dd828d1e0209f424b8c1f027909f60078a70837308e43e28f7e804f002c42d8ed30616009c1c9824707da0e2c1748df90eae2eec0ad828d0a7e10ec65b8f0106660a1c09e83f307fe0aa42aa8c1c814b0f040bc811306aa009401e84ef014a00342fd830b037232d411e8201890a154c15641b986aa00f427786e90b2a14141564193988a0e0c1cc40cd89de033406a80cb0f0e1c7a065cdfd00d200940ed835510b60c2c6228383073208fc0928d3701950336277802503b603340c9830f10fa347423e8dc70b1e11841c1808104021c9c1cc823303ee0bda0c9c19306be3d442cf850a832700940ed84ef06aa01a41ae800f032605b40dc8bbb05120df41944193804a076c277835506760f045b2800f00d21d140ab819305ee33a40f681f714b6119c05b419383b6216c1858069046608bc10b8193073236842a083bb1c7209f20dcc4ef06aa0cec1e08b6506c21a8433586990ce61aa40128745007a05b40dc832906fa0e2c1c183cb1ace0aaa0dcca6b145e06e4253432985e210d41948c67010d05b611982311ab1033601281db0e8a37f4052830f10fa347423e8dc7087231140448217071633a406640a586ba0f042138b6506aa0094224885b06161f2c622808905d205b478087c90ef61f3c052832e84fb216c1858361071e1a5c348800f0c5229aa088c88704fa04440e984dc82230004137888704fa044419d851d08323b7c34c86a90e5a081c557411189ae0f0420c8acb06621e1c46c811109c213541a88e4b039e119c69d84f3010239740d544d586760d7469d837d06c20a2426a86970dea2a5a270c33b09ca13ac27984e1158d13ce0eb803b06a2139e036823907160e0c6b38dd109cd13ae5dd8aa909322a6a272c8ab1162126445744e1955e07d454a44d789ae13760088a8489af1c2c56544d5830e148456444c39bae142a260c6c509b112b675f8cc91385128e3418ba689430e0c51443e38a3a23ba137c3e304dd127e51e8b99093228621f1c71d001e0164520426f84de000c55a851d063b0cec180cedf05ff1a5c32882fe8587180c55a426f86760d74007800307c60c7424f8d41156a0c04001844b09420b0c385801304dd0f8e1f183d508b2075c4fc426f800609ba250c0131445127e0018abb17b2291c29080130af62e2c5ad8e4b002203e458f449d8d062eea180c0031ca22f3a09bcd67026d0b0e0098b40827704ec161800f06010d7e0948f511d8e36f437442c3827607c424e849f033e1ba402c8117001e0b0c1af8a590f761a6432f8eb514250d7e0948a56858707c43748117004a01640cf835b0672387434f86970c7a1a44499838f061611b452c852706be289c20c86a10cd63b7424782c2893f04ec007805907a912761ae803700b23a6224dc35d0941103e19c840f0c5111e60098a0a84d711e41a9830f087a09aa23cc357061e19bc23c843d072e0e4c3f1850d0b6217c40c88cf5096509ae18786b704d50e460e580f686bf0614251413b8276221a161ca1313fa225c0728853146d04ee09d82c31c4a1272161c13b1c4a2b340088003156a00041c88ac906be2a140e98aae8277000409d82c316d60d7401b8b6885870044381835d00060b0c24f849b17ba1c2c590449b806e2eec4838b1f01e61b741be838b0706373c6c98bd68587126c1618c63002612b43858b2e895b306459d8bab06a20a52161c35d006e0b0c631811700262efc72580f91659) (q (ReplayFast.packedGroup 6 0xb8c4ea830f108221f41778cf519fe15c2048c1490121027602883c10002033c4e789d905ba149c4ea8f7d0123005c4ca4067810a0d543a2803d07820d74048841900ce02243fd80b7074e027205bc17d12fd027601e874506aa0cec03384a1110a25fc05a85231ee6276c1878841031a0b8c43e8d1d1326027423e84770376114c2e18e6b07ee18d41be84a505dd02d606083648123021402483c106ba033c0448743083222144e6897f0236005c658837b0cc23df434e8cad13a502260be8938810b02144988977002a256c0df86f509e102160448419078205e41aa8745007a021449d8981134a0e9c1c889d904720df43a48e6a810b10641e0817906aa1d1401e835d067602140be897f074e0242042c33b027a1e1c11c839f06fa0f2c24a86a70a420212052c0b5127502264de874308320f040bc811306ba02240be833b0e860242044c33b07821e1c0c083610dd21a640fb869480a70d74000800b00a20d540128745007a0f040298089016e1c9c09486e903da03444de835d02fa029205bc051137a02dc1ae817d137502de3c38089126202dc09b852102b502de1e08efa81130d54012874507820d7407d88e501ca076c76384191b8e21f4185830f0326109c0a18089188a08fc7af8275053a3c0417485fd073a053c69c89d680a726f41aa83c1018e014c09486e9091207b40414053816e014c052c969002a24e2029c3c1016e0454075841907820d7421380cb024e014c3d580a50199032e1aa86e90f9a07b40fd81f70a42020c3c38123134102de01283c100d2076c06581291ea237f405b849081970d740be8419004a076c19d83c101962eec49c89cd01e606fc1d0850f1cd63dcc1be830f0b1e04fa065c02503b601a41aa878710b6032c185816d016e049409386ff0732055c1c18328816f0d543a286e903da07dc04180b71ba61d4a0b6c78706aa00943a2816d028f07447c04091878224e45dd897f02e20a82028c00100a2221c4a489bd039609ac0a387030122149c712897c828f0cf44de81cb04d6051c20c83650d321cb41ed899a81f30d4c07c86dd1662011c1c5832d077207dc73b851108fe0efa0e5c35d006e26ea0dccd3b11ee3da20c8c4ab0c7d02e605c8976828f149c4dc40e7927609ac073411197762694293826b134103d60e5852707de272a073c9390a4e24da028c88700a21c0c07a819101cd03d638187870222039e4a480918af625da028c887067606e40288419012214747b98bbb12fe210407a40918122039c19a836481cf0f742bd8970812325442bd897e80a3221c0dc805107821064048835107722cc42778f73061e0bb4175844d098502460a3833b06ca1a6439686a903e5014604880511286253449f89510b5e039c28e82a680a302440f4851d00a227320f4c41906760d9434c86a911e610643a183c1079a111c2d78c3b176d03d624c8992812302444a1894d12a203cc14d409188320cec0488201061e0bac1be81e90a3a2eec4e6896901ea18220f4c41907820d9434c86a9040e07a2100c41906763dcc1b286990d521cb41004207840e223c076858c840f03d40c383d10b5e2732100c99b083207ce10389ba83d3256c4b28eb312d1024601d80f9008e02440db839f110a18c44e641b98f0e26e429089490832236406a833b06ca06e434c8d3b0d520df41e885a51ed106e619d83651316266c34c8673113d01e609080790c7d068609083ea832314744dd415b802a259a09dc3651aba1a5a09bc9b7030e00541be80171a762562088c521137102164d086f512f901e61908e7c804f10f403c400b8276044402c813b022209bc000800b06ba04440be8419000209bc0888027010a02ac27783c102b61d640878137022e06840c8830f0f0e347422b83f90ef50686350866b001e3b744fe413787820d540128745007a0d7437481ed03ee04da0adc35d000209bc088802706aa00943a2803d09de0f0409487270dd207b409bce9901a31e1c068408586ba04440be826f0222009c00083550e8a00f474c806783aa139a013c35d022205f4000826f02220cec2778067015606841e08787010a1d6408781810dd207ec01340858f0e0d540128745007a13bc09b811703221a5c348815b081e0e3c185885b001a01bc042415b801e295a09bc355004a1d1401e86e903d202142a28595061615142fd836f1a76056c006408580f23c52033c35d0782109c5b280cf026e019c08b83610d32197c0078eb51435019e1e08b6506ba109c067813706aa00943a2803d0dd207a40f681fb03ee021468e830b061e16541b0885b0a7e1a6400682730d52019c123821505720aec06a85a5001e129c53540858dd207a41e080cf06aa009401e85fb001a06340428d59073205642a08375099906361878841027f371c43e4085812a00f401285fb001a1ba40f483551ebe0f04224820f010a0ba42ff413786aa00943a280e501f6076c0a18275026e1ba47af859d04ce08cc1218dc703f637cc21a887d0a6a0c3c2c48d39073a053c60e40cf86aa00943a2803d0f0e0524224818d037204fc09a823d041e00342fd80ce83730d540128745007a1ba40f4820f001a01ac2fd8f15052e0c2a0c6c1d50e8a03ec0a18c7b1ba6390a0a1c0fb024a04da005c0c7001504de1aa80251bfa076c0c98d1d06160c3c42d40c786ba05f203cc463026d) (ReplayFast.packedGroup 6 0x444638aeb097a07041e38836818f0cf45b380111b96031c58a40e7867a2e6429383630d2e19446e5801115d1035e1a9826b0216016407c81071886341c2718e4b087e06dc5cc855b0a4e035c54781f5154d035e19e82cf06c5032e00989ff0076074c07c80d716c6032c45e8ab103ea2b4406dc14d09420142065c0cb1769035e5528b470ab6032e19e8dcb018f14bc3294021800a01640104079844e0e1406d4021800a002c0108445000601e45e98003156a0134001810b06ba041c7bd88d9093a2e2a03cc00317a60114026c011018d01166218d07087e06dc6594021800a002c000804d00f200840228acb11720822022c0450026004453e40458216041c62187751a0e100c46c8e4b10062b7c0db81fd0256033c5dd8271030a0112010c10b01ae0084065801c8043035c010810b0ab61a0c31040d78216041c3ba88d91c962eec05d8c01094630ec34180cc81770d442714079958a2fcc07389ff00f22fbc5f68521187501e648784f317e10136026843701ae043405d802100f2073c7708111150a2b1c32e8a948223147461d83c50d2e19446e5801115e901e625d810b02220f1434c872d00f1044628e8c3b00262e5a05dc1071886341c725843f036e32cc05d410d861e1dd401082ed087e042c65084bb0a3a04342ad8aa3158e071c3b2410d8a3a30ec43740d7809a2fcc5628b651d7e1a5c3288d8717d901361a8804d0216138c01083510216138c1f184dc8177004c5ce40799592156c55181c710ad01365f983e3158900860088b2e800b003c0058005009a29541ea835d006e296c1ae80010042067c0f886e90e8a00941ad803d00f229642938f8b19fa3bd437383670d321cb405d83b303ba04941998de71e5212e41bf806f05e21904006842b02ca1be205dc9fd1426197452b40798dd21d14012835b007a0e1c62180791f1633f422a82e70bf6026c052c00d02ce04d43528ce480f30e1c1d980fd054a360a010c35d006e296c01e8e55099212e41ac81f10dd204a43a288ad112a067c012835b0176296429380d719fa3bd46d189a305e200841c9843f0616140c748840d00f2169405282e10219035e08b84c906ba00dc089830b0a06035a05dce55099212e445683ad022e0d7401b8c4309421dc4028843f1b860f9c1f080d5081a2964293847906ce1a64350872d0cbe19ac26d80bb02a609e45c2404d87aa000452a826b009a22cc4f5404d86ba00dc52d8c6914b227ac2508c850a4e0d4c1d6833d14760d8c0f186970ca2013408b8c9b0afa044467e8051197617c4733840a82230cf46e5847881d7224451b4005800a003c1ea40c780062c6a002c887001603ac063800f000902361aa8025070e310c622808d0616307c374408d870e31143758111061500be19d8d2c800b00043a28a5b011a001401e83550e8a046c093806b005e2972093c40d040a17140938370805f29644fe8a270a42028c0174127870a0dfc7148d5f08a23512035c74506aa009401e838718863e1423184511abe01ac006816d0651046e002800f0235048e00a8b2e82370d5401e83ad06661d1452d806d098a38a469d82391c36048c08b812f025217e408d80d79d2210345138a5913fa284c0c280a301ae190a08dc3ad0235048e1aa803d075a0ccc3a280250dd207dc282830b07261f141a2411b87260fe46af85cb07c1001601e8745000a3a62011c12919fa0eb43a28355004a00f41c983f905fa025c07a80231af20ba46db85570e0a0432089c3ad07260fe449083e10b9e370c621810c8223310c2278cb481eb368c2c983e0805f191401740c7801e031c52e40eb801e2952073c78717e1034e2e88c851886042419f40d18aee0c22067cae50a422b7a066cbab0a422e62065cd7b03a2119c0468f691a66088a060c2fb0a4214ac57340b793e214844fa40b5881a17143998d450e9e38a47b240a587ce3e0c0d58ce6813b104c5fc409988263022048c38711d10216680899e80f313041b340519b4634041c583a31705002e005805100a5019e328807880a7000c4d340518016014402c800b00a20d740298037033e019c04889bb1262021404c409180ce014401281f1100e067c1ae803709de1d141e080010122128409684191262072c04c85270a5225f44eb83a71012178c1c8848108fe32ec0888db70d82170c2c0827e8133106401281f1100e045c05289768123019c028802503e2201c08b819f000210640488099013a25ec4e58527014b123c1b3409d81a612d204cc025100e045c1ae8037139a25fc65886610d3a0af2048c02503e2201c08b835d006e13bc49a892b01ce0ce43b7406780a200940f88807033e0d7401b80010252019c49889bb136e0b74042c0150a4e259a033c02503e2201c0948125022e067c1ae803709de0d543a281db00ce021407d80e51b8e064c185408587820214191888f0742273407a8c90810b1064042839102220b745db4085939a2eec06982a280cf076c20c835d006e13bc49a893901ce0ce41b286990d2e1aa43488eb3081e24b41c780e50131014e005805100a6019c04889bd08320d7405b83a7010902463c380a51262106419d8977002a259c29080b4810b22144dd40678002014404287450782019c49d89810ff60e9c20c809d094202444ec81c31dce39ac325864906fa1aac34c875119b20d9c2d289dd0a4e)))) (q (q (ReplayFast.packedGroup 6 0x2240e187648113180c568407d8a3a29844f681210b0a1c8201ac045001601f401a8005011221740e180968113001442e805f005a29b404484d2806b00d4049809703922ea45cc852705b9025e0788ee7007a191c32585270d56305c0c88ae081270014188801f034600e4050841901e2001401681c31dce192c6538151011a048400b8506811b005c5d44035800a017c0168a6d09a600d4044c41114e501f603e80050016011402f84191d7e1a5c52b806713d501f628e8073838600f201ac419086e040c0028311003e034401681a300be00e453684d3014215ac090841b147e00d40a886670cca329c35481910d7900d622e844d01aa03b406e8a07143a2d3439181388017002c5f98035008a01c40db807d0016073411480430c961aac01e852700e62b845e4807f867a087a039c419000a0c442c7837d1386022201ac07d0016070c0028035008a3b9c3238c29007a149c03f807316ee3c9c5704073808a00140818035001601f40e18ee7007a01fc3258ca7083203c41a88c930622007c1828393072e133c068835d00e6068c01c80a102a2055408b82d5011a23e406f84b7087e33d430e85f30b4a03fc204408d800a0c4400f81a300720d446498dc7060a0e5c081803506ba025c08780ad001a014c216871680ff001429385290206133c5fe83511926371c00f81db06220c141cb81a3007202b40298c04807b106401e407d800a00d40058a5c80a7068c1a88c9308ee11f4188801f060a0e4c1cb80d1045e3c6c2c1818f096e078467a85c30bce0f5a005c07d0016011402981b7039201c403f4053808a002c03e833b000a0c4400f8351060a0e4c01a8053198a3afc21f869905de192400b804301aa01fc0ca808905020f2466e408980e207342ad407f8c062a9203ec00b0a3a0cec25d800506a2324c2368035008a32544f68ebf0d3e1b3c03ac1e709fd014e30181ac80171474005833b0386143a005c053036e002c038c0050622007c1a88305072e324c08181951b1601ac21884611da612140b78231015a01fc162406b8622007c1a8830507260344177829902ee01fc058400b80a606dc19d84bb0a3a00141a88c9308da00d464a8ebf0d3e1b3c27e85df09fe1a8433586990e5a0c4400f830507260114267835d1b8e01ac01f83b903b6002c006814b085a3ac4204843f022e031406482ef03123a7404982bf170901ae75f8697099e1f8402381a91951011e0f389e0801700141a88c931b8e014c0db846d0976147419d8035192a3afc34f86cf09fe078c34c872d0d520c4400f830507260e5c267803f03b6003400582ef087e12a42b08ef11709002e0db84cf000a0df474e809300162e14171804680a7001401a8c95198a013621f856a808f0aec03882c0808b016c002403d919e3b9a01ac311003e0d441828393192600ec17682eb0ac612a41c6803900fa01d40bf8046805f01f4175402589420edc0284021876603f4506401d8ca6372a005c41909590016002800b00a500660f181ae80170014005835d000200744da8021006e26ec1358059021600640e78ee11372156c4a489770a4e0cf42978e86803300641ae80371376041c7258403021602ec4c5855b12ee0a4c4db4021803a002c00289b50042006401289bb10f60822012c019039e01644de8ee1021612ec2ad894912ee07040f38265064a06c2011c119017900664b080191315008600e800b000a26d408580bb08061d9c02c802112a227645dd89cd12fe079c0614021880601144d289cf03ea260200ec00500160d7400089b5004200dc00e8049005e181413581f10dd224c401289b90e8a0ff477a8527006a104c20e89b7137e008c4114035802a0d9c34c84bd0386192439686270086136c4ad80d9087e255c38282f6804b33f43a28025007a0d4c1c38c43056a115467382e71bce0e541bb84a1014900be49880490a9900764da8931129209ac00a835d006e258401a89bb067a00744dc40218002001400589b50042154449840218eea00840268035011202340178d7b00d602aa017c9d912fe00bc4e6809d1ee60ea409d40ab802e2502046c38706a202344a4803d0e8a08e2046c0350eea2764441897f12a20cec7b9803d01b21dc478f805681130e1c4318939125235ec01e8355047201aa026c0210eea0d74267804d0112149c0558c43087e1dd44a4808d01aa070c65980570672273a055c4a1075a0d442678c43087e1dd41c380ab007a1d1419984b91e7e070c07a84db081a331a055c953038632ca044c9d502fa253a026c929011224ea010c77500920cf40108035126202ac6bd80b9009a26e205ccd7b006a0e1c1a883ad0482386c069873d12ee261408240ab867a27644bf89d30fbe3942026c04d1ca226f2026c0491c3e068400b898e80430cf43ba8931004200d607e83ce804300d400eceb701721a62002c00b000a008400e804d06ba00044328444803b0084002800b003901e6454804e803b01e405180ab06ba00dc00e40ab86ba00dc0838e4b00262e6a051c35d006e2fc203cc00104d60164065810b0026035c05580c702023b8472581ff1732156c03c85270efa028c58240c78002035c08580590076031c55181cf10a2039c54a810b0ab60704132878081cf188c65e8cfa818f035c1a9826b021600ec19e80e71c96031c29383630d321a5c39686511b96) (q (ReplayFast.packedGroup 6 0x11a005c00500be000c006800b000a014c0118835032a00c45ed402380a6003400180050016008c6688a5d001a048a029c00d00060014005848d00a606545e980319b8a0b142b58c2708aa00c2029c48d001a00140178bd2808f00342214023805e2f6a006c003001a0114002800b00b6017c0298d7b0152019c023833b0366008c1b0801705fe2a7a011c9e70046283a033c00b070e011408185d103aa04241f38903060d014e002800d008a002c02989030415014e0068045000a017c520804b802a005c5804047800a017c0818bd5016a2902022c103000a002c188801f1b8a0b140688e2906fe22842dc856b08a20b146f58031184e07f427440318622011c0188249012a08c424280768063007c76083051a6a0cac018400d801a2f44006800500be2904002805b05850036002800b058a15ac21f837f070a0c4400f80d100be37140d3833b001a00bc0ca8d8b08aa340402380451b7e05bc0db81ff00a6019c58b80430c921a6475e806f06ca02740258c0280df148400a8b3680cf093407480ef1621014e00281a700a6331452d4053883a1b9c52f804b8b6a08ea022c1cd0089011e7698e090f290116022832b06a21e143ca8ee507bd011600f83051da63b94124402f8ad6238420b882e801b002c0028835001a00146e2801708e1003600281a3184e002c41a805f064e37140d3805b14b60034206841d0dce05ec52f80530159003600288350ad610fc03d8cc4801701140058445005e002c19d8005001a37ac025804700ce000c5568ab90a4206fc28740478676011c005806d8006001402f8a408097002c006804b00ce000c45a80151502005c0a48a9e80cf002c006804b000a017c1f2404b800a017c19d83d5008f03c400b8301067600146f5852103722e6201cca35002e2df2006c00d005f002c221400d800a017c00685210a3a148c00580050006291c55d8bdf005e2f6201ac2d505be0b941e9402f83460c6c25f81e7002e2e2c230858f096600bc0ba81b71a623b9a017cf7d119220c4249400d801a009e02f8004801b002c001831d157601cc4f3400b805e003400280270016350c01c8035002e2e9201cc005005a005c2414035800a350c6f58035024216140238720806b005c5d0400b805e0034002805b004e10dc0058c091826026456a8121006a30342908e1f06c900d6002805b15aa3024090885d0dc22e8a017c035001b009c005802f001a001402d802d00720b146a1837d0096141c56e81bb0769012e473808c80732b9460c803911cd0036017800500b6009c21b81030622007c068800d1bd60a3c1628d4306fa012c033852101822e6456c821d076a0714559406781e2061c00b8aa6809700146a18deb0602011e2908162801b00bc002805b004e10dc005800d008e2b6c0678edf0e621a5a023c0f10832001402d8437003e0c440238d8b01420c042908c1500ce048462940478096005c066400d805e0014005802d10ba003400b837a80730df4162400d800a009c188801f034600e42b580a110ba1064017805b086e002c08180d106ba011c0d280a7084e089403b847d0096148c006806d18360b1c5bd406d848e117422686c1059209441d7820305662e0c67a85db056e3e22006c00500b610dc42e804b0622007c0d280d1034600e4053807708fa091c006856a80973b7c34b801700ce2e9a006c03f094a01f46e386c1001a0ebc0378cf4808f002c002802f10ba005c04f402f800a017c52e8027000a017c02d800b02060c4400f80d1005e37ac162837d05da114402389ef016e061c07680dd01e6277c4f0811d13c9011e002831105da1144162837d1bd6040c00f80d108822e0c0238cad0d2e019c52b404794d20e8426886a90b1a03cc36a88e5147900be002805b14d612bc4f94027804e0014188801f06a20c141c9810301a200bc67b804b00d900be0058c01004f00bc01380350676001402d800b1a8601c456a81b7039a079c5e18c2a805f009c01a80050622007c1a8830507260e5c649805b0016040c0688075008e0a3c2208cf7036a0bb403684a91a6a00e411e802f02622b147328017168d01d60028deb008f005c5d1403592220012013c005004e01c40db800b00be00d40e68d431786010c32686751a86016c6898aca806b00146a18a5a804f009c19d80750a42058c0028311003e0d44649833b004e01d401a84a900720c141c9810301a2116422e8cf5094a00141a88c9308fa0c4400f8305072e017c02d800b02060344023807d8a46005c5d64075883203c40028311003e0d44649805b00160d9400a850f0d4206dc00b866b0ad612a401c80a102aa0b5403a8c1f040501d6002802d08b2117c16d8aa90af62d2a018c23107bd009e002805f192a0cec188801f06a20c141c9805b0016040c06880310a46148401a807514e229d41478027043a127a03ac0050622007c1a88c93001600d42548039060a0e4c1cb805f00b6040c068845908ba11f467a84a50166011e36085e700a618d405685b70b2e0b6c5dd81e102d60a0a01ac56b000900c619d8005192611b4188801f01a20d9434c869f0d521b3c018828f058a06d41be8773008e3162018c9f3097e01d2005c00b008a001401a807d18162b5c0448ba510ba00c461d4089806a01f4002805f002e299a03ec035000a017c00580450ad610fc03e851d0976) (ReplayFast.packedGroup 6 0x2c01b800300b600645654003804e0f0400c801b000a0d740d3800b006e000c188801f1cb60d4c37880d119260e3c00681951b1602840788419056200b40e6856b08d23104011842d005e30541c98085076e17c42048117002a054459b866701ca0c545ba402f800a000c188801b003e0d740068d8b00161bc401383c1034e00b40ca80d106a6324c0e68e5b0ad611a46208023067a006401b8015165a03945b48c03089614f2016c0270832006c078800500060c4400f835d001a362c050800b1cb60cf400c803709de2eec0168927124a2034773850f0c8e192c3288ca71dae05440aa811f05b20b5c29686d104560794027402d86ba002c01b80190036009c0028003003e0c44378838f0562010400680d10782069c0168bf9053e036a016c00b0036009c078800500060c44020801f001a362c0ca8e5b078204543c8808b0515009e0018027000a00340ca8c27034e002c0178029839a010a006c35d001600dc002800d0005009e00c80a30015000e001800b0936006600d8005034e016c0058027003200c4014826b1efa000c00a8a808053001400581a70036009c00c8031005a0f040e681950052016c45f81c3000600f455c85290622007c1a986f1184e2b8c649856b1322008a016c027006207340028195003200a40d3805b001600b472d8c2700862b4a018c00506ba002c01b800d005b001402d846f003300a4013801b000a0d740d3800b005a0cf401883c1006a05740ca81cd00320c4400f8e5b06a61bc40688c27192615ac21f8469188212f40e18023085a03c420c8a2b0c3a207c3f585ad0495008e23f835d05c6008c7784019804e00d40e68005032a00c400d8003005212f40e18ee70c9a191c33a8c291e4e00e40ce80191de100e64828b5901ca005458e4035800a0d740058037001a00c400d835d001600dc0018f0b07563b9a018c029004e006c002835d034e002c0188195039a00d4188801f1cb60d4c37880d1184e324c021856b08fe10fc23484bd0386310401c852918220b8c46480238a1218e4011827e807300e426d4035806200140018029106a2f3a018c00506ba002c01b800d00062f3400d8003006200a600d852700e6011c002800b00520c4400f8027034e00b401a81cd1b16010c1b640478036070c25e80050052149c01c804d09b5010e00f83110de202541a98c9308fe03446e28cfd058a02b43bb80091dc900a6014800500b611ba01cc33d0d961b24327869f1cc6010c0a083648053009c01481cd000a065400d8003067a149c75b86990e5a12f40e184db00ae10fc2ff8d5311022bb2014c01b002e11ca013c01b000a016c1ae800b006e009c72d8029008e203402580391565012e023801b000a002c0138e5b00520cf410f8bb8808f149c014801b10aa156a017c00b000a396c00f831106ba069c01b802f008a362a014c0290016009c002801f0622396c0d380471b1601145f74047800a0d740058037001a009a014c0050016009c72d801f0622006c0d3805b0a4e00a40e18035032a362c02280471562308c3134047897a136c21f82ef1dd61fda014c55b000a009c00f831100161bc400d8029006a362c04a833d0a4e03440d380450c4e193432486c90d320d94108840d17ea313c36085a504f5011600f83110de202541a98c9308fe03446e2832705da33f416280ad04421ddc3c2822f18ee132c2f8808308120f642d14035800a002c72d835d006e00ba013c01b000a016c0138003006a2ab40e180398832087c18f80f6806b00d400180050072011441a8bb0808b006c19e821f004d00e600d8003004e010401c807f003500d62938003004e2ebc42a801a804f1114001800500b62ad4002801b0006009c41a8bcf006a192434c8eb6806b000c3138bae804f006c00181c3004e00c60188c85009500c6001800506362f3a013c33d0a4e000c00b805701de2df200dc35d001600dc002805f14b60014005801b00be069c13583d48037001402f801b14b1008e2e18393084d006e002805f00b627ac293833d0016008c002801b00be3254018806d06ca1a643968697003e0c443788195184e02540688027039a069c25e857b1d56284c52b80e5072601ac0568085087e084c12b82691dda1362018c00506ba002c01b8047000a017c0118c9500b611d401a803113cd00d619e80031d5e288a013c00500be008c52a401b800a017c005835d006e296c002801b106a156c002805b00be27ac002805f0046295419e885314b1006e013801a8063278c19b8eae80370d74005803714b6008c64a835d001600dc0f08005034e00c4135831b0346121c00d8f050b5e01140018a230366014c01a843f096e3be43158810806b12f42d780f30c2e137c33386c3006a19c46c6820280a716bc07987a90fde0454029843f02be0bbc040881480a716bc079800506ba069c0058617037a199c131803501c63be413f4031800a008c1ae800b006e00c4023c353192611fc4174045890e10641ae85d9085a212c294842e8063001402d84870036000c4f38a4514460cf4293820c8037288400d8a34804700140d3805b0016008c67e819500da0c4400f8dc5064e0b142b58353184e1bc421e837f08aa08843c282491bce0fec2f8822f04a61bb4004840902de0f640e6808303bd008e1ae800b006e0014036800d9cb600ba005c00b008a))) (q (ReplayFast.packedGroup 6 0x35f47c540018012000452c82cb002500060f380130692002402786550d12194c3398897112613bc1e08c8914820004280800b144e131c041889f0ab5004e009801580120062009c0130072017c03540138026074c0f5401380260d2400a81e7038201e200ac0431a92075c46c81eb04ee0354009834903ce013c329865f1c0e012a006c4bb06920072005c30d00190026004800a801b003467b40098012018c009400980c6021402180170011002e007801f10f621e400a8961010a26ec0a3800a803f003c00289bc800312343df8001003d005e6f58031002200d46a185f7005d004e01a8011800600da004cc250059001e01180590032016c00440058022001c001803700c60012008c003006e018c03e800700c23e2a003c0031afa00dc0308a5b00c6022a002c0171c5d000e001800f000e000c002800b802e262a004c00f004d001e002800300c6005c0164005800a000c00480630786002c0078006801b0e0c1754007897a070c4da89b9000e3b9c2d385251919002e25e81c300c6003c4da89b71dce18fc3234009800600140e1806300121a2c10d800f134e1ff44bb4009801e018c2a84005800601040248065097a000c0e18c61008e001400d80f11dce193432386c9185218fc01e800b001207ac2d7808709be012c21f80510dad00260ca8c61008e07340198ec9009600243fe80db005d00166308029005e1ff4025800506ae0084005c015007100161d98049002a00e41c38420800700140308003144e00140318ace800b000c00c805f0025000e00180610009001e4df884f008a1ee2002c4bd00060f0c52c8893112e0d3c00583c1099e01240318005001a01d40038a410686011400e802514be284c02a852500561b0c075400780c6001c03b400d80c63d9a002c08914ad000e0058019097a3184023805f000600f41ab806d052a00140ec804b00f600ba001c05f1c9603546ea863f00061a9c0ec80568017002c030800b00760c64186803f099e012452a8931002200344fe403b8076002c01f835706d500ee005803f083e0512005c03f06ae133c0238c610032006c01d8ee319fa07ac27180730072012c00882cd004e0d0c005802e807f023401f860f00c6018444b8a5714aa24c46c38cfd18d2194c04883871886197c5098455017e339c51b83e10b7a0e0201fc08d081a0f0c1a780490c1e018c030893114ae295452c8d87024210943298a5f0cbe149401f8069002204cc10d89fc807f225c64282eb13fa097c01f8080811b00f400c801b068e3b8c0f582cd0096073c770408b801e26ea01bc037008502261a38d751a1d01ee03d81ea810f3c5c5b6408194ae0fa4509407d80c224c203dc34316d901161a785eb0846011202ac6851ac6205c196805480571b5c26480fb08660e94015406986d21fa2019c069007e0e9410c876b08aa0564019817280e70ecc19984c900f60bcc65d400d875a107c1a783871886024418b818b1b2e1574369800d104610142f88cee801b026c098839b001a1e2202bceb303d5002e0058e5b11c1014626584c9071101163cf8d5b065a1a3423d8408804b132c12a4007869e0c342508045087a014403981cd0432015c06d80250be20354004800702d201f42054077808a01dc0bc80579d420d3c186805706d501161868ea1070601141764057909e015a02ac4c919760e3c02a4057870601d421e805119760bd428981f903ee036c004816f1d92020407085d9050901162b1834f06d60004022843d1a3632ec218850d00ae0fdc181407780ea0d3c1868ea100ee10f41c18050805700fc01586d7029a13245c1402b85e201a436b84c908d615940438c67086a00aa022c00104d500a60ca8c2700520112010c2a5004101fe3df830d072601fa042c34903ce070c03c408383aa08da00fc30d1d42007c176407f9a020bb203ec25b1d9101ce072876b048a08d4057402b807e00ac0ed401d9c1e0072033c3c300e6019a03bc54100ed015e18680568017170400540758a7201d203dc3850eed01de29d83fa80eb14c429b85330716368a015c08f005501ce1e1830d0f7e3a84176839308d20e32038c04d00be0184009c02d0026009a037c06100be392c083806d807201ae0088026809b013452a405786961864750405383ce30cc636404d803201344f5805309de074402b819708b6287c35882611c56066c262873f09620c4c035405780ae014c0e884ef00da08b452f8a5914ae147c20a85e1109a0da4423406d83a210942e28e2b09d21194263842904ba162412c8f2280af014c0e88063075a0d3420f8c9900ad01ae3aa87390915015e1a4893103ce013c329865f002227f40cc855b0042060c509405393d6015c1a5834909de296c25d805314ae04846c386590cae1b3c35a8067062615a41b58a5f081a146c2f08ecd07e1019e1a5830d05da1efc750845506de0e6412184851ce9015e1e18a5914b60d04520404d809a28e2029c41f061a0b42026c0630031000e00183b08097000c5ae40478006242a021c00317cd00f60018be28073000c591403580062fa2018c00317c900be0018bca805b000c5c64027800626c2011c003157d007e41883788037000c5f040198006292a006c1ef055e36a2005c353192611fc00f83110de2396c01d82ed05d608841b9814d0f0a3ba40b040058076036a001c00506ba) (q (ReplayFast.packedGroup 3 0x8a001c00700030004002800300c2006a001c04900020024001800500de01c2001c0050016000c03080348017002c030800580020024024804d000a2972005c00b002200d4000804902ba0024038400b801a002c00a800100de006a006c00b00c2002452d8001001201240268d7d14b9002e016800900c2289a000c00100c2004a000c009001a295c000800b14ba296c25d8088801b0024000800b14ba0d2444b8a5b1126004c1e080170786296428c81e7009e00341a0865314262904396806700fe0f6c4728a36802f002451380090002002c52e834900a6296a005c0090006296a000c0090026000452e806300fa) (ReplayFast.packedGroup 1 0x805d00050006000800700c60012003c02700ba001a000c009001e0002004c0610009000600089ea800f00044a440058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23757 : (runProg 6 (evenMask 217) (s23757,get4 s23757 0) p23757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h2 h8 h16 h21 h24 h36 h38 h44 h72 h85 h88 h98 h102 h108 h120
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23757 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z5404 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z6912,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2421,(R (R Z7830 u44 44) u108 108),Z2421,Z2421⟩,Z3265⟩,⟨⟨Z504,Z6018,Z504,Z504⟩,⟨Z1506,Z7044,Z1506,Z1506⟩,Z2639,Z3616⟩,⟨⟨Z706,(R (R Z6574 u44 44) u108 108),Z706,Z706⟩,⟨Z1811,Z7206,Z1811,Z1811⟩,Z2830,(R Z4106 u120 120)⟩,⟨⟨(R u91 Z980 91),Z6777,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2150,Z7516,Z2150,Z2150⟩,Z3091,Z4954⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5587,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,Z6948,Z1355,Z1355⟩,Z2464,Z3288⟩,⟨⟨Z565,Z6086,Z565,Z565⟩,⟨Z1531,Z7087,Z1531,Z1531⟩,Z2665,Z3696⟩,⟨⟨(R u16 Z733 16),Z6678,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u37 Z1880 37),Z7263,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2865,Z4186⟩,⟨⟨(R u88 Z1033 88),Z6835,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z2278 37),Z7552,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3150 121),Z5095⟩⟩,⟨⟨⟨Z247,(R (R Z5779 u36 36) u120 120),Z247,Z247⟩,⟨(R u91 Z1389 91),(R (R Z7002 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2552,Z3341⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6160,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1552,Z7147,Z1552,Z1552⟩,(R u37 (R u21 Z2720 21) 37),Z3799⟩,⟨⟨(R u16 Z781 16),Z6734,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u37 Z1970 37),Z7311,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2940 121),Z4366⟩,⟨⟨(R u21 Z1104 21),Z6869,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2329,Z7719,Z2329,Z2329⟩,Z3196,(R Z5150 u36 36)⟩⟩,⟨⟨⟨(R u88 (R u72 Z395 72) 88),Z5954,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1446,Z7022,Z1446,Z1446⟩,(R u98 Z2583 98),Z3446⟩,⟨⟨Z678,Z6250,Z678,Z678⟩,⟨(R u88 Z1643 88),Z7168,(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2784,Z3862⟩,⟨⟨Z913,(R (R Z6757 u44 44) u108 108),Z913,Z913⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7372,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2979 121),(R Z4578 u36 36)⟩,⟨⟨(R Z1146 u85 85),Z6885,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2376 u102 102),(R (R Z7797 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3219,(R Z5189 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5412 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6916,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2432,Z7834,Z2432,Z2432⟩,Z3270⟩,⟨⟨(R Z510 u66 66),Z6036,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1510,Z7049,Z1510,Z1510⟩,Z2645,Z3645⟩,⟨⟨Z716,(R (R Z6602 u44 44) u108 108),Z716,Z716⟩,⟨(R Z1815 u97 97),Z7210,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2850,Z4130⟩,⟨⟨(R Z1015 u24 24),Z6798,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2162,Z7534,Z2162,Z2162⟩,(R Z3102 u108 108),(R Z5008 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5661,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1364 27),Z6953,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R (R Z2484 u80 80) u108 108),Z3300⟩,⟨⟨Z605,Z6106,Z605,Z605⟩,⟨Z1537,Z7092,Z1537,Z1537⟩,Z2677,Z3743⟩,⟨⟨Z765,Z6713,Z765,Z765⟩,⟨(R u101 Z1896 101),(R (R Z7273 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2873,Z4210⟩,⟨⟨(R u21 Z1044 21),Z6850,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z2291 37),Z7559,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3173,Z5100⟩⟩,⟨⟨⟨Z300,(R Z5847 u120 120),Z300,Z300⟩,⟨(R u27 Z1400 27),Z7008,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2565 u34 34),Z3373⟩,⟨⟨Z656,Z6178,Z656,Z656⟩,⟨(R u91 Z1586 91),(R (R Z7154 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2738 101),Z3816⟩,⟨⟨(R u16 Z789 16),(R (R Z6741 u44 44) u108 108),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 Z1974 37),Z7315,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2944 121),Z4486⟩,⟨⟨Z1114,Z6873,Z1114,Z1114⟩,⟨(R Z2350 u38 38),Z7728,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3200,Z5172⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5964,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1483,Z7027,Z1483,Z1483⟩,(R u98 Z2587 98),Z3472⟩,⟨⟨(R u16 Z682 16),Z6282,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u98 Z1752 98),Z7174,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R Z2803 u102 102) u120 120),Z3875⟩,⟨⟨Z920,Z6761,Z920,Z920⟩,⟨(R u72 Z2055 72),(R (R Z7380 u44 44) u108 108),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u57 (R u27 Z3003 27) 57),Z4662⟩,⟨⟨(R u88 Z1180 88),Z6893,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2382,(R (R Z7801 u44 44) u108 108),Z2382,Z2382⟩,Z3241,(R Z5294 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5436,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1324,Z6924,Z1324,Z1324⟩,⟨(R u16 Z2439 16),Z7839,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3275⟩,⟨⟨(R u91 Z544 91),(R (R Z6073 u44 44) u108 108),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1514,Z7057,Z1514,Z1514⟩,Z2649,Z3663⟩,⟨⟨(R Z720 u80 80),(R (R Z6634 u44 44) u108 108),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u98 Z1848 98),(R (R Z7241 u44 44) u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2855 u120 120),Z4146⟩,⟨⟨(R u88 Z1022 88),Z6802,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z2193 u44 44),Z7541,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3132 121),(R Z5078 u36 36)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5747 u120 120),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u91 Z1380 91),Z6957,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2516 121),Z3309⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6128,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1543,Z7122,Z1543,Z1543⟩,(R Z2695 u120 120),Z3750⟩,⟨⟨(R Z771 u80 80),(R (R Z6724 u44 44) u108 108),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 Z1903 101),(R (R Z7277 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2930 121),Z4246⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6856 u44 44) u108 108),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z2310 101),Z7701,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3181,Z5120⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z5853 u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1422 91),Z7013,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u98 Z2573 98),Z3382⟩,⟨⟨Z669,(R (R Z6206 u44 44) u108 108),Z669,Z669⟩,⟨(R u91 Z1597 91),Z7158,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2755,Z3828⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6745,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 Z1995 101),Z7347,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2951 57),Z4510⟩,⟨⟨(R u88 Z1134 88),Z6877,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2355 u38 38),(R (R Z7779 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3204,Z5176⟩⟩,⟨⟨⟨Z455,Z5976,Z455,Z455⟩,⟨(R Z1498 u85 85),Z7031,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2600,Z3517⟩,⟨⟨(R u16 Z686 16),(R (R Z6376 u44 44) u108 108),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R Z7181 u44 44) u108 108),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,Z2808,Z3891⟩,⟨⟨(R Z932 u66 66),Z6768,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u121 Z2096 121),Z7385,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4718 u120 120)⟩,⟨⟨(R u88 Z1184 88),Z6897,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2407,(R (R Z7820 u44 44) u108 108),Z2407,Z2407⟩,Z3251,(R Z5348 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5452,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1350,Z6928,Z1350,Z1350⟩,⟨(R u16 Z2450 16),Z7846,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3282⟩,⟨⟨(R u91 Z555 91),Z6078,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1520,Z7064,Z1520,Z1520⟩,Z2656,Z3690⟩,⟨⟨(R u16 Z726 16),(R (R Z6650 u44 44) u108 108),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u98 Z1857 98),Z7246,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2860,Z4166⟩,⟨⟨Z1029,Z6831,Z1029,Z1029⟩,⟨(R Z2219 u108 108),(R (R Z7548 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3142 121),Z5085⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5752,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1384 91),Z6986,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2529 121),(R Z3315 u120 120)⟩,⟨⟨Z628,(R (R Z6144 u44 44) u108 108),Z628,Z628⟩,⟨Z1547,Z7141,Z1547,Z1547⟩,Z2700,Z3757⟩,⟨⟨(R Z775 u80 80),Z6728,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 Z1960 37),Z7288,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2934 121),Z4342⟩,⟨⟨(R u21 Z1100 21),(R (R Z6865 u44 44) u108 108),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z2317 101),(R (R Z7714 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3192,Z5135⟩⟩,⟨⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5869 u120 120),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u91 Z1427 91),(R (R Z7018 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u98 Z2579 98),Z3388⟩,⟨⟨(R u16 Z673 16),Z6226,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u16 Z1622 16),Z7163,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R Z2774 u38 38),Z3840⟩,⟨⟨(R u65 Z866 65),Z6750,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1999 101),Z7366,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2975 121),Z4546⟩,⟨⟨Z1138,Z6881,Z1138,Z1138⟩,⟨Z2367,Z7791,Z2367,Z2367⟩,Z3208,(R Z5183 u120 120)⟩⟩,⟨⟨⟨Z495,(R (R Z6002 u44 44) u108 108),Z495,Z495⟩,⟨Z1502,Z7035,Z1502,Z1502⟩,Z2626,Z3575⟩,⟨⟨Z702,Z6390,Z702,Z702⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),Z7185,(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,Z2821,Z4074⟩,⟨⟨Z936,Z6773,Z936,Z936⟩,⟨(R u121 Z2109 121),Z7395,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3052,Z4910⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z6906,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2415,(R (R Z7824 u44 44) u108 108),Z2415,Z2415⟩,Z3259,(R Z5377 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5405,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u88 Z1249 88) u120 120),Z6913,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2427,(R (R Z7831 u44 44) u108 108),Z2427,Z2427⟩,Z3266⟩,⟨⟨(R Z506 u66 66),Z6020,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1507,Z7045,Z1507,Z1507⟩,Z2641,Z3619⟩,⟨⟨Z707,(R (R Z6576 u44 44) u108 108),Z707,Z707⟩,⟨(R Z1812 u97 97),Z7207,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2843,Z4114⟩,⟨⟨Z985,Z6778,Z985,Z985⟩,⟨(R u98 Z2152 98),Z7517,(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3096,(R Z4962 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,Z6950,Z1356,Z1356⟩,Z2469,Z3293⟩,⟨⟨(R u16 Z576 16),Z6088,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1532,(R (R Z7088 u44 44) u108 108),Z1532,Z1532⟩,(R Z2670 u36 36),Z3718⟩,⟨⟨Z739,Z6680,Z739,Z739⟩,⟨(R u37 Z1885 37),(R (R Z7265 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2867,Z4194⟩,⟨⟨(R u88 Z1034 88),Z6836,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u37 Z2281 37),Z7554,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3155,Z5096⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5780 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1390 91),Z7003,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2554,Z3355⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6162,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u27 Z1554 27),Z7151,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2729 101),Z3810⟩,⟨⟨(R u16 Z783 16),Z6737,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 Z1971 37),Z7312,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2941 121),Z4374⟩,⟨⟨(R u21 Z1105 21),Z6870,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2341,Z7720,Z2341,Z2341⟩,Z3197,(R Z5151 u36 36)⟩⟩,⟨⟨⟨(R u88 (R u72 Z398 72) 88),Z5956,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1447,Z7023,Z1447,Z1447⟩,(R u98 Z2584 98),Z3447⟩,⟨⟨Z679,Z6252,Z679,Z679⟩,⟨(R u88 Z1647 88),Z7169,(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2797,Z3866⟩,⟨⟨Z914,Z6758,Z914,Z914⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7377 u44 44) u108 108),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2980 121),Z4614⟩,⟨⟨Z1148,Z6887,Z1148,Z1148⟩,⟨(R Z2377 u102 102),(R (R Z7798 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3234,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5413 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6918,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2434,Z7835,Z2434,Z2434⟩,Z3271⟩,⟨⟨(R u27 Z518 27),Z6038,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1511,Z7050,Z1511,Z1511⟩,Z2646,Z3649⟩,⟨⟨Z717,(R (R Z6604 u44 44) u108 108),Z717,Z717⟩,⟨(R Z1817 u97 97),Z7212,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2852,Z4134⟩,⟨⟨(R u88 Z1016 88),(R (R Z6799 u44 44) u108 108),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u98 Z2163 98),Z7536,(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u57 Z3111 57),Z5061⟩⟩,⟨⟨⟨Z139,(R Z5734 u120 120),Z139,Z139⟩,⟨(R u27 Z1377 27),Z6954,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2486 u80 80) u108 108),Z3302⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6108,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1538,Z7093,Z1538,Z1538⟩,Z2681,Z3746⟩,⟨⟨Z766,Z6715,Z766,Z766⟩,⟨(R u101 Z1897 101),(R (R Z7274 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2876,(R Z4214 u36 36)⟩,⟨⟨(R u21 Z1051 21),Z6851,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2299,Z7564,Z2299,Z2299⟩,Z3174,Z5108⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),(R Z5848 u120 120),(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨(R u27 Z1403 27),(R (R Z7009 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2568,Z3376⟩,⟨⟨Z665,Z6190,Z665,Z665⟩,⟨(R u91 Z1590 91),(R (R Z7155 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2740 101),Z3817⟩,⟨⟨(R u16 Z793 16),Z6742,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 Z1985 101),Z7317,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2945 121),(R Z4498 u120 120)⟩,⟨⟨Z1115,Z6874,Z1115,Z1115⟩,⟨(R Z2351 u38 38),(R (R Z7769 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3201,Z5173⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5966,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1494 u85 85),Z7028,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2589,Z3475⟩,⟨⟨(R u16 Z683 16),Z6284,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z7177,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,(R Z2804 u102 102),Z3880⟩,⟨⟨Z924,Z6762,Z924,Z924⟩,⟨(R (R Z2058 u102 102) u120 120),(R (R Z7381 u44 44) u108 108),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,(R u57 (R u27 Z3012 27) 57),Z4670⟩,⟨⟨(R u88 Z1181 88),(R (R Z6894 u44 44) u108 108),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2389,Z7803,Z2389,Z2389⟩,Z3245,Z5320⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z5439 u120 120),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1344,(R (R Z6925 u44 44) u108 108),Z1344,Z1344⟩,⟨(R u16 Z2444 16),Z7840,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3277⟩,⟨⟨(R u91 Z546 91),(R (R Z6074 u44 44) u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1515,Z7060,Z1515,Z1515⟩,Z2651,Z3666⟩,⟨⟨(R Z721 u80 80),(R (R Z6638 u44 44) u108 108),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1850,Z7242,Z1850,Z1850⟩,(R Z2856 u120 120),(R Z4150 u36 36)⟩,⟨⟨(R u88 Z1026 88),Z6803,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2207,Z7545,Z2207,Z2207⟩,(R u121 Z3136 121),Z5082⟩⟩,⟨⟨⟨Z175,(R Z5748 u120 120),Z175,Z175⟩,⟨(R u91 Z1381 91),Z6958,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2519 121),(R Z3311 u120 120)⟩,⟨⟨Z618,Z6134,Z618,Z618⟩,⟨Z1544,Z7124,Z1544,Z1544⟩,(R Z2696 u120 120),Z3752⟩,⟨⟨(R Z772 u80 80),Z6725,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z7280,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,(R u121 Z2931 121),Z4266⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z6858,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z2311 101),(R (R Z7705 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3186,Z5125⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5854,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1423 91),Z7015,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2574,Z3384⟩,⟨⟨Z670,Z6210,Z670,Z670⟩,⟨(R u91 Z1598 91),Z7159,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2757,Z3830⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z6746,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 Z1996 101),Z7349,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2954 57),Z4526⟩,⟨⟨(R u88 Z1135 88),Z6878,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2356,(R (R Z7780 u44 44) u108 108),Z2356,Z2356⟩,Z3205,Z5177⟩⟩,⟨⟨⟨Z459,Z5988,Z459,Z459⟩,⟨(R Z1499 u85 85),Z7032,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2606,Z3519⟩,⟨⟨(R u16 Z687 16),Z6378,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1765,Z7182,Z1765,Z1765⟩,Z2810,Z4050⟩,⟨⟨(R Z933 u66 66),Z6770,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u121 Z2100 121),Z7389,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3038 91) 121),Z4722⟩,⟨⟨Z1194,Z6898,Z1194,Z1194⟩,⟨Z2409,(R (R Z7821 u44 44) u108 108),Z2409,Z2409⟩,Z3253,(R Z5359 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5462,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1351,Z6929,Z1351,Z1351⟩,⟨(R u16 Z2451 16),Z7847,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3283⟩,⟨⟨(R u91 Z557 91),Z6081,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1526,Z7065,Z1526,Z1526⟩,Z2658,Z3691⟩,⟨⟨(R u16 Z728 16),Z6654,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u98 Z1860 98),(R (R Z7258 u44 44) u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2861,(R Z4174 u120 120)⟩,⟨⟨Z1030,(R (R Z6832 u44 44) u108 108),Z1030,Z1030⟩,⟨(R Z2220 u108 108),(R (R Z7549 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3143 121),Z5089⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z5770 u36 36) u120 120),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1385 91),Z6987,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2532 121),(R Z3316 u120 120)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6146,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1548,Z7142,Z1548,Z1548⟩,(R u37 Z2703 37),Z3763⟩,⟨⟨Z776,Z6729,Z776,Z776⟩,⟨(R u37 Z1961 37),Z7290,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2935 121),(R Z4354 u120 120)⟩,⟨⟨(R u21 Z1101 21),(R (R Z6866 u44 44) u108 108),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2320 101),(R (R Z7715 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3193,Z5136⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5870 u120 120),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u91 Z1428 91),(R (R Z7019 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2580,Z3390⟩,⟨⟨(R u16 Z674 16),Z6228,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1628 u24 24),Z7164,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2776 u38 38),Z3854⟩,⟨⟨(R Z878 u85 85),Z6753,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z2000 101),Z7367,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2976 121),Z4550⟩,⟨⟨Z1139,Z6882,Z1139,Z1139⟩,⟨Z2368,Z7792,Z2368,Z2368⟩,Z3209,Z5184⟩⟩,⟨⟨⟨Z497,(R (R Z6004 u44 44) u108 108),Z497,Z497⟩,⟨Z1503,Z7037,Z1503,Z1503⟩,Z2627,Z3603⟩,⟨⟨Z703,(R (R Z6506 u44 44) u108 108),Z703,Z703⟩,⟨(R (R Z1791 u3 3) u33 33),Z7186,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,Z2824,Z4078⟩,⟨⟨(R u91 Z971 91),Z6774,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2112 u97 97),Z7396,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3074,Z4914⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z6909,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2417,(R (R Z7827 u44 44) u108 108),Z2417,Z2417⟩,Z3260,(R (R Z5378 u36 36) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z5408 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6914,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2429,(R (R Z7832 u44 44) u108 108),Z2429,Z2429⟩,Z3268⟩,⟨⟨(R Z507 u66 66),Z6030,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1508,(R (R Z7046 u44 44) u108 108),Z1508,Z1508⟩,Z2642,Z3642⟩,⟨⟨Z714,Z6588,Z714,Z714⟩,⟨(R Z1813 u97 97),(R (R Z7208 u44 44) u108 108),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2845,Z4122⟩,⟨⟨Z1005,Z6795,Z1005,Z1005⟩,⟨(R u98 Z2160 98),Z7519,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R Z3099 u108 108),(R Z4987 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5606,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,Z6951,Z1357,Z1357⟩,Z2475,Z3294⟩,⟨⟨(R u16 Z582 16),Z6092,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1533,Z7089,Z1533,Z1533⟩,Z2675,Z3739⟩,⟨⟨Z761,Z6689,Z761,Z761⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z7267,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,Z2870,Z4198⟩,⟨⟨Z1035,Z6837,Z1035,Z1035⟩,⟨(R u37 Z2284 37),Z7555,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3158,Z5097⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z5783 u36 36) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1392 91),Z7005,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2562 u34 34),Z3359⟩,⟨⟨Z645,Z6170,Z645,Z645⟩,⟨(R u91 Z1580 91),(R (R Z7152 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2732 101),Z3811⟩,⟨⟨(R u16 Z784 16),Z6739,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 Z1972 37),(R (R Z7313 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2942 121),Z4414⟩,⟨⟨Z1112,Z6871,Z1112,Z1112⟩,⟨Z2342,Z7721,Z2342,Z2342⟩,Z3198,(R (R Z5153 u36 36) u120 120)⟩⟩,⟨⟨⟨(R (R u72 Z401 72) u80 80),Z5958,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u21 Z1455 21),Z7024,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2585,Z3469⟩,⟨⟨Z680,(R (R Z6266 u44 44) u108 108),Z680,Z680⟩,⟨(R u88 Z1650 88),Z7170,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R (R Z2800 u102 102) u120 120),Z3868⟩,⟨⟨Z916,Z6759,Z916,Z916⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7378 u44 44) u108 108),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2981 121),Z4642⟩,⟨⟨(R u21 Z1160 21),Z6890,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2379 u102 102),(R (R Z7799 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3239,Z5192⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z5431,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6921,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2435,Z7837,Z2435,Z2435⟩,Z3272⟩,⟨⟨(R u27 Z522 27),Z6046,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1512,Z7051,Z1512,Z1512⟩,Z2647,Z3651⟩,⟨⟨(R Z718 u80 80),(R (R Z6630 u44 44) u108 108),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u98 Z1845 98),Z7213,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2853 u120 120),Z4138⟩,⟨⟨Z1018,Z6800,Z1018,Z1018⟩,⟨(R Z2166 u108 108),(R (R Z7539 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z3112 57),Z5066⟩⟩,⟨⟨⟨Z141,Z5735,Z141,Z141⟩,⟨(R u91 Z1378 91),Z6955,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2487 u80 80) u108 108),Z3303⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6114,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1539,Z7119,Z1539,Z1539⟩,Z2688,Z3747⟩,⟨⟨Z768,Z6720,Z768,Z768⟩,⟨(R u101 Z1901 101),(R (R Z7275 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2881 u24 24),Z4226⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6852,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u101 Z2304 101),Z7565,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3175,Z5115⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R Z5849 u120 120),(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u27 Z1404 27),Z7010,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u98 Z2570 98),Z3378⟩,⟨⟨Z666,Z6192,Z666,Z666⟩,⟨(R u91 Z1591 91),(R (R Z7156 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2748 u85 85),Z3823⟩,⟨⟨(R u16 Z796 16),Z6743,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1986 101),Z7318,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2947 57),Z4502⟩,⟨⟨(R u88 Z1132 88),Z6875,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2353 u38 38),(R (R Z7776 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3202,(R Z5174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5968,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1495 u85 85),Z7029,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2594,Z3509⟩,⟨⟨(R u16 Z684 16),Z6358,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z7179,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,(R (R Z2805 u102 102) u120 120),Z3881⟩,⟨⟨Z927,Z6763,Z927,Z927⟩,⟨(R u57 Z2076 57),(R (R Z7382 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4710 u120 120)⟩,⟨⟨(R u88 Z1182 88),Z6895,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2404,(R (R Z7818 u44 44) u108 108),Z2404,Z2404⟩,Z3246,(R Z5323 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5441,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1345,Z6926,Z1345,Z1345⟩,⟨(R u16 Z2445 16),Z7843,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3279⟩,⟨⟨(R u91 Z548 91),(R (R Z6075 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1517,(R (R Z7061 u44 44) u108 108),Z1517,Z1517⟩,Z2652,Z3670⟩,⟨⟨(R Z723 u80 80),(R (R Z6642 u44 44) u108 108),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1854,Z7244,Z1854,Z1854⟩,(R Z2857 u120 120),Z4154⟩,⟨⟨(R u88 Z1027 88),Z6804,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2211,(R (R Z7546 u44 44) u108 108),Z2211,Z2211⟩,(R u121 Z3137 121),Z5083⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5750,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1382 91),Z6983,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u121 Z2523 121),(R Z3312 u120 120)⟩,⟨⟨Z621,Z6136,Z621,Z621⟩,⟨Z1545,(R (R Z7138 u44 44) u108 108),Z1545,Z1545⟩,(R Z2698 u120 120),Z3754⟩,⟨⟨(R Z773 u80 80),Z6726,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1958,Z7284,Z1958,Z1958⟩,(R u121 Z2932 121),Z4322⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z6863 u44 44) u108 108),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u101 Z2313 101),(R (R Z7712 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3187,Z5127⟩⟩,⟨⟨⟨(R u72 Z335 72),(R Z5857 u120 120),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1424 91),(R (R Z7016 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u98 Z2577 98),Z3385⟩,⟨⟨Z671,Z6222,Z671,Z671⟩,⟨Z1606,Z7160,Z1606,Z1606⟩,Z2762,Z3833⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6747,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 Z1997 101),Z7351,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2973 121),(R Z4538 u120 120)⟩,⟨⟨(R u88 Z1136 88),Z6879,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2361,(R (R Z7781 u44 44) u108 108),Z2361,Z2361⟩,Z3206,(R Z5179 u120 120)⟩⟩,⟨⟨⟨Z489,Z5994,Z489,Z489⟩,⟨Z1500,Z7033,Z1500,Z1500⟩,Z2621,Z3524⟩,⟨⟨Z690,Z6380,Z690,Z690⟩,⟨(R (R Z1786 u33 33) u36 36),Z7183,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,Z2813,Z4054⟩,⟨⟨(R Z934 u66 66),Z6771,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u121 Z2102 121),Z7392,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3040 91) 121),Z4726⟩,⟨⟨(R Z1200 u85 85),Z6899,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2412,(R (R Z7822 u44 44) u108 108),Z2412,Z2412⟩,Z3257,(R Z5369 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5488,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1352,Z6930,Z1352,Z1352⟩,⟨(R u16 Z2455 16),Z7850,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3284⟩,⟨⟨(R u91 Z558 91),Z6082,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1527,Z7084,Z1527,Z1527⟩,Z2660,Z3692⟩,⟨⟨(R u16 Z729 16),Z6660,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1869 u108 108),Z7261,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2862,Z4178⟩,⟨⟨Z1031,Z6833,Z1031,Z1031⟩,⟨(R Z2221 u108 108),(R (R Z7550 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3144 121),Z5090⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z5775 u36 36) u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1387 91),Z6988,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2537 u97 97),Z3326⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6148,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1550,Z7143,Z1550,Z1550⟩,(R u37 (R u21 Z2710 21) 37),Z3775⟩,⟨⟨(R u16 Z778 16),Z6731,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u37 Z1962 37),Z7291,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2936 121),Z4358⟩,⟨⟨(R u21 Z1102 21),(R (R Z6867 u44 44) u108 108),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z2322 101),(R (R Z7716 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3194,Z5141⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5871 u120 120),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u91 Z1429 91),(R (R Z7020 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u98 Z2581 98),Z3441⟩,⟨⟨(R u16 Z675 16),Z6238,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u88 Z1634 88),Z7165,(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R Z2777 u38 38),Z3859⟩,⟨⟨Z883,Z6755,Z883,Z883⟩,⟨Z2011,(R (R Z7370 u44 44) u108 108),Z2011,Z2011⟩,(R u121 Z2977 121),(R Z4570 u36 36)⟩,⟨⟨Z1140,Z6883,Z1140,Z1140⟩,⟨Z2371,Z7794,Z2371,Z2371⟩,Z3210,(R Z5187 u120 120)⟩⟩,⟨⟨⟨Z498,Z6006,Z498,Z498⟩,⟨Z1504,Z7039,Z1504,Z1504⟩,Z2630,Z3613⟩,⟨⟨Z704,(R (R Z6508 u44 44) u108 108),Z704,Z704⟩,⟨Z1799,Z7187,Z1799,Z1799⟩,Z2827,(R Z4082 u36 36)⟩,⟨⟨(R u91 Z973 91),Z6775,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2117,Z7513,Z2117,Z2117⟩,(R Z3075 u44 44),(R Z4917 u120 120)⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R (R Z6910 u44 44) u108 108),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2418,(R (R Z7828 u44 44) u108 108),Z2418,Z2418⟩,Z3263,(R Z5379 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5409,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6915,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2430,Z7833,Z2430,Z2430⟩,Z3269⟩,⟨⟨(R Z509 u66 66),Z6034,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1509,Z7047,Z1509,Z1509⟩,Z2644,Z3644⟩,⟨⟨Z715,Z6592,Z715,Z715⟩,⟨(R Z1814 u97 97),Z7209,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2847,Z4126⟩,⟨⟨(R Z1012 u24 24),Z6797,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u98 Z2161 98),(R (R Z7532 u44 44) u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R Z3101 u108 108),Z5005⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5612 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1358,(R (R Z6952 u44 44) u108 108),Z1358,Z1358⟩,(R (R Z2483 u80 80) u108 108),Z3297⟩,⟨⟨Z593,Z6102,Z593,Z593⟩,⟨Z1535,Z7090,Z1535,Z1535⟩,Z2676,Z3742⟩,⟨⟨Z764,Z6691,Z764,Z764⟩,⟨(R u101 Z1895 101),(R (R Z7272 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2871,Z4206⟩,⟨⟨Z1039,(R (R Z6849 u44 44) u108 108),Z1039,Z1039⟩,⟨(R u37 Z2285 37),Z7558,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3172,Z5099⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R (R Z5785 u36 36) u120 120),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨(R u91 Z1393 91),Z7006,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2563,Z3372⟩,⟨⟨Z650,Z6172,Z650,Z650⟩,⟨(R u91 Z1585 91),(R (R Z7153 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2734 101),Z3814⟩,⟨⟨(R u16 Z787 16),Z6740,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 Z1973 37),Z7314,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2943 121),Z4470⟩,⟨⟨Z1113,Z6872,Z1113,Z1113⟩,⟨Z2345,Z7727,Z2345,Z2345⟩,Z3199,(R Z5154 u36 36)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5960,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1476,Z7025,Z1476,Z1476⟩,(R u98 Z2586 98),Z3470⟩,⟨⟨Z681,Z6270,Z681,Z681⟩,⟨(R Z1655 u80 80),Z7172,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2802 u102 102) u120 120),Z3874⟩,⟨⟨Z918,Z6760,Z918,Z918⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7379 u44 44) u108 108),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2982 121),(R Z4658 u120 120)⟩,⟨⟨(R u21 Z1164 21),Z6892,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2380 u102 102),(R (R Z7800 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3240,Z5210⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5432,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1307,Z6923,Z1307,Z1307⟩,⟨Z2437,Z7838,Z2437,Z2437⟩,Z3273⟩,⟨⟨(R u91 Z541 91),Z6048,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1513,Z7054,Z1513,Z1513⟩,Z2648,Z3661⟩,⟨⟨(R Z719 u80 80),(R (R Z6632 u44 44) u108 108),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u98 Z1847 98),Z7214,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R Z2854 u120 120),Z4142⟩,⟨⟨(R u88 Z1021 88),Z6801,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2170,Z7540,Z2170,Z2170⟩,(R u57 Z3118 57),Z5073⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u36 36),Z5737,(R (R (R Z166 u3 3) u8 8) u36 36),(R (R (R Z166 u3 3) u8 8) u36 36)⟩,⟨(R u91 Z1379 91),Z6956,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u57 Z2490 57),Z3306⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6116,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1542,(R (R Z7121 u44 44) u108 108),Z1542,Z1542⟩,Z2689,Z3749⟩,⟨⟨Z770,Z6723,Z770,Z770⟩,⟨(R u101 Z1902 101),(R (R Z7276 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2929 57),(R Z4238 u120 120)⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z6855,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u101 Z2307 101),(R (R Z7698 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3178,Z5116⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z5851,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u91 Z1421 91),Z7011,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2571,Z3380⟩,⟨⟨Z668,Z6198,Z668,Z668⟩,⟨(R u91 Z1592 91),(R (R Z7157 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2753,Z3824⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z6744,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 Z1987 101),(R (R Z7346 u44 44) u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z2948 57),Z4506⟩,⟨⟨(R u88 Z1133 88),Z6876,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2354 u38 38),(R (R Z7778 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3203,Z5175⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5974,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,Z7030,Z1496,Z1496⟩,Z2597,Z3512⟩,⟨⟨(R u16 Z685 16),(R (R Z6374 u44 44) u108 108),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z7180,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,Z2806,Z3886⟩,⟨⟨(R Z930 u66 66),Z6765,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u121 Z2093 121),Z7384,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4714 u120 120)⟩,⟨⟨(R u88 Z1183 88),Z6896,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2406,(R (R Z7819 u44 44) u108 108),Z2406,Z2406⟩,Z3247,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5443,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1347,Z6927,Z1347,Z1347⟩,⟨Z2449,Z7844,Z2449,Z2449⟩,Z3281⟩,⟨⟨(R u91 Z554 91),(R (R Z6076 u44 44) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1518,Z7063,Z1518,Z1518⟩,Z2654,Z3689⟩,⟨⟨Z724,(R (R Z6644 u44 44) u108 108),Z724,Z724⟩,⟨(R u98 Z1856 98),Z7245,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2858,Z4162⟩,⟨⟨(R u88 Z1028 88),Z6830,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2214,(R (R Z7547 u44 44) u108 108),Z2214,Z2214⟩,(R u121 Z3138 121),(R Z5084 u120 120)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5751,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1383 91),(R (R Z6985 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2525 121),(R Z3314 u120 120)⟩,⟨⟨Z622,(R (R Z6142 u44 44) u108 108),Z622,Z622⟩,⟨Z1546,Z7140,Z1546,Z1546⟩,(R Z2699 u120 120),Z3756⟩,⟨⟨(R Z774 u80 80),Z6727,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1959 37),Z7287,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2933 121),Z4326⟩,⟨⟨Z1095,(R (R Z6864 u44 44) u108 108),Z1095,Z1095⟩,⟨(R u101 Z2316 101),(R (R Z7713 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3188,Z5131⟩⟩,⟨⟨⟨Z352,(R Z5863 u120 120),Z352,Z352⟩,⟨(R u91 Z1426 91),(R (R Z7017 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2578,Z3386⟩,⟨⟨(R u16 Z672 16),Z6224,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u16 Z1618 16),Z7161,(R u16 Z1618 16),(R u16 Z1618 16)⟩,Z2768,Z3835⟩,⟨⟨(R u65 Z859 65),Z6748,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1998 101),(R (R Z7363 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2974 121),Z4542⟩,⟨⟨(R u88 Z1137 88),Z6880,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2362,Z7788,Z2362,Z2362⟩,Z3207,Z5180⟩⟩,⟨⟨⟨Z492,Z5996,Z492,Z492⟩,⟨Z1501,Z7034,Z1501,Z1501⟩,Z2623,Z3525⟩,⟨⟨Z691,Z6382,Z691,Z691⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),Z7184,(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,Z2815,Z4062⟩,⟨⟨(R Z935 u66 66),(R (R Z6772 u44 44) u108 108),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u121 Z2106 121),Z7393,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3041 91) 121),Z4730⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z6901,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2414,(R (R Z7823 u44 44) u108 108),Z2414,Z2414⟩,Z3258,(R Z5376 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5491,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1353,Z6931,Z1353,Z1353⟩,Z2463,Z3285⟩,⟨⟨Z560,Z6085,Z560,Z560⟩,⟨Z1530,Z7086,Z1530,Z1530⟩,Z2662,Z3694⟩,⟨⟨(R u16 Z732 16),Z6664,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u37 Z1879 37),Z7262,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2864,Z4182⟩,⟨⟨(R u88 Z1032 88),Z6834,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2276,(R (R Z7551 u44 44) u108 108),Z2276,Z2276⟩,(R u121 Z3149 121),Z5091⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5776 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1388 91),Z6990,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2541,Z3339⟩,⟨⟨(R Z642 u5 5),Z6156,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1551,(R (R Z7145 u44 44) u108 108),Z1551,Z1551⟩,(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨⟨(R u16 Z780 16),Z6732,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u37 Z1969 37),Z7309,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2939 121),Z4362⟩,⟨⟨(R u21 Z1103 21),(R (R Z6868 u44 44) u108 108),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2325,(R (R Z7717 u44 44) u108 108),Z2325,Z2325⟩,Z3195,Z5146⟩⟩,⟨⟨⟨(R u88 (R u72 Z391 72) 88),Z5872,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u91 Z1430 91),(R (R Z7021 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2582,Z3443⟩,⟨⟨Z677,Z6240,Z677,Z677⟩,⟨(R u88 Z1641 88),Z7167,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R Z2778 u38 38),Z3861⟩,⟨⟨Z898,Z6756,Z898,Z898⟩,⟨(R (R Z2032 u36 36) u38 38),Z7371,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2978 121),(R (R Z4574 u36 36) u120 120)⟩,⟨⟨Z1141,Z6884,Z1141,Z1141⟩,⟨Z2374,Z7795,Z2374,Z2374⟩,Z3211,(R Z5188 u120 120)⟩⟩,⟨⟨⟨Z501,Z6008,Z501,Z501⟩,⟨Z1505,Z7042,Z1505,Z1505⟩,Z2632,Z3614⟩,⟨⟨Z705,Z6520,Z705,Z705⟩,⟨Z1801,Z7204,Z1801,Z1801⟩,Z2829,Z4094⟩,⟨⟨(R u91 Z977 91),Z6776,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z2148 98),(R (R Z7515 u44 44) u108 108),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R Z3076 u44 44),(R Z4933 u120 120)⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z6911,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2420,(R (R Z7829 u44 44) u108 108),Z2420,Z2420⟩,Z3264,Z5403⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23757 ok23757)
