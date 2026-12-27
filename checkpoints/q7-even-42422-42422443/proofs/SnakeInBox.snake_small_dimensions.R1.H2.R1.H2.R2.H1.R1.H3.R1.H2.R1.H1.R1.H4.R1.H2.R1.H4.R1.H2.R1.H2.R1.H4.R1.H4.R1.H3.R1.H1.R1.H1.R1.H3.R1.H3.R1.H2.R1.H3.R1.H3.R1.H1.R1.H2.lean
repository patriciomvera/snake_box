import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s38087 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3522869) (lf 8191345245313766752282) (lf 155655)) (node (lf 8265006124671624773784) (lf 1080958478233501740) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575611) (lf 963880282695057448) (lf 12953575611) (lf 12953575611)) (node (lf 66527500754985) (lf 103366106153020) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2952896522) (lf 139651064135806) (lf 8707854084876131860516) (lf 2952896522)) (node (lf 92919941079177) (lf 9371648634557661675544) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989319) (lf 8486313017503677579310) (lf 6375989319) (lf 6375989319)) (node (lf 131956832059566) (lf 720650712538939400) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 2214797321) (lf 1116999921649516590) (lf 2214797321) (lf 2214797321)) (node (lf 61576946499628) (lf 6862945485923151052828) (lf 61576946499628) (lf 61576946499628)) (node (lf 14698569883) (lf 9298276011418640646208) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 720652911562194956) (lf 2023639) (lf 2023639))) (node (node (lf 8117414157133615939724) (lf 1117019164512288870) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16845873339) (lf 9371954881531346681884) (lf 16845873339) (lf 16845873339)) (node (lf 70925010329633) (lf 1112516660436992008) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358756543) (lf 8117306060842591354894) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 9445471644047699640352) (lf 11074084997)) (node (lf 55528894308389) (lf 1135009370343440442) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288241696) (lf 9298167911833444024360) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915945) (lf 1153030368271532102) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 87420906365063) (lf 878300893853155356) (lf 1044938474622943292) (lf 87420906365063)) (node (lf 11678351522) (lf 8412490000317058220056) (lf 11678351522) (lf 11678351522)) (node (lf 49483795292178) (lf 7896071253637961613364) (lf 49483795292178) (lf 49483795292178)) (node (lf 17248952557) (lf 8191201120230085984264) (lf 17248952557) (lf 17248952557))) (node (node (lf 102815008792731) (lf 1008913531397734458) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 8855211860285916020764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218709) (lf 1144037464077221984) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 8117414146134136815628) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606352326799) (lf 1080947483117223960) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221977645) (lf 8855211861385427648542) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709958095008) (lf 1044933529236733964) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926889590881) (lf 8707754993589701623822) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 1062937480238071840) (lf 7305658333200028598407)) (node (lf 125906229469349) (lf 117661972430934) (lf 125906229469349) (lf 125906229469349)) (node (lf 56080865017927) (lf 8412526040109193527340) (lf 56080865017927) (lf 56080865017927)) (node (lf 9150666052579047833768) (lf 1112518865902731368) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1204243) (lf 1116999920575774750) (lf 1153030364848586822) (lf 1204243)) (node (lf 11611185293) (lf 9150422813661565763608) (lf 11611185293) (lf 11611185293)) (node (lf 5839151175) (lf 1008916280176803898) (lf 5839151175) (lf 5839151175)) (node (lf 2056419) (lf 8560280116893024223240) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477275) (lf 123158725681248) (lf 33537319477275) (lf 33537319477275)) (node (lf 1368215) (lf 954865386053386268) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 1135030265627770976) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419772) (lf 8191345237617185357836) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 53328528793629) (lf 1144000076923781148) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665309) (lf 1144024267119116318) (lf 103916399665309) (lf 103916399665309)) (node (lf 107598678076773038304280612) (lf 1062947927880466446) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358904033) (lf 9445795893325266255886) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 110512261111941) (lf 107212988088350) (lf 8560136017098110894116) (lf 110512261111941)) (node (lf 11342766243) (lf 1135043455203901560) (lf 11342766243) (lf 11342766243)) (node (lf 127556839325832) (lf 1080980470345105452) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127590573) (lf 639585919246123016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080563207) (lf 878304193461829676) (lf 1062971565098647632) (lf 2080563207)) (node (lf 1564847) (lf 9298122867041077215256) (lf 1564847) (lf 1564847)) (node (lf 8053850198) (lf 1080973874617516096) (lf 8053850198) (lf 8053850198)) (node (lf 16712114389) (lf 8559928838321111941132) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241624093) (lf 1080981571400237142) (lf 6241624093) (lf 6241624093)) (node (lf 16711622837) (lf 1144024266984898588) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 9372081028500401651824) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664527069) (lf 8191048001141289992206) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123705863954585) (lf 810740301567524904) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401697964) (lf 7084360464600666636328) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 108203214755541699262988326) (lf 135800424103968) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9482770506746634698944) (lf 9445471640749164757018) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 8560289133987883630618) (lf 1106053)) (node (lf 1335331) (lf 1008901983707070510) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 1080973873006903336) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642281) (lf 1112511166368432188) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95117487743109) (lf 878304192119652376) (lf 9445732855025110859812) (lf 95117487743109)) (node (lf 128105521160357) (lf 6862900447727854010392) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695943) (lf 963880283097710638) (lf 1695943) (lf 1695943)) (node (lf 70926084186217) (lf 8707583853505326350344) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 87971199107208) (lf 109964250480692) (lf 87971199107208) (lf 87971199107208)) (node (lf 417827) (lf 8412471988117571960860) (lf 417827) (lf 417827)) (node (lf 68725987057693) (lf 125358554284132) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121032761) (lf 8707583855704349605900) (lf 8121032761) (lf 8121032761))) (node (node (lf 18144022454287) (lf 1135039060579942512) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029082) (lf 9150666010240467468316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313297) (lf 806229005090111500) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105473) (lf 9445471634152094990350) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3359079) (lf 8191201133424225517600) (lf 1006706695)) (node (lf 450388552992464930) (lf 1080969473349779520) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 141300197728417) (lf 9150611973642008690728) (lf 141300197728417) (lf 141300197728417)) (node (lf 132506789388457) (lf 122057803939920) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 927828394321764486) (lf 963877533110681628) (lf 8560280145480326545468) (lf 927828394321764486)) (node (lf 1417261) (lf 6862999526919656341528) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 9371810779537410097204) (lf 14698602707) (lf 14698602707)) (node (lf 1007733) (lf 891787498379329544) (lf 1007733) (lf 1007733))) (node (node (lf 120409073885339) (lf 109964250579008) (lf 120409073885339) (lf 120409073885339)) (node (lf 93696104730989123072213014) (lf 7895990175650529263644) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135030266232520916) (lf 1135032463845720164) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598971) (lf 9445579719443640451084) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218076303) (lf 774704907478728732) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311917) (lf 7896017198347805163550) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 1153019920293822476) (lf 6913040483) (lf 6913040483)) (node (lf 70926889394241) (lf 1044913185855504398) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2684428294) (lf 3391869) (lf 8707854082677108604960) (lf 2684428294)) (node (lf 125905692565637) (lf 138552693358716) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 9297996777246626889772) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 6051162634893771505672) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 878307491728326696) (lf 9445723866517553774662) (lf 14161207443)) (node (lf 15906218125) (lf 963880281621315608) (lf 15906218125) (lf 15906218125)) (node (lf 122609976631447) (lf 1144024268998164538) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 8707863076682223829000) (lf 1859763) (lf 1859763))) (node (node (lf 6241361947) (lf 136352865214584) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 9297996768450533867548) (lf 1515577) (lf 1515577)) (node (lf 4649011904371608895518) (lf 9150666047623862812768) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 114852675792886373586534460) (lf 8560289126291302236172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 53330676293661) (lf 810734804009386014) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021021) (lf 8855446048566051340318) (lf 139100906021021) (lf 139100906021021)) (node (lf 134706081112293) (lf 846775146571595802) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224751841) (lf 720660608143589402) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 110512261243017) (lf 107214464483380) (lf 8117459195324550135844) (lf 110512261243017)) (node (lf 15503515811) (lf 6198808653873847435288) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 9150593961442522431532) (lf 876623) (lf 876623)) (node (lf 138554573168812) (lf 9445372551661757775880) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 10268893319) (lf 1008913530458210348) (lf 1153051255569743952) (lf 10268893319)) (node (lf 3154485289) (lf 9150620972045170425880) (lf 3154485289) (lf 3154485289)) (node (lf 6376104027) (lf 1008922877649223744) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 6051225687487578062860) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914654638235) (lf 1026943873429831776) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 1135023664799907868) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 806229004821676040) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345131196) (lf 6051252710184853962766) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521223381137) (lf 1008898685172187176) (lf 88521223381137) (lf 88521223381137)) (node (lf 9298023808193998979228) (lf 9150395800859894513704) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15638257831) (lf 1153057305031344160) (lf 15638257831) (lf 15638257831)) (node (lf 3383707) (lf 8560136011600552755226) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 9445795899922336022554) (lf 1204359)) (node (lf 1351843) (lf 109963243552820) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 963886879764824104) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404901) (lf 135802974240838) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 94567664820356) (lf 963877532842246168) (lf 891816085681651772) (lf 94567664820356)) (node (lf 1044936279962468516) (lf 8486213926217247342616) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695887) (lf 8486511175887282241582) (lf 1695887) (lf 1695887)) (node (lf 8657969261) (lf 738665111048454152) (lf 8657969261) (lf 8657969261))) (node (node (lf 101165808427144) (lf 1026927929504596020) (lf 101165808427144) (lf 101165808427144)) (node (lf 1466515) (lf 9297915703657241051164) (lf 1466515) (lf 1466515)) (node (lf 68175962783772) (lf 1008923977697722454) (lf 68175962783772) (lf 68175962783772)) (node (lf 1153058410315284712) (lf 738667310071709708) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86441664369572614550798358) (lf 1144052856904466556) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026781) (lf 954855490582806558) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510223393) (lf 846775145632071692) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841345) (lf 8191201123528620867598) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134560903) (lf 3539303) (lf 8117459193125526880288) (lf 10134560903)) (node (lf 125905424130211) (lf 14228717712) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933595545760) (lf 9298239969427482083368) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803273) (lf 129754385449040) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 79724190736521) (lf 1116999920441557020) (lf 9445732868219250393148) (lf 79724190736521)) (node (lf 4094009357) (lf 8486313005409049673752) (lf 4094009357) (lf 4094009357)) (node (lf 134155184283858) (lf 1144024268595511348) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023669) (lf 8707754990291166740488) (lf 2023669) (lf 2023669))) (node (node (lf 837756402579759250) (lf 1026927930309902400) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515671) (lf 7084360458003596869660) (lf 1515671) (lf 1515671)) (node (lf 1135030266232471708) (lf 1117024662405972080) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1144052860663316666) (lf 8560181039900245147660) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191075032088930599054) (lf 864776900026302492) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810909) (lf 9297969747952281223198) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504007331) (lf 806234502782550030) (lf 15504007331) (lf 15504007331)) (node (lf 70926084087873) (lf 8560280120191559106574) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 110510650499207) (lf 3359103) (lf 9445732852826087604256) (lf 110510650499207)) (node (lf 8412490009117514285188) (lf 1080987065535823968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093634) (lf 8855301941074556616748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792429613) (lf 8190984947447971807240) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 28589181566994) (lf 1008913530189774888) (lf 8707908146763358076998) (lf 28589181566994)) (node (lf 130304812884109) (lf 1144024266716463128) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553951382) (lf 8412724206189379584058) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 9445795890026731372552) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214830093) (lf 123159530987616) (lf 2214830093) (lf 2214830093)) (node (lf 4362543145) (lf 8855301932278463594524) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 9372063005305799114848) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180253) (lf 9445777877827245113356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 432380750814494744) (lf 1008893187614048286) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 106115557073053) (lf 9150666011339979096094) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099008067021611234) (lf 999897533902471194) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224555201) (lf 8707583863400931000346) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7379454317793297612932) (lf 14228676752) (lf 9445624768634053771300) (lf 7379454317793297612932)) (node (lf 8486285992611741450374) (lf 7084252369413516525592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 8855464070661142249516) (lf 1695939) (lf 1695939)) (node (lf 17114734799) (lf 7305604282303086018568) (lf 17114734799) (lf 17114734799))) (node (node (lf 10671546503) (lf 1135014320024813612) (lf 8707908158857985982556) (lf 10671546503)) (node (lf 7583686697) (lf 7895918118056491204636) (lf 7583686697) (lf 7583686697)) (node (lf 6376087579) (lf 8855446067257749012544) (lf 6376087579) (lf 6376087579)) (node (lf 9298276040562678857908) (lf 8117261023746805940236) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121508719730843) (lf 1135030264486920288) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 9150548916650155622428) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 846775145363636232) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872510601273245884) (lf 8117288046444081840142) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 123705863938193) (lf 783720902826508332) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592287) (lf 8486340035802906968104) (lf 4362592287) (lf 4362592287)) (node (lf 15503777959) (lf 1044933530847346724) (lf 15503777959) (lf 15503777959)) (node (lf 3457315) (lf 8560181047596826542106) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 8117306070738196004896) (lf 1597587)) (node (lf 1351717) (lf 109963646206010) (lf 1351717) (lf 1351717)) (node (lf 4362575905) (lf 8412724196293774934056) (lf 4362575905) (lf 4362575905)) (node (lf 136905372803303) (lf 1044943977214443590) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 351297264616030214) (lf 1116999920173121560) (lf 8707755018878469062716) (lf 351297264616030214)) (node (lf 11745468579) (lf 8412471985918548705304) (lf 11745468579) (lf 11745468579)) (node (lf 7516856398) (lf 8264979113515059462196) (lf 7516856398) (lf 7516856398)) (node (lf 7584161873) (lf 9445471630853560107016) (lf 7584161873) (lf 7584161873))) (node (node (lf 3320675158540660465674) (lf 1144021519816441908) (lf 3320675158540660465674) (lf 3320675158540660465674)) (node (lf 93091568025198314593337380) (lf 900814493943431196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890977949) (lf 1035951073020133472) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315186360) (lf 8707601870102859120652) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606352326811) (lf 864774701003046936) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 9150341752166807830558) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212065) (lf 135799081926668) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023743073) (lf 891790796914212878) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11208351879) (lf 3424627) (lf 9445624766435030515744) (lf 11208351879)) (node (lf 99517413531813) (lf 131954818285680) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 6862999537914772619308) (lf 1630403) (lf 1630403)) (node (lf 9150666052579048063176) (lf 1112516666074136668) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 79724123619464) (lf 878307491057238046) (lf 990900775847329862) (lf 79724123619464)) (node (lf 59927477723173) (lf 7896044216647034552344) (lf 59927477723173) (lf 59927477723173)) (node (lf 134155184283858) (lf 9150611980239078457396) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007219) (lf 1044909887320621064) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621714) (lf 1135014321366990912) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466519) (lf 8264952078723155656732) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 1026938377012543574) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889361469) (lf 999876089399083020) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8191210140077751713934) (lf 1026906486611935260) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 1008916278297755678) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930430971941) (lf 98415820800014) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002305) (lf 8707863079980758712334) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 92918464454789) (lf 3473791) (lf 7305757420083579682852) (lf 92918464454789)) (node (lf 3154452519) (lf 1080989264559079524) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489704943750) (lf 116561655726124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 558507933760782380) (lf 5903597689503081414664) (lf 558507933760782380) (lf 558507933760782380))) (node (node (lf 3489890328) (lf 1116999921246863400) (lf 1044956066809086032) (lf 3489890328)) (node (lf 1360121175480778766) (lf 1117009266021957656) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 8120967255) (lf 116561655889984) (lf 8120967255) (lf 8120967255)) (node (lf 8389566517) (lf 7305550241306580729868) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521677) (lf 138552693776508) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639513) (lf 1026930676673052700) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612375) (lf 9150666049822886068324) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719037) (lf 6936669404126758780942) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 106113677910173) (lf 1134993977180651550) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971885) (lf 8264916056523206393896) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099008066820260004) (lf 846775146974248992) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141303419248833) (lf 8117306067439661121562) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 122891) (lf 126456924602470) (lf 1062939679261327396) (lf 122891)) (node (lf 57728185999397) (lf 8486204919017992585240) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 9298276000423524368428) (lf 1695823) (lf 1695823)) (node (lf 17114652847) (lf 8559982879317617229832) (lf 17114652847) (lf 17114652847))) (node (node (lf 1253401) (lf 109964250431534) (lf 9445777922907221852254) (lf 1253401)) (node (lf 7583834157) (lf 9150296715071022415900) (lf 7583834157) (lf 7583834157)) (node (lf 14832853147) (lf 8855464081656258527296) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 9445426597056309575692) (lf 974935) (lf 974935))) (node (node (lf 121508719730829) (lf 1117018065000661092) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819341499) (lf 8486511165991677591580) (lf 12819341499) (lf 12819341499)) (node (lf 8657838175) (lf 74774777298952) (lf 8657838175) (lf 8657838175)) (node (lf 17249067259) (lf 9445453619753585475598) (lf 17249067259) (lf 17249067259))) (node (node (lf 123708011454617) (lf 109962706681900) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341883) (lf 8265006128515753967656) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755045) (lf 1153057305299779620) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522863) (lf 999883785980477466) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 286727) (lf 3359031) (lf 8560280126788628873242) (lf 286727)) (node (lf 8265006124671624773776) (lf 1135001673762045996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575599) (lf 1008916278968844328) (lf 12953575599) (lf 12953575599)) (node (lf 66528037642341) (lf 103362079621180) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 24191134965770) (lf 878287699444989976) (lf 9445723847825856102436) (lf 24191134965770)) (node (lf 128104447402149) (lf 6198817661073102192664) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302181903) (lf 8264979110216524578862) (lf 5302181903) (lf 5302181903)) (node (lf 139654084542638) (lf 8117288043145546956808) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 88520954929289) (lf 1135014320159031342) (lf 88520954929289) (lf 88520954929289)) (node (lf 61576946483240) (lf 7084306414808068325404) (lf 61576946483240) (lf 61576946483240)) (node (lf 16846119067) (lf 9372062987713613070400) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 8117288045344570212364) (lf 2039929) (lf 2039929))) (node (node (lf 990895282651873420) (lf 1135033563021803622) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819325083) (lf 8486529180390187106332) (lf 12819325083) (lf 12819325083)) (node (lf 6510321745) (lf 1062947927477813256) (lf 6510321745) (lf 6510321745)) (node (lf 17114816735) (lf 8191093037137563779086) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 7305757417884556427296) (lf 11074117765)) (node (lf 55528894341157) (lf 109964048859200) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421857) (lf 9371954888128416448552) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608430249) (lf 1153057307581481030) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96216999387271) (lf 878307490923020316) (lf 1062952873400860732) (lf 96216999387271)) (node (lf 12483674284) (lf 8855211858086892765208) (lf 12483674284) (lf 12483674284)) (node (lf 14430150867) (lf 8265006135112823734324) (lf 14430150867) (lf 14430150867)) (node (lf 17248952553) (lf 8560136001704948105224) (lf 17248952553) (lf 17248952553))) (node (node (lf 120407194837147) (lf 1116999922454822970) (lf 120407194837147) (lf 120407194837147)) (node (lf 1098981675520925874) (lf 9297933718055750565916) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123709890928797) (lf 1035953272043389028) (lf 123709890928797) (lf 123709890928797)) (node (lf 8255266875) (lf 8191201122429109239820) (lf 8255266875) (lf 8255266875))) (node (node (lf 122608365609119) (lf 1116976280136253464) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977629) (lf 9371720695450234617886) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564941984) (lf 1112516660705427468) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590849) (lf 9445624756539425865742) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1122313) (lf 3473785) (lf 1153009474127659040) (lf 1122313)) (node (lf 125905424130181) (lf 123159530569824) (lf 125905424130181) (lf 125905424130181)) (node (lf 47284235067398) (lf 8855247897879028072492) (lf 47284235067398) (lf 47284235067398)) (node (lf 9150666052578913616040) (lf 1153049059969204328) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 188435) (lf 1144021518340046878) (lf 8191345269503022563398) (lf 188435)) (node (lf 15906218149) (lf 9297996766251510611992) (lf 15906218149) (lf 15906218149)) (node (lf 6376054855) (lf 1026930678686318650) (lf 6376054855) (lf 6376054855)) (node (lf 2056403) (lf 8707854069482969071624) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521691) (lf 125357748936804) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023591) (lf 8264979100320919928860) (lf 2023591) (lf 2023591)) (node (lf 4649011904371877396558) (lf 1080989269122482276) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 114852675792889672658288700) (lf 8560280119092047478796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 35736342749209) (lf 756691608480841758) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021045) (lf 1117009266424610846) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132963) (lf 1153019920428040206) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358904001) (lf 6051252716781923729434) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 92919001391241) (lf 107213659177000) (lf 8707709969688055742500) (lf 92919001391241)) (node (lf 11745435815) (lf 1144050654458658936) (lf 11745435815) (lf 11745435815)) (node (lf 127556839325832) (lf 1135023665873649708) (lf 127556839325832) (lf 127556839325832)) (node (lf 138554573168868) (lf 8117206978352254140424) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5838725143) (lf 878307491996762156) (lf 1153043558988234832) (lf 5838725143)) (node (lf 1433743) (lf 8486511163792654336024) (lf 1433743) (lf 1433743)) (node (lf 6443155480) (lf 1117002671636545600) (lf 6443155480) (lf 6443155480)) (node (lf 16712114357) (lf 8707502790911056789516) (lf 16712114357) (lf 16712114357))) (node (node (lf 51131384569869) (lf 1117010368419266646) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526441) (lf 963886878959517724) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 9372081032898448162936) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527037) (lf 8559982882616152113166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677910161) (lf 837761899331797032) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401697948) (lf 900818892795314216) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13208400238163494748198) (lf 990890335050367008) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 9482770504547611443392) (lf 846761397710192666) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 8707863086577828479002) (lf 1204357)) (node (lf 2617548835) (lf 1080959577745129518) (lf 2617548835) (lf 2617548835)) (node (lf 12819325087) (lf 1117002670025932840) (lf 12819325087) (lf 12819325087)) (node (lf 540493534982881380) (lf 1044938479656304700) (lf 540493534982881380) (lf 540493534982881380))) (node (node (lf 95118293082253) (lf 878307490654584856) (lf 8707908128071660404772) (lf 95118293082253)) (node (lf 128104447385737) (lf 954849992621932568) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165199) (lf 1008916279371497518) (lf 13893165199) (lf 13893165199)) (node (lf 62129722695761) (lf 9445453616455050592264) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101165808427158) (lf 116561320247348) (lf 101165808427158) (lf 101165808427158)) (node (lf 1482931) (lf 8486258964412544385052) (lf 1482931) (lf 1482931)) (node (lf 68176164135002) (lf 131955624050800) (lf 68176164135002) (lf 68176164135002)) (node (lf 113643749955258445950943288) (lf 9445453618654073847820) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52229017165851) (lf 1144046259834699888) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548349) (lf 9298239962830412316700) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 806232303625043980) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841401) (lf 7305757407988951777294) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4764803079) (lf 3408231) (lf 8560136014899087638560) (lf 4764803079)) (node (lf 450388552992489509) (lf 1116998270368809024) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 141300197695649) (lf 8855473075661373751336) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899593) (lf 135804584968272) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927837190414786694) (lf 1008913529384468508) (lf 9445723861019995635772) (lf 927837190414786694)) (node (lf 4094009381) (lf 7896017195049270280216) (lf 4094009381) (lf 4094009381)) (node (lf 14430134419) (lf 116561655791668) (lf 14430134419) (lf 14430134419)) (node (lf 1007715) (lf 8117459179931387346952) (lf 1007715) (lf 1007715))) (node (node (lf 102815008776339) (lf 116561320345664) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515699) (lf 8264925057125391384604) (lf 1515699) (lf 1515699)) (node (lf 1008927827197329564) (lf 1144039663100477540) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114816731) (lf 891789697402585100) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606218043535) (lf 783712106733486108) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311901) (lf 8264952079822667284510) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181492323) (lf 1153057303689166860) (lf 7181492323) (lf 7181492323)) (node (lf 70926621089889) (lf 1062927584633421838) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 2684551177) (lf 3416479) (lf 9445723845626832846880) (lf 2684551177)) (node (lf 125906229436549) (lf 1008923973939626070) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 900825490133614636) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930661) (lf 7305541231908302716936) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161240211) (lf 109964250382376) (lf 8560289158177139441734) (lf 14161240211)) (node (lf 103915460010125) (lf 1008916277895102488) (lf 103915460010125) (lf 103915460010125)) (node (lf 118211661586583) (lf 1026937275756085306) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 9445732839631948070920) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025421) (lf 138551888470140) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 900825489059872796) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862875) (lf 9298240000213807661152) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768237) (lf 8707863078881247084556) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 53330676293657) (lf 864777999537930270) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138605) (lf 8855464062964560855070) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307766132901) (lf 891811142845382682) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224751809) (lf 8117288053041151606810) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 6198790635083801870468) (lf 107214867136570) (lf 8191246171619522560036) (lf 6198790635083801870468)) (node (lf 11745419399) (lf 6420169582758764707864) (lf 11745419399) (lf 11745419399)) (node (lf 647179) (lf 9298167914032467279916) (lf 647179) (lf 647179)) (node (lf 138554371768492) (lf 5903651732698609958920) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 14429659287) (lf 1026927928967725100) (lf 8560289170271767347292) (lf 14429659287)) (node (lf 4362461229) (lf 6641539521041959993372) (lf 4362461229) (lf 4362461229)) (node (lf 6241869907) (lf 1026937276158738496) (lf 6241869907) (lf 6241869907)) (node (lf 16443547861) (lf 6936669403027247153164) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682651) (lf 1035951072684589152) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 8265105201110486532124) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 806232303356608520) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345000124) (lf 6936696425724523053070) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 106113677893785) (lf 1026913083681701928) (lf 106113677893785) (lf 106113677893785)) (node (lf 1564735) (lf 7084387486198430908456) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 846775147242684452) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490077) (lf 891797393983979546) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 6936714450018637217824) (lf 1335431)) (node (lf 15235063971) (lf 1080962876280012852) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 1008922876038610984) (lf 17114325151) (lf 17114325151)) (node (lf 136904835916005) (lf 990900781685899334) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 94568470151309) (lf 1008913529116033048) (lf 8117459208518689669180) (lf 94568470151309)) (node (lf 1044928033423917192) (lf 9150296712871999160344) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192783) (lf 7084387492795500675124) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194641) (lf 8117306057544056471560) (lf 7584194641) (lf 7584194641))) (node (node (lf 1269787) (lf 1080971125033140276) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 68176164134940) (lf 1117010368754810966) (lf 68176164134940) (lf 68176164134940)) (node (lf 9445854497302812360888) (lf 8117306059743079727116) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521357615255) (lf 702645114417414168) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 8264898036627138740254) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838113) (lf 891811141905858572) (lf 8657838113) (lf 8657838113)) (node (lf 70927023808625) (lf 8560136005003482988558) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 8191246169420499304480) (lf 11208302727)) (node (lf 99517413499043) (lf 123158725263456) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620231151776) (lf 9298275998224501112872) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136905372803241) (lf 135805524607056) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 88520417992845) (lf 1135014318951071772) (lf 8707908141265799938108) (lf 88520417992845)) (node (lf 7315365933) (lf 9150395792063801491480) (lf 7315365933) (lf 7315365933)) (node (lf 14765695186) (lf 1026937275353432116) (lf 14765695186) (lf 14765695186)) (node (lf 2056437) (lf 9445624753240890982408) (lf 2056437) (lf 2056437))) (node (node (lf 981871590655615122) (lf 1035935129564659776) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023609) (lf 900818891990007836) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 1144050658216755320) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 8707754992490189996044) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104918) (lf 109961632940060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570745373) (lf 7084387480700872769566) (lf 68723570745373) (lf 68723570745373)) (node (lf 1035953273856082082) (lf 846775145766289422) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 141304359002361) (lf 8707854072781503954958) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 8707908125872637149216) (lf 92919001325703)) (node (lf 8412526037914533249156) (lf 1117015862554853472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 9150449846254446313516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 504463088763568172) (lf 8559919828922833928200) (lf 504463088763568172) (lf 504463088763568172))) (node (node (lf 1879244818) (lf 1026927928699289640) (lf 9445777909713082318918) (lf 1879244818)) (node (lf 1062952877763625100) (lf 963886878691082264) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108003719927611542) (lf 8486511182484352008250) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 5903597691702104670220) (lf 8121131109) (lf 8121131109))) (node (node (lf 4093911069) (lf 125358554243172) (lf 4093911069) (lf 4093911069)) (node (lf 4362543129) (lf 9298023790048298139676) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862863) (lf 9372081019704308629600) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067180221) (lf 9445795892225754628108) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 432380750814478360) (lf 1026907586123563038) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 139101174472877) (lf 7084324435803647606824) (lf 139101174472877) (lf 139101174472877)) (node (lf 9003074085041039229092) (lf 1112511164086730778) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141303956250849) (lf 6936714446720102334490) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 7379454317793767399558) (lf 117660831580246) (lf 990882084149657636) (lf 7379454317793767399558)) (node (lf 1384489) (lf 954848893110288408) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 9150611975841031946284) (lf 1794255) (lf 1794255)) (node (lf 17114734767) (lf 693629114774667272) (lf 17114734767) (lf 17114734767))) (node (node (lf 14429708439) (lf 1144021519279570988) (lf 9445777921807710224476) (lf 14429708439)) (node (lf 7583834159) (lf 8264852999531353325596) (lf 7583834159) (lf 7583834159)) (node (lf 14967087323) (lf 9150593972437638709312) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 8191048000041778364428) (lf 991351) (lf 991351))) (node (node (lf 103914654638221) (lf 1144037463741677664) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104751533025091634) (lf 9298122869240100470812) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010329693) (lf 1112497968739041288) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 8191075022739054264334) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454621) (lf 810742500590780460) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523358271) (lf 8855274917277769089064) (lf 8523358271) (lf 8523358271)) (node (lf 9076843046387410583718) (lf 1112516662316040228) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375401) (lf 8707755000186771390490) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1597603) (lf 3522881) (lf 8191093047033168429088) (lf 1597603)) (node (lf 29140078338083) (lf 116560715972666) (lf 29140078338083) (lf 29140078338083)) (node (lf 8657575997) (lf 8486511172588747358248) (lf 8657575997) (lf 8657575997)) (node (lf 132506789404873) (lf 1112516664597741638) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 351306060709052422) (lf 1135014318682636312) (lf 9445624781828193304636) (lf 351306060709052422)) (node (lf 12550791341) (lf 8486258962213521129496) (lf 12550791341) (lf 12550791341)) (node (lf 61579094270030) (lf 8486340042399976734772) (lf 61579094270030) (lf 61579094270030)) (node (lf 8657969233) (lf 7305757404690416893960) (lf 8657969233) (lf 8657969233))) (node (node (lf 3320675157441081655306) (lf 878307492936286266) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 103916265447589) (lf 954857689471877148) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103053766869) (lf 1080987069293920352) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056315) (lf 9445471633052583362572) (lf 2056315) (lf 2056315))) (node (node (lf 88521357582479) (lf 109961364504600) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064438813) (lf 7084324430306089467934) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345490593) (lf 990890333708189708) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023743041) (lf 8117459183229922230286) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13355835527) (lf 3473779) (lf 990879885126402080) (lf 13355835527)) (node (lf 95119098552453) (lf 136352864796792) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 7084360466799689891884) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063144) (lf 1153042462899437660) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 87970662170764) (lf 109964250300446) (lf 999907975236288582) (lf 87970662170764)) (node (lf 59926403915789) (lf 8264979098121896673304) (lf 59926403915789) (lf 59926403915789)) (node (lf 16376365269) (lf 9150620987438333214772) (lf 16376365269) (lf 16376365269)) (node (lf 2056439) (lf 1062924286098538504) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 1144021520621748288) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 8486313007608072929308) (lf 1564839) (lf 1564839)) (node (lf 69825498701903) (lf 1117010369560117334) (lf 69825498701903) (lf 69825498701903)) (node (lf 68727329366109) (lf 1044912086343876620) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1318945) (lf 1080949682140479516) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 1026930676807270430) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258149) (lf 135799216144398) (lf 7047258149) (lf 7047258149)) (node (lf 141304358969585) (lf 9445732842930482954254) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 110510650499205) (lf 3539327) (lf 846766895268331556) (lf 110510650499205)) (node (lf 6912548903) (lf 1117024658647875696) (lf 6912548903) (lf 6912548903)) (node (lf 128106595147913) (lf 1008916279237279788) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091621) (lf 6051171642093026263048) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 1135014319756378152) (lf 1062970465587003472) (lf 1237015)) (node (lf 11745419407) (lf 1135023664531472408) (lf 11745419407) (lf 11745419407)) (node (lf 6510272537) (lf 963880284305670208) (lf 6510272537) (lf 6510272537)) (node (lf 7852564533) (lf 639588118269378572) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384602653) (lf 139652205404286) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526453) (lf 1080973872201596956) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099679) (lf 9150666050922397696102) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224653533) (lf 7305604285601620901902) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123705863954589) (lf 1144001176435408926) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971869) (lf 8412490009113151242280) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099008067021611172) (lf 1112492472791433248) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9482770506747171700960) (lf 8191093043734633545754) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 221195) (lf 131954482741360) (lf 1153011673150914596) (lf 221195)) (node (lf 57727112224777) (lf 8855139800492854706200) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 9372062976718496792620) (lf 5436465223) (lf 5436465223)) (node (lf 17114456239) (lf 8707556831907562078216) (lf 17114456239) (lf 17114456239))) (node (node (lf 2214797321) (lf 1008913530592428078) (lf 2214797321) (lf 2214797321)) (node (lf 7583834153) (lf 9297870667660967264284) (lf 7583834153) (lf 7583834153)) (node (lf 14967070931) (lf 9150666030031676768320) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 6051252709085342334988) (lf 2040055) (lf 2040055))) (node (node (lf 846764701413228684) (lf 1135032463510175844) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105016045559963) (lf 8855446047466539712540) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338081) (lf 135798813491208) (lf 6510338081) (lf 6510338081)) (node (lf 141304358985951) (lf 6936714440123032567822) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123708011454609) (lf 116559776448556) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228243487) (lf 9150449844055423057960) (lf 4228243487) (lf 4228243487)) (node (lf 57731273498665) (lf 891816092325429308) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375413) (lf 1044919782925271066) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286739) (lf 3408183) (lf 8707854079378573721626) (lf 286739)) (node (lf 8265006124671624741008) (lf 864786795630952494) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575583) (lf 1026930677478359080) (lf 12953575583) (lf 12953575583)) (node (lf 62129454227497) (lf 135802303152188) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 24191134965770) (lf 878294296514854936) (lf 8560289139485441769508) (lf 24191134965770)) (node (lf 128104447402121) (lf 6346391613663047041048) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989263) (lf 9150422825756193669166) (lf 6375989263) (lf 6375989263)) (node (lf 139653413453998) (lf 8191075019440519381000) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 101715631349897) (lf 878304193998700596) (lf 101715631349897) (lf 101715631349897)) (node (lf 434227) (lf 900812294920142876) (lf 434227) (lf 434227)) (node (lf 9224371956933029675162) (lf 9372081002112122585152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131113) (lf 8191075021639542636556) (lf 8121131113) (lf 8121131113))) (node (node (lf 990895282853224588) (lf 1144040762276560998) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 138001528610971) (lf 9150611967044938924060) (lf 138001528610971) (lf 138001528610971)) (node (lf 8657838173) (lf 1153057303420731400) (lf 8657838173) (lf 8657838173)) (node (lf 17114587327) (lf 8560027918612425900046) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 90169349832837) (lf 3457381) (lf 846764696245076000) (lf 90169349832837)) (node (lf 234211372563734562) (lf 1008911879311720512) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 141300197744801) (lf 8486529186987256873000) (lf 141300197744801) (lf 141300197744801)) (node (lf 136905372803301) (lf 120958292295760) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96217938927759) (lf 109964250284060) (lf 1153024867290447932) (lf 96217938927759)) (node (lf 12483657890) (lf 9297933715856727310360) (lf 12483657890) (lf 12483657890)) (node (lf 14698586323) (lf 8412580087702768582708) (lf 14698586323) (lf 14698586323)) (node (lf 141303419347177) (lf 8707709954294892953608) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 102814874558611) (lf 1135014320964337722) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098979476296319140) (lf 6862972507520915324956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218653) (lf 1080989268317175908) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 8560136003903971360780) (lf 17114833147) (lf 17114833147))) (node (node (lf 87421577519247) (lf 711654512695427100) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311925) (lf 6862999530218191224862) (lf 68723839311925) (lf 68723839311925)) (node (lf 140752589668512) (lf 1062947927746248716) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889525345) (lf 990869989521752078) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 21991843241990) (lf 3539321) (lf 8191345248612301635616) (lf 21991843241990)) (node (lf 99517413499013) (lf 131955623592048) (lf 99517413499013) (lf 99517413499013)) (node (lf 56080328089606) (lf 9297969755648862617644) (lf 56080328089606) (lf 56080328089606)) (node (lf 7315742819) (lf 1153057309863182440) (lf 7315742819) (lf 7315742819))) (node (node (lf 221203) (lf 878296496611885096) (lf 8560280150977884684358) (lf 221203)) (node (lf 12684992653) (lf 8265006119719660945432) (lf 12684992653) (lf 12684992653)) (node (lf 103367511432038389123694614) (lf 1117002671233892410) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056371) (lf 9445723832432693313544) (lf 2056371) (lf 2056371))) (node (node (lf 1946378253) (lf 126457260564582) (lf 1946378253) (lf 1946378253)) (node (lf 2023575) (lf 8486340029205837201436) (lf 2023575) (lf 2023575)) (node (lf 3542202753600629358622) (lf 1117024663211278448) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 114852675792889672121417788) (lf 8707854071681992327180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 53330676293663) (lf 774706006990356510) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399599773) (lf 8855401012569777553438) (lf 103916399599773) (lf 103916399599773)) (node (lf 128108474425509) (lf 1153057303823384590) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358772929) (lf 6936696432321592819738) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 110511187435657) (lf 107213927612460) (lf 9445579732637779984420) (lf 110511187435657)) (node (lf 15503532199) (lf 1144052853481914492) (lf 15503532199) (lf 15503532199)) (node (lf 15570903176) (lf 8412724198492798189612) (lf 15570903176) (lf 15570903176)) (node (lf 1135039063399366828) (lf 8190993954647226564616) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10268893331) (lf 109964250415148) (lf 1062977062656868432) (lf 10268893331)) (node (lf 11745419407) (lf 9298167903037351002136) (lf 11745419407) (lf 11745419407)) (node (lf 8053850136) (lf 1135017070146060352) (lf 8053850136) (lf 8053850136)) (node (lf 16980549861) (lf 9445372553860781031436) (lf 16980549861) (lf 16980549861))) (node (node (lf 85837127663781805736280076) (lf 1135024766928781398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526425) (lf 1008922875233304604) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 806221308240166920) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104127525053) (lf 8707556835206096961550) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123705863954577) (lf 864783497096069160) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401632412) (lf 8264952085320225423400) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15638257891) (lf 1112516662047604768) (lf 15638257891) (lf 15638257891)) (node (lf 9482761497348356702400) (lf 8117414153830718210074) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 9445732849527552720922) (lf 1335429)) (node (lf 10699552943005363372067) (lf 837768496401563700) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17114325179) (lf 1135017068535447592) (lf 17114325179) (lf 17114325179)) (node (lf 504460889471877160) (lf 1062952878165819452) (lf 504460889471877160) (lf 504460889471877160))) (node (node (lf 774704907479523460) (lf 109964250251288) (lf 9445777891021384646692) (lf 774704907479523460)) (node (lf 128105521160329) (lf 8264852997332330070040) (lf 128105521160329) (lf 128105521160329)) (node (lf 1827023) (lf 1117002670428586030) (lf 1827023) (lf 1827023)) (node (lf 7584194665) (lf 6936714436824497684488) (lf 7584194665) (lf 7584194665))) (node (node (lf 101165338640520) (lf 963877534721294388) (lf 101165338640520) (lf 101165338640520)) (node (lf 1532083) (lf 8855193845887406506012) (lf 1532083) (lf 1532083)) (node (lf 52782799994908) (lf 136353670561912) (lf 52782799994908) (lf 52782799994908)) (node (lf 141303956283625) (lf 6936714439023520940044) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52229017165839) (lf 1135043458626453624) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026805) (lf 9298275991627431346204) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313249) (lf 1112477078286237708) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841393) (lf 846754800640425998) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4764852231) (lf 3424615) (lf 9445579730438756728864) (lf 4764852231)) (node (lf 95119098552483) (lf 1135012668878323776) (lf 95119098552483) (lf 95119098552483)) (node (lf 869299194305118368) (lf 9150620980841263448104) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136904835899561) (lf 127555362160720) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927837191354318991) (lf 1026927927893983260) (lf 8560289152679581302844) (lf 927837191354318991)) (node (lf 3020201997) (lf 8264952076524132401176) (lf 3020201997) (lf 3020201997)) (node (lf 14698569875) (lf 963880283500363828) (lf 14698569875) (lf 14698569875)) (node (lf 1007667) (lf 8191246156226359771144) (lf 1007667) (lf 1007667))) (node (node (lf 120407194820755) (lf 963877535526600768) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564857) (lf 9297942725255005323292) (lf 1564857) (lf 1564857)) (node (lf 1135030266232520860) (lf 1080990367828803686) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114816699) (lf 8117459182130410602508) (lf 17114816699) (lf 17114816699))) (node (node (lf 122608365592719) (lf 810733704497758236) (lf 122608365592719) (lf 122608365592719)) (node (lf 33538661785629) (lf 8412526032412612132894) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023779) (lf 806232303759261710) (lf 15504023779) (lf 15504023779)) (node (lf 70926621089857) (lf 1152999578523009038) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 84122371432583) (lf 3473789) (lf 8560289137286418513952) (lf 84122371432583)) (node (lf 6641602578041397330052) (lf 1144031962760986710) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 8265006130714777223212) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722662957) (lf 630578719991365640) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 945853788618670227) (lf 116561320149032) (lf 8707863110767084290118) (lf 945853788618670227)) (node (lf 130304812884133) (lf 1080973871933161496) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976533143) (lf 1117009268303659066) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 8707908112678497615880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069837) (lf 139651400097918) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 954868684588318748) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195679) (lf 9372026976508780085344) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768221) (lf 9445732841830971326476) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 432363708182921240) (lf 116558836924446) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 106115557138589) (lf 8855473070163815612446) (lf 106115557138589) (lf 106115557138589)) (node (lf 134705812644005) (lf 98416626106394) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224686305) (lf 8191075029336124031002) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 7379382255801213173892) (lf 107215269789760) (lf 8560181053094384680996) (lf 7379382255801213173892)) (node (lf 15503581351) (lf 6641530511643681980440) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 9371954890327439704108) (lf 876635) (lf 876635)) (node (lf 17114734823) (lf 6051225685288554807304) (lf 17114734823) (lf 17114734823))) (node (node (lf 10671546515) (lf 1080971124496269356) (lf 8707863122861712195676) (lf 10671546515)) (node (lf 7583686701) (lf 6862900449926877265948) (lf 7583686701) (lf 7583686701)) (node (lf 8255152219) (lf 1135023667215827008) (lf 8255152219) (lf 8255152219)) (node (lf 16443547829) (lf 7305604284502109274124) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386186381) (lf 1080987068958376032) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622809) (lf 8486466129995403804700) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1112477078017802248) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 7305631307199385174030) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 123705863938201) (lf 1080956279210246184) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592315) (lf 954865386858692648) (lf 4362592315) (lf 4362592315)) (node (lf 15504007367) (lf 891811143516471332) (lf 15504007367) (lf 15504007367)) (node (lf 3440927) (lf 8117459189826991996954) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 7305649331493499338784) (lf 1597575)) (node (lf 1368227) (lf 1135006071808557108) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 1026937274548125736) (lf 1581121) (lf 1581121)) (node (lf 128108608659657) (lf 1112510067527876678) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 94568470126724) (lf 1026927927625547800) (lf 8191246184813662093372) (lf 94568470126724)) (node (lf 1044936279962468488) (lf 9297870665461944008728) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61579094270030) (lf 900822192135553076) (lf 61579094270030) (lf 61579094270030)) (node (lf 70926084153425) (lf 8191093033839028895752) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 32437673631771) (lf 1116999922052169780) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074917) (lf 6862963500321660567580) (lf 4094074917) (lf 4094074917)) (node (lf 123709890978005) (lf 1144031966519083094) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315284664) (lf 8191093036038052151308) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357615247) (lf 711652313672171544) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504365) (lf 8486258965512056012830) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010214945) (lf 1112497969007476748) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023808609) (lf 8707709957593427836942) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 8560181050895361425440) (lf 13355786375)) (node (lf 125905692565667) (lf 125357748519012) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027620231119008) (lf 9372062974519473537064) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789159081) (lf 140749501890640) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 88520417992841) (lf 1144021518205829148) (lf 9445777904215524180028) (lf 88520417992841)) (node (lf 7315234829) (lf 900822190256504856) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283858) (lf 1080980470881976372) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007267) (lf 990866690986868744) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952629915) (lf 1080971125838446656) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564851) (lf 954862087518453788) (lf 1564851) (lf 1564851)) (node (lf 53332690001999) (lf 1144052857240010876) (lf 53332690001999) (lf 53332690001999)) (node (lf 70926889492573) (lf 9445624755439914237964) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191210140627843104910) (lf 116558702706716) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4575080794195117834268) (lf 8855301933377975222302) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 1876069) (lf 891811142040076302) (lf 1876069) (lf 1876069)) (node (lf 141304359002353) (lf 9445723835731228196878) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 110511187370119) (lf 3408255) (lf 9445777888822361391136) (lf 110511187370119)) (node (lf 8412526040113556504708) (lf 1135030261064368224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 9298023798844391161900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 558507933760831532) (lf 8707493781512778776584) (lf 558507933760831532) (lf 558507933760831532))) (node (node (lf 3489857554) (lf 1035935127954047016) (lf 9445795924111591833670) (lf 3489857554)) (node (lf 1433647) (lf 1008922874964869144) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 9150611983537613340730) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131061) (lf 6051171644292049518604) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241394717) (lf 131955624009840) (lf 6241394717) (lf 6241394717)) (node (lf 8120705081) (lf 116561655595036) (lf 8120705081) (lf 8120705081)) (node (lf 123710025097375) (lf 8855473108646722584676) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224719085) (lf 5903651735997144842254) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357631641) (lf 1080950781652107294) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472861) (lf 900814494748737576) (lf 139101174472861) (lf 139101174472861)) (node (lf 1062977070778040484) (lf 806234503990509600) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141303956250817) (lf 7305649328194964455450) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 7379454317793767399556) (lf 123158389719136) (lf 999889283538616356) (lf 7379454317793767399556)) (node (lf 2751766537) (lf 7895909108658213191704) (lf 2751766537) (lf 2751766537)) (node (lf 1794243) (lf 9150666019036560490540) (lf 1794243) (lf 1794243)) (node (lf 16174932143) (lf 8117261021547782684680) (lf 16174932143) (lf 16174932143))) (node (node (lf 14429642887) (lf 878300895061114926) (lf 9445795936206219739228) (lf 14429642887)) (node (lf 4362444841) (lf 8412426952121298173980) (lf 4362444841) (lf 4362444841)) (node (lf 14832853203) (lf 9298167925027583557696) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 8559982881516640485388) (lf 1040503) (lf 1040503))) (node (node (lf 121506840682637) (lf 1035953271707844708) (lf 121506840682637) (lf 121506840682637)) (node (lf 94905178124558541550665754) (lf 9371909845535072895004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690051105) (lf 74772159815688) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093889002893577470014) (lf 8560009904213916385294) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 106113677861009) (lf 837764098355052588) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341807) (lf 9150422822457658785832) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 1062947929356861476) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 9445624763136495632410) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 8560027928508030550048) (lf 873787397950718084)) (node (lf 29140078370853) (lf 1008908580776837178) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862567457) (lf 8855446054063609479208) (lf 70922862567457) (lf 70922862567457)) (node (lf 132506789404841) (lf 1062958375723958342) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 351306061715726346) (lf 1144021517937393688) (lf 990895278289190972) (lf 351306061715726346)) (node (lf 12550774947) (lf 7084324427007554584600) (lf 12550774947) (lf 12550774947)) (node (lf 61579094270030) (lf 9150422829054728552500) (lf 61579094270030) (lf 61579094270030)) (node (lf 13577380161132188991568) (lf 846751502105542664) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3320675158540593283082) (lf 109964250529850) (lf 3320675158540593283082) (lf 3320675158540593283082)) (node (lf 134702859460773) (lf 8264916049926136627228) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510733455517) (lf 1117015866312949856) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523849851) (lf 7305757406889440149516) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606352326807) (lf 116558434271256) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860077) (lf 8264916051025648255006) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345474209) (lf 1112510063635562508) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023611969) (lf 8191246159524894654478) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 999887084515360800) (lf 13355901063)) (node (lf 125905692598437) (lf 138551888052348) (lf 125905692598437) (lf 125905692598437)) (node (lf 1859779) (lf 900818893063749676) (lf 1859779) (lf 1859779)) (node (lf 8855486620552901755048) (lf 1153057309057876060) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87970662170760) (lf 1008913529518686238) (lf 1044943972181082182) (lf 87970662170760)) (node (lf 59927477723149) (lf 8412553050711841521688) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 8412580091001303466042) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 1152996279988125704) (lf 2023651) (lf 2023651))) (node (node (lf 2214830107) (lf 14228717763) (lf 2214830107) (lf 2214830107)) (node (lf 1564823) (lf 9297969746852769595420) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 1080987070099226720) (lf 69825498701855) (lf 69825498701855)) (node (lf 68726792364093) (lf 1062926485121794060) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18144022470681) (lf 1116978479159509020) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472891) (lf 1117002669354844190) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 999897533097164814) (lf 7852630117) (lf 7852630117)) (node (lf 141304358969569) (lf 8707908115977032499214) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 92919001325701) (lf 107212585435160) (lf 8117414159328276348964) (lf 92919001325701)) (node (lf 6912532515) (lf 1135039057157390448) (lf 6912532515) (lf 6912532515)) (node (lf 15570903238) (lf 1026930677746794540) (lf 15570903238) (lf 15570903238)) (node (lf 132507057823917) (lf 6936615357632695353352) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 1144021519011135528) (lf 1153042459476590672) (lf 2080579607)) (node (lf 1433767) (lf 8265105198911463276568) (lf 1433767) (lf 1433767)) (node (lf 8120885273) (lf 1008916280579457088) (lf 8120885273) (lf 8120885273)) (node (lf 16980582645) (lf 8117206980551277395980) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093878285) (lf 1008923977362178134) (lf 4093878285) (lf 4093878285)) (node (lf 12416622761) (lf 1117002669220626460) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612319) (lf 9298276037806919712880) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653501) (lf 693632413309550606) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88521357598865) (lf 774711504548495400) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100905906333) (lf 900815594260381736) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892455) (lf 1112497970349654048) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171700928) (lf 8560027925209495666714) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1155085) (lf 136352529252472) (lf 8191345250811324891172) (lf 1155085)) (node (lf 7046766601) (lf 9150287705672744402968) (lf 7046766601) (lf 7046766601)) (node (lf 6376005711) (lf 9372080991117006307372) (lf 6376005711) (lf 6376005711)) (node (lf 139654084739278) (lf 6051252706886319079432) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 270361) (lf 1035935128356700206) (lf 270361) (lf 270361)) (node (lf 35187459457064) (lf 9371657643955939688476) (lf 35187459457064) (lf 35187459457064)) (node (lf 16846151899) (lf 9298239982621621616704) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 6936696424625011425292) (lf 2089207) (lf 2089207))) (node (node (lf 990879889489084556) (lf 1144039662764933220) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 138001528627387) (lf 9150593952646429409308) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329681) (lf 999897532694511624) (lf 70925010329681) (lf 70925010329681)) (node (lf 17249067231) (lf 7305649321597894688782) (lf 17249067231) (lf 17249067231))) (node (node (lf 7084274890716363292816) (lf 1008900884195442732) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341871) (lf 9371810772940340330536) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642343) (lf 1112497972228702268) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391797) (lf 1062934181703188506) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 18692905713670) (lf 3424567) (lf 9445723842328297963546) (lf 18692905713670)) (node (lf 8265006124671490523280) (lf 109962840899630) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114341567) (lf 1035937876733116456) (lf 17114341567) (lf 17114341567)) (node (lf 66527500738601) (lf 999902483382517820) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 86321394720901) (lf 878300893584719896) (lf 8707863092075386617892) (lf 86321394720901)) (node (lf 101716168319113) (lf 6641539518842936737816) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966972615) (lf 116561655742510) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 8560009900915381501960) (lf 1974385) (lf 1974385))) (node (node (lf 828750302635278472) (lf 878307492533633076) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 483379) (lf 8264898035527627112476) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 123159531028576) (lf 1810525) (lf 1810525)) (node (lf 8658034793) (lf 8560009903114404757516) (lf 8658034793) (lf 8658034793))) (node (node (lf 1302559) (lf 1117024662070427760) (lf 1302559) (lf 1302559)) (node (lf 16845856923) (lf 9150620974244193681436) (lf 16845856923) (lf 16845856923)) (node (lf 6510321697) (lf 806222408020246540) (lf 6510321697) (lf 6510321697)) (node (lf 9445881521099733975230) (lf 8707601871202370748430) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1105927) (lf 3539301) (lf 8117414157129253093408) (lf 1105927)) (node (lf 450384154677518370) (lf 1026926277821235264) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 106115557171361) (lf 8855464068462118993960) (lf 106115557171361) (lf 106115557171361)) (node (lf 132506789388489) (lf 135804450734160) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 783713206245908614) (lf 116561320050716) (lf 8191345264005464424508) (lf 783713206245908614)) (node (lf 12483674274) (lf 6862972505321892069400) (lf 12483674274) (lf 12483674274)) (node (lf 14295916691) (lf 9298023803242437673012) (lf 14295916691) (lf 14295916691)) (node (lf 140753663525096) (lf 9445579717244617195528) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 120407060603027) (lf 1144021520219095098) (lf 120407060603027) (lf 120407060603027)) (node (lf 1098981675319574692) (lf 900815593455075356) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103053717661) (lf 1117018065336205412) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 8707709956493916209164) (lf 16980599003) (lf 16980599003))) (node (node (lf 105014032031887) (lf 756690508969213980) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221912093) (lf 7084360459103108497438) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752589652128) (lf 1112518859728715788) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926889525313) (lf 999877188910710798) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1610686470) (lf 3375485) (lf 8560280130087163756576) (lf 1610686470)) (node (lf 125906229502117) (lf 136353670103160) (lf 125906229502117) (lf 125906229502117)) (node (lf 459414446226857990) (lf 7084387488397454164012) (lf 459414446226857990) (lf 459414446226857990)) (node (lf 8255283307) (lf 5239505895649074839560) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403111059) (lf 878300894658461736) (lf 8707854103567829532742) (lf 10403111059)) (node (lf 15906349229) (lf 116561655562264) (lf 15906349229) (lf 15906349229)) (node (lf 122609976631495) (lf 1135017069743407162) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 8560289124092278980616) (lf 1859795) (lf 1859795))) (node (node (lf 4093878299) (lf 131954818703472) (lf 4093878299) (lf 4093878299)) (node (lf 9076653869361316282518) (lf 9150422815860589019164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 4649011904371877330974) (lf 9150621006130030886998) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 114852565098911132447113276) (lf 9445723834631716569100) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 35736342732825) (lf 783713206245113886) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021037) (lf 8486511167091189219358) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307497681061) (lf 806232304564568090) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751857) (lf 7305631313796454940698) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 110512261177481) (lf 107214061830190) (lf 891802891542118436) (lf 110512261177481)) (node (lf 11745419427) (lf 5829873772398985314328) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 8855446056262632734764) (lf 745551) (lf 745551)) (node (lf 131957302001836) (lf 8707502788712033533960) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 10671562903) (lf 116561320181804) (lf 1153049056546455632) (lf 10671562903)) (node (lf 12819226767) (lf 9150611964845915668504) (lf 12819226767) (lf 12819226767)) (node (lf 1794139) (lf 1144024269400817728) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 5903651734897633214476) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521223397517) (lf 1144031966183538774) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 1080980469271363612) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 806222407751811080) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345131228) (lf 9445426598155821203470) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123708011454623) (lf 109962438246440) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298010295745849426076) (lf 8855247895680004816936) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15638257863) (lf 1062947929088426016) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 8191201130125690634266) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 8707908122574102265882) (lf 1597573)) (node (lf 11208532131) (lf 864790094165835828) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 1144024267790204968) (lf 12819226783) (lf 12819226783)) (node (lf 540493534982864936) (lf 108863664291910) (lf 540493534982864936) (lf 540493534982864936))) (node (node (lf 85771571798148) (lf 116561320017944) (lf 9445795905419894161444) (lf 85771571798148)) (node (lf 828755251310133384) (lf 8412426949922274918424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14966972559) (lf 1144024268192858158) (lf 14966972559) (lf 14966972559)) (node (lf 70926084186193) (lf 7305649318299359805448) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 828750302635278472) (lf 1008913530995081268) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466531) (lf 9150341751067296202780) (lf 1466531) (lf 1466531)) (node (lf 558499136593936412) (lf 139652205445246) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 141303956185273) (lf 7305649320498383061004) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 52228882915343) (lf 1144050657881211000) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026797) (lf 9372062967922403770396) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838161) (lf 806234502648332300) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841377) (lf 8117414147233648443406) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9597689991) (lf 3457383) (lf 891800692518862880) (lf 9597689991)) (node (lf 99517145063587) (lf 1144019868133081152) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231151800) (lf 9150666016837537234984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474212521) (lf 135805256138832) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927837191354310790) (lf 1080971123422527516) (lf 8707863105269526151228) (lf 927837191354310790)) (node (lf 7315234853) (lf 8412526029114077249560) (lf 7315234853) (lf 7315234853)) (node (lf 8043744303020015894674) (lf 1080973873812209716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 8560181037701221892104) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073901723) (lf 1008913531800387648) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515687) (lf 6862999529118679597084) (lf 1515687) (lf 1515687)) (node (lf 1135028616763703452) (lf 1117019164847833190) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846119099) (lf 8191246158425383026700) (lf 16846119099) (lf 16846119099))) (node (node (lf 7010483411371519295630) (lf 837755302262030364) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 9150395795362336374814) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369789603) (lf 1112477078420455438) (lf 15369789603) (lf 15369789603)) (node (lf 70926620958785) (lf 8191345238716696985614) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 92918464454791) (lf 3539325) (lf 8707863089876363362336) (lf 92918464454791)) (node (lf 8412526040113757855906) (lf 1026943870007279712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044231) (lf 8412580083304722071596) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930605) (lf 8117197971152999383048) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3557007385) (lf 963877533915988008) (lf 9445732873716808532038) (lf 3557007385)) (node (lf 130303739076749) (lf 1117002668952191000) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553951430) (lf 8265105217603160948794) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 9445777875628221857800) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569883) (lf 117661972848726) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639541) (lf 8412580074508629049372) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 9298276029010826690656) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768189) (lf 8707908114877520871436) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 432380750814494748) (lf 963857191340261406) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 139101174472885) (lf 9150620975343705309214) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081079461) (lf 135800021450778) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224686273) (lf 8560009910810986151962) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 7379454313395251101828) (lf 13423370384) (lf 8707755005684329529380) (lf 7379454313395251101828)) (node (lf 15503515783) (lf 6862891440528599253016) (lf 15503515783) (lf 15503515783)) (node (lf 58280156708874) (lf 8486529189186280128556) (lf 58280156708874) (lf 58280156708874)) (node (lf 16175128751) (lf 6936669400828223897608) (lf 16175128751) (lf 16175128751))) (node (node (lf 14429642899) (lf 1116999921515298860) (lf 9445732885811436437596) (lf 14429642899)) (node (lf 4362461225) (lf 7084261378811794538524) (lf 4362461225) (lf 4362461225)) (node (lf 6241869851) (lf 8412724209487914467392) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 693631313797922828) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506572230797) (lf 1117015865977405536) (lf 121506572230797) (lf 121506572230797)) (node (lf 9150449853405299277976) (lf 8855401011470265925660) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338141) (lf 806234502379896840) (lf 6510338141) (lf 6510338141)) (node (lf 9335178535360133824700) (lf 720654011073822734) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 106113677893777) (lf 1134999474738790440) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592303) (lf 8264979106917989695528) (lf 4362592303) (lf 4362592303)) (node (lf 15504007335) (lf 98417297195044) (lf 15504007335) (lf 15504007335)) (node (lf 3490079) (lf 8191246166121964421146) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 738678305187987488) (lf 1335443)) (node (lf 1859747) (lf 864793392700719162) (lf 1859747) (lf 1859747)) (node (lf 4362592289) (lf 1117009267095699496) (lf 4362592289) (lf 4362592289)) (node (lf 128108608659625) (lf 1112511167039520838) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1171471) (lf 1080971123154092056) (lf 8560181066288524214332) (lf 1171471)) (node (lf 1044936279962452104) (lf 6862945483724127797272) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6443114574) (lf 954865387663999028) (lf 6443114574) (lf 6443114574)) (node (lf 8657969257) (lf 8560027915313891016712) (lf 8657969257) (lf 8657969257))) (node (node (lf 3320549056651515281418) (lf 1135014320561684532) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 7852171301) (lf 7084324429206577840156) (lf 7852171301) (lf 7852171301)) (node (lf 139103322218715) (lf 1026943873765376096) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 8560027917512914272268) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014166282395) (lf 774702708455473176) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504349) (lf 8855193846986918133790) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 98415686582284) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808577) (lf 9445579720543152078862) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10134610055) (lf 3391859) (lf 8707755003485306273824) (lf 10134610055)) (node (lf 125906229436579) (lf 126457260146790) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027620096901280) (lf 9372080988917983051816) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 136904835670185) (lf 140754065293392) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 88520417976457) (lf 878300893987373086) (lf 9445795918614033694780) (lf 88520417976457)) (node (lf 33538124849165) (lf 954865385784950808) (lf 33538124849165) (lf 33538124849165)) (node (lf 16376307922) (lf 9298167918430513791028) (lf 16376307922) (lf 16376307922)) (node (lf 2007251) (lf 999873890375827464) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 1116999922857476160) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466535) (lf 7896017197248293535772) (lf 1466535) (lf 1466535)) (node (lf 69825498701911) (lf 1008923978503028822) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492541) (lf 990868890010124300) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8191210140627843072142) (lf 1008892088102420508) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 963880282023968798) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315726437) (lf 1112497969141694478) (lf 7315726437) (lf 7315726437)) (node (lf 141304359002337) (lf 8560289127390813863950) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 110512261111943) (lf 3441023) (lf 9445795903220870905888) (lf 110512261111943)) (node (lf 8412526040113757855876) (lf 1144037460319125600) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466154191170060422) (lf 9371810775139363586092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 558506284292014124) (lf 9445363544462503018504) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 3489890322) (lf 1080971124227833896) (lf 999920069864292432) (lf 3489890322)) (node (lf 3154436111) (lf 1026937273474383896) (lf 3154436111) (lf 3154436111)) (node (lf 9076798001593970114710) (lf 9150620990736868098106) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 6936615359831718608908) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477261) (lf 136353670520952) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 1008916278163537948) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 9150621013826612281444) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719069) (lf 6051225688587089690638) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521357631633) (lf 1116979578671136798) (lf 88521357631633) (lf 88521357631633)) (node (lf 103915996946589) (lf 954857690277183528) (lf 103915996946589) (lf 103915996946589)) (node (lf 1099005867797004452) (lf 1112479278651703328) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141303956119745) (lf 738675006653104154) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 106507) (lf 125357412974692) (lf 1044925280483409956) (lf 106507)) (node (lf 7046766629) (lf 8412417942723020161048) (lf 7046766629) (lf 7046766629)) (node (lf 14631420098) (lf 9372026947921477763116) (lf 14631420098) (lf 14631420098)) (node (lf 17114652879) (lf 8191047997842755108872) (lf 17114652879) (lf 17114652879))) (node (node (lf 7895918115861830975622) (lf 878307492130979886) (lf 8707908159957497610334) (lf 7895918115861830975622)) (node (lf 7583670313) (lf 8855148809891132719132) (lf 7583670313) (lf 7583670313)) (node (lf 16846135515) (lf 9371954901322555981888) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 8707556834106585333772) (lf 974951) (lf 974951))) (node (node (lf 121508719763613) (lf 1080989267981631588) (lf 121508719763613) (lf 121508719763613)) (node (lf 11585104750433446281242) (lf 8412724189696705167388) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6510338129) (lf 98415418146824) (lf 6510338129) (lf 6510338129)) (node (lf 115457138711704186634616894) (lf 8707583856803861233678) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123705863905425) (lf 864785696119324716) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228341791) (lf 900825489865179176) (lf 4228341791) (lf 4228341791)) (node (lf 62129454243941) (lf 1153019921904435236) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522857) (lf 990876586591518746) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 9463472261) (lf 3408215) (lf 8707601881097975398432) (lf 9463472261)) (node (lf 55528357437477) (lf 1116994971833925690) (lf 55528357437477) (lf 55528357437477)) (node (lf 8657575969) (lf 9150593959243499175976) (lf 8657575969) (lf 8657575969)) (node (lf 136904835915977) (lf 1112518863621029958) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2877899257575230226438) (lf 878294296783290396) (lf 999902477678149692) (lf 2877899257575230226438)) (node (lf 102266259734690) (lf 954857689203441688) (lf 102266259734690) (lf 102266259734690)) (node (lf 7516979281) (lf 9297996781644673400884) (lf 7516979281) (lf 7516979281)) (node (lf 16175177961) (lf 8117414143935113560072) (lf 16175177961) (lf 16175177961))) (node (node (lf 87421711769747) (lf 963877535123947578) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163571364) (lf 8412490002516081475612) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139103053766813) (lf 1135030264822464608) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 846753701128798220) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014166282383) (lf 1008889889079164952) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860061) (lf 8412490003615593103390) (lf 68723570860061) (lf 68723570860061)) (node (lf 140752589668572) (lf 999897532962947084) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889590897) (lf 8560181040999756775438) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 1044923081460154400) (lf 13356032135)) (node (lf 99517145063557) (lf 139651399680126) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 8264952087519248678956) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 1153057309192093790) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 87970662154376) (lf 1080971123556745246) (lf 1062958370958999622) (lf 87970662154376)) (node (lf 12684992677) (lf 8486340027006813945880) (lf 12684992677) (lf 12684992677)) (node (lf 6376054867) (lf 9298023806540972556346) (lf 6376054867) (lf 6376054867)) (node (lf 2023635) (lf 8191345235418162102280) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 117661167542358) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 7084387479601361141788) (lf 2023615) (lf 2023615)) (node (lf 69825364418639) (lf 1117015867118256224) (lf 69825364418639) (lf 69825364418639)) (node (lf 114852675792889672658419804) (lf 1152998479011381260) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 35736342749213) (lf 1134992877669023772) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665325) (lf 1135017067864358942) (lf 103916399665325) (lf 103916399665325)) (node (lf 7315693605) (lf 1044933529370951694) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969537) (lf 9445777878926756741134) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 110511187370117) (lf 107212853870620) (lf 8191201135623248773156) (lf 110511187370117)) (node (lf 6912598055) (lf 1144046256412147824) (lf 6912598055) (lf 6912598055)) (node (lf 13490503816) (lf 1144024268058640428) (lf 13490503816) (lf 13490503816)) (node (lf 139104396091565) (lf 7305550239107557474312) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838675991) (lf 878300894926897196) (lf 1044957166320730192) (lf 5838675991)) (node (lf 12819226767) (lf 8412679151501408124952) (lf 12819226767) (lf 12819226767)) (node (lf 8120967193) (lf 1026930679088971840) (lf 8120967193) (lf 8120967193)) (node (lf 16712114405) (lf 8190993956846249820172) (lf 16712114405) (lf 16712114405))) (node (node (lf 6241361933) (lf 1026938375871692886) (lf 6241361933) (lf 6241361933)) (node (lf 12416622745) (lf 1135017067730141212) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 9372063014101892137072) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224522429) (lf 8117261024846317568014) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 106113677910169) (lf 783718703803252776) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 6862999535715749363752) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13208400238713586335782) (lf 98417028759584) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 9482770506747171569856) (lf 8707601877799440515098) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1879154698) (lf 138551552508028) (lf 8560280132286187012132) (lf 1879154698)) (node (lf 89464347826474012186542088) (lf 9297861658262689251352) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 5436465167) (lf 6862999539014284247086) (lf 5436465167) (lf 5436465167)) (node (lf 139654084739246) (lf 7305631303900850290696) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 204809) (lf 1080971124630487086) (lf 204809) (lf 204809)) (node (lf 61575738523688) (lf 6420223628153316507676) (lf 61575738523688) (lf 61575738523688)) (node (lf 14967070875) (lf 9372026958916594040896) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 7305631306099873546252) (lf 2023655) (lf 2023655))) (node (node (lf 990895282853224602) (lf 1080990367493259366) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12685107355) (lf 9298167905236374257692) (lf 12685107355) (lf 12685107355)) (node (lf 53332689952801) (lf 1044933528968298504) (lf 53332689952801) (lf 53332689952801)) (node (lf 17249067199) (lf 738668409583337486) (lf 17249067199) (lf 17249067199))) (node (node (lf 8264866511433774596240) (lf 1026915282704957484) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523341855) (lf 116561655693352) (lf 8523341855) (lf 8523341855)) (node (lf 62129454243881) (lf 103359462211635) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473717) (lf 1153006175592775706) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p38087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ae23f906f0efa11e4234865523f21064180830305aa09f4868921f8d461a0a908c2a7003611da6b9c47f20de11a46b992098caa3e826b9c47f20de11a46b98655213135ce23f906f242211f423c84692412484c9158eb11d5a35cc759921f0b361df475585670aca0af427d8e4b016602a4918c03709a548ae904847f20de11f423c922b2462449c91a8f2ea45711fc837921108d248aa918c47f20de48c291ac0b324670b8c056523188f21df491782e3015e1a0c01386a3009209f4868522f88d21952916c0b323fa0024054520988fa48248ff52278b22127a904d1f908fe41bc23492270caa431c2c59209218d489e23f906f242211a4913922b8caa4352914c0af002a11da913c47924394896160824ca44702b4910c0af005e02fa90fcead1d664876279877d0b2e159a837d06f1f420acc7c5506f855241bc84c82af24364162837c2a905560acc837921b85c6357290cc59902ea13cc2b3852b0a5a1e0c90bc6e70ed1485601780b10151484e01780b501514846234865508fe11e47d09211242602cc054800923fa431c2c49208a427426420d8479240a11f48668789086640dc2ca9209125e431c27991f4a423449c799520f86e20a9a906c58f093d482684c81612411482e27f8132a413119c287520782ae020a902c56d093d480e2928c55011628b2900c77d213547fe23490cd23ee42528fec0b323f705d404751f988d240dc81191f7856619528fac567237a33c28f9c59523e31a6c24f51ef8e021bf42b051ed842200728f5c5bb04f618328f4c1a123a5479e1bf8134a3cb084416951e385c6084415347598efa159a3a7c74f0eb21b328f0cad109be34ca8efc2bf23bb084412842bd8e7a0af432a51db884a10ac1a351d986220c3c00e51d7a382442a8eac5830b2241128e9c2e3015d47463f286730fbd473e17180aaa39b1df42b051cb892e4726233850ca38f471c8e485770b0643ba8e4d1c721ba15bc87151c78af2163c2c290d6a38b002c04a42618872443c1a3845508ae0984243801d095613428e1c07702a201fa8e0c19b033e0d1a8dfc25b21f515a62c5849e821f0da408745658ad211cc2b251bd8ce211da396c0ef09a1103637e840d0e591e1e37e8786a3770f1c3948768a3731c7437a878d0ee946de185835f064546d6198832d0371461e2cc852ca2931bec8a447198df60d9c318871890a3461c42851218df644828d9c36d224146c620387c308690dd6183811506e946be1838374a35b0cc419681ae90a7214c42851ab8df60dac38951a989e2063c08b51a7867a10d28d2c1f30865468e0f78432a343031408b51498c6e45228cfc0f3233b128c269481b90362074427480f90a6203a8cdc61d232d46661ae8294a32f09942f951958b861b328b4c6fb06d645a28c9c6fb0c5a1c4a8c8c6fb22d11fb618383f7022a1bcc1ac80dd0fd9463e37d836b0dba18cc389518d88221a028bec6e522f9462e1b1914d880e10ba3f6c191065245343f6480182c23bc23f3c7e71001462618583cf06b61ba4191518790a620f23fac8350fe90c9e1858326a30b189c35351838e4a1da28c0c30b06b60c8a8bfc65d04a545f632d8768836b1ff441f41b183620cf40da517b82923b9a8bcc6e50cb617443608766a2ef1ba43b551758fce206a8b9c1451e8145c62038434a2df400c7a1813f208d20be41a882ea2db1bec36f8803065e1c4a8b5c6fb0dc60d8438948038b5a17ca3fec84b0ff91cb639687868fd31fa440183289053214c41451698dba1c4a419c8351065459e39286cca2cb1bb41925163861a1bf439686cc86430c2c190432586160c928b0c3f51abf1c7c1b9c30706e5357610882a097d70da45f54c1381ca04325f5c0eb02191dc627c8132863f0c2c18f476d8ee21acc3b64be196062f841cb8bea97fb1c0407584a309a12fee37d86df2289176e37d8d5c8bab1b9c3b744378df6304a088c5d50d6a176a084c11106620422219c437065a10ca5fccbfd17f21e545fd4d5d86d61b8438b4d4d99ee35343d68d5099f733ec6ae87911abd457e37585d0a2bb0da414a515b86ca077c08751598b6e18328abc2cf22ab008c048515386c60a548a8c33b085d453e1b38718a29b21044034455887211528a5c6fb22930dac38c46898b6e1a246ac44bb8e0211dc25485590e56134419e8786896712cc35b84baa28f1acc36184b0852f0c44076910e85270a4c1978296a28b0dac38b4ad9a28a2b6260bc36d0e31304e1b687169823305c60984d91821451656a914389b22b4a8a0c6df0e2144fe1569126a27b1a3489dc5b70ca544e61ad8430a26f09ec0245135842e1b32899c2c90ccd44c627d86cca25f0dec0cb8130a25b0b24334512b89fe11da894c2610521449e03b8080a24b09d4891c02b0091448636e8714a23f003488ec2c90121026e03c809aa23709dc88cc5bb044d445e1b28434a22b00b404d5113851601ba888c103068d443e37f8265068d4436206872d0711442e24880aea21308c4121801ca20f0da407584d322020434243803500d21152882c36503d6042a6adc36503ea043a617cc2f1ab618146164c2f8bee17ec6174ad789be136456b51038bee16a42e04d3986960c1411183a106312b5e56b8d39220303ac2684d478dee1be46a350ff87da0fbc64250fd807a116287dc5a90bbd08b6116823b0039) (ReplayFast.packedGroup 6 0x4a3e240847b08f2485475b8e29257e13e417180af0d06004c94752bf890211ec296816f1ff24af606292b8a57711e46b99214a57303ec06952879b763e9c2799286a40f481c29a52b59e7247e481e52ad88f24a62903c2b3090611ec23592ad1db6481c7b752ad8e660acc240847b255a4ace8938f38a55b0acc23d847908d24aac91886a322763cea955c2b3224d48c63be92b2a40315b4286506f8b0e14326b9c187234114d629a9091240a4aac29a909108fa425484c8d73255a424c39a9201213611fc7c5906f1bfa1ccc23c92b50166068494a80a90aca13ec91852b588fe3e2c23c92b30d464ad484b52b782fe023a95ac46922754ace3f087db06ce10b4957c2e70d05493e3f0924f0d054ab629a909108fe3e2c23e909520de35cc39984792556491c956856d255d4ac625e84e2a55f127c84852ada04613cc2969299213610cc20f8595189a022c5125299a43a06ac94c52ab8a6a424478e847f20de449a954c365085a0cf408652a7867a10b2952c0292547040402352a183164682949c0ff04fa012a942c02924f549462bd8c4ca33f1c048cf523781fa034a709ce130d993fbe07f804a9c3f08441294e13887a11da562c217003914d66b9873308f248dc56290bf25160acc39b90c11c2642ec2428f99248e42ec2428f990e6640bc20c8535030e2e8c0b784f90a5a15b470f92431fdb04040e84e1fa4be26ec3ec89b09747061c29dd23f23423faa29ac47924f211e485d84851f3240bc20c8e11247e3fac0c582e3015a02bc01b85350ada48ea29ac53b011614b457984f50a6a135c578453b97362e745d0853b0f862e8a709d0c109e6165c294859709e6384423c921d0efa4a12562d2371ae611e423f847d1fde49447f68ac525261ccc05981a1015a02a401c80371c261cf470f8e1d25424352709c1a11c26385486492a1a3b60b9c2cd877d0fbe08141b683469fdb430c39e90cc958b35cc23f8fef24a22b140c381a91fda40dc863858b253b056c91d4fed8e7a40c47f692918282164491d524d805e02c40554ac59ae611fc7f79251252641bc91b8479242a2b1481b90d51d6210643be924d21a21a8c23c928985c61a0a926c27d06052b1639e90c91d5640c420c877d08f248142b3856509f640c470a84d30b220404198833d01d610b45624fef88fa11fc91b8d730e6611e47f78175230e3e74923d1fd0166491a8c3c4f3230d3fbe91b847f20de11f46b98733249a40cc944818725363fbc0b784f90a5a15b40a9923aa51311f4819847925123fbc93cc16f09f249e2944c47d08fe3e740a09290a49b11fc6b9873308f213cc9268fa11b6e1cdc944524d9ae61ccc9268187035206ac94e8737206e3fcc2ca929f828248ea94ec479253240e47fa929b8282468294cc4f30b2e1df42948561233b1c048ce529785c61a12926c4f308f248a61719228a473009c02352379ae648e491b912724994a560d08758a5271cdc39c90c6a51742fc39e90b8a4a33e8439e8f9aa49b3ccc39e8f2ca47710640e75237a47235cc91d9237249a48e4235847d1e5e433439b90cf0b3a4a2c27c925101054a4623c846b08ce03148d0811b030e0dc41c9830105aa4a361538013015d4a2e399846b0a5a04ec0415237a4721ccc23584f30b3214b409d928d247211ac23f928b247211ac9488737246d4a4623c81a109e611ac04187591e694a3e88682a6a5133e8c2cb9287a43a1df42949285a33e158291dd239247611fc941523ba47248ec94352839e5647e4817523ba50648e4235923b251a48ec91c846b246e35cc39b9239251226ec94792851ed94a3e20c89b108661f642c889b6a51348e423592892517020c76c528988f24a24919528585c64a12941d23925064a1e9438f2b205e055c9475287a47211f48198f2f02ae4a2a941d23b247211ac91b80bb247602fc0178d730e6e4a0c0529239250d4a3e235928b251b020c795528b88d611f40418f2ea51306a40bd5287a50e11ac0418f34a50f11a423c846b0efa1a0c89d86a301063cc2942c47908d240e489d877d243e40d2941c47923a54a062338510a30713cc90e91830acd49fe27e8476a4fb12cc524527b84fa012293cc133003211da93bc4ff026949d610b82a68eb3166c3ac527386e20a8a938c42f24df100417082a6a4db1e142b3522b804648aa935c43d0d9949a62798476a4cf0b046ae526588320c02931c10103a54986108824ca4bf054c817525d82ce023a92dc365085949662b9850ea4af0d8c217525581664912929c2b5224d4946797814b1fdd493e16a8415060149368938f2aa49706849195249811e491e00491cea48b11e4919523fa05e05047f54d739ae642446b9923f08d2195485f515585824552921c0b11d51490601192258422489291fc2b3217d48ee0ae81531dfd48e615982b11e65482623580829ae711a423f906f1ae648228ffc46b0296020a8fcc46b240d35ce6b9847d23f206848ff522f85c60a9c00980aaa3f311fc83791f9245e42628d0c46b08ce46828fcc47d23f247fa915c2c1012947e66b9818708fe41bc23481a9247248ac8fc923f028248ea91fc4690caa106486a8595039d48e623f906f1ae606a48fc923908f211a432a8eb1247b00bc05891cea47311fc837923902ae0504776523b8caa3fca91cc46b08d2195491bc0831e65479615391e50545)) (q (ReplayFast.packedGroup 6 0x331e1868388976b0b8c1504535866210b2269c70109a50af608a8cc6823314d423d82bd08f204642418f8d0902427c0d090a324a648d478f42bd823214d4241848108f635cc7d38fab057a06647ae814708f6120c159846925a211ec24184811f4e4824159846902ea2ed48c352098566482476d42bd8a6a120c23d8d731f560acc2408fa7023211e423482bd1db647fc96852478582486610882a4a3ff487490c42bd856611a48ff82bd1f4947fe23c8469243a4a647d64d73823235cc29a848108f611e423491ff0342438492381c1256a435a8ffc11924aa35ca387c70f0fc520b6420882c9ae7046429a848108f635cc0d081951ff207048ff8f389ae714d4240847b1ae64b3c96ac15d02c23cda967d2cf02ba3ce2967d2d308f248749679230a5a7057479e52cf838211a494c52cb840607fc1b2842ea583051c777523182ba3cfa6b9c53508f6070423591e30a6a48c423d81c108d235cc32a526380124b0a6b9c47b038235ca918c47b03821204959847b038211e4235921d23c611ec0e084690caa11ec0e0846b0e6e487e0418f3e9ae711ec2358d730e7a478e0418f3c9ae711ec23580831e6d070615992ca823314d4241847b02323e3485181c105520abc90d905a838314d423d8119204a07040aa909d08f6120c7c690250902427c8f181a91ae5478e23d813b09063e3423c82e3015e00443b88d73827a3f8a5dac7330ca9070629a848108f6046484f84831f1a07040d48d731fc507065da853508f6046485181c1213a11a48f18654a3ef09f489151e388f61cd48f190a4a3eb022c4ea51e388f6120484f877d08f2120c7c692151d3a38148f180ad015e004c01c82a10d061a14160808b0d46416c14990a1100609d42dc8b08a3c711ec2418e2785c63e320e0c47b08f2120c7c692151d3a4094240909f09e648748528433083e498c0e04bb58a6a11ec08c90251e3e054429a847b02323c7c85182b524112d368f182d2906f20dc35741198a6a120423d8469169a046486b90e116071cf48fb4119a3ea2d3429a848308f611e47138e3321b63eac820815b08324b2c90f8119076a0dc417182a3054e49341608013042e3aec83c80ab04ea022c5da855d24621a14341843323362c0a08cc53508f6389c2418fab169a47d490f81a91ffa061c82090db02b611e439c90e90efa0464918ce33259d046623584670231487e23d84831f564b2c86d847908f6120c7d592bb208210640ad83b508f6410420c873921d211ec3be847909063eac90a8ebb05c60c0c13e921f21c9389e8fa8b4d0a6a120c23d846905664b04968923108f606a4713814102b63fda713d2310352061c159847b08d2195423c846b08ce1cdc39e90dd1fee1df408c8e27259f0dc417192cea4630acc241847b08d2054c91892d1a56a3e92967c6850d060a9c3518217042a17ca918c2b308d2195423d8479242a106439e92311d6a498e2b69262a59b004409c523188f2485423d873d1d6a1cdc86e873324614b260098250a46311ec23c92310d464a4c86c52c380260932960c2b3169a14d423d8469256a40ea95dc37123f14a360458c54a3f30b8c94651f58a6a11ec5a691f5258214d423d8b4d23ea11a415991f9256b1cf432a51f9a3f23cda901c479240d1fbe41087eea3eb11a4820903b057a3c025a6d1f5169a16945a6853523ea4aec2b692b50832480c0a992bf890611ec7d5847924c63aec90a8187035246847fe52038a6a47d45a68433256a1064279848308f611e49018fad0e6e054c95f85252591480e29a8b4d256a054c29a91f525762d3421992b5083213cc23d84792406061c0d492bf08f611e429292c30e6e4b2649c8476a58746847ff5203883213cc2199215153b4afc159841902122a7439b9202953b3af40808a9d0116266295ac47b25692d3629a91f52576120423d8597207a054c5a64b6fa45641d25a6c47b0902165c81e84191c5615b4961818716de4b2428c851516992dbe2cb87d90fae1014216833106ca06cc26a816f16de29ec26e8b88a593165c23c91a125923fe2961c419090211ec2418fa708f248549318eb6a5774b0c2cb847b256a4b0423d92c30b2e4aec95a52ad82823bba903c2e3244547d629a848308f611a490391f51f564ab47d651f5890211ec23491f521c64ab487052c982de4afe4518476a3eb4afc219847b23ea410420c92c925970aa4155921b20f14b2623d84f308f207040d492b9a5723ff2962c3b506e22ed295cc14108f611e406292b9247a3aea0e0c567038219cc49a8476a3eb13cc95f846905664b1496386548383159c05680af002a47d48de81c0a58f11ec23c87330e6e14b409d816f1ffe031495c923d1d794b16159847b08d24a6482152c3890211ec79c90e1056a4a1a95fc47b256a4afc960d1f91e794afe23d92bb88d20acc94c91f91e7d4ad6234904120864ab615992998e6e1952903c5350906120423d8479240e38c48708fab09e648740d681a925321d34947c389176947e615891f8a40f11a415992070ca92ed6171921083832ed462881c101162d42943c48108f64ad2903c5350906120423d84790e664a1c90387330a6a4ab423d8481207a4a3c0c392c1257613e48d08ff8a577120423d852d257e05bc75b92bb1ff14a3e240847b25820acc234928f22761a8c86f52c18276050429684f91ff1) (q (ReplayFast.packedGroup 6 0x27a042c079013101de03b8084906b12449444821891e4b5a40ec48d2439205e40e88168ff320743fc47f7903a1fda357c8410d5d201642088048fd720843f5420d906a0832412c835104920de42588369047212c42448119096208a405c84b10211abe41c86ae901320ec357432990160ca2403c8090651201640383288fe32014194420d8fe2083288ac48300f244528d9c6fb23651c663ea8718a3730ff48dc51978dfe465a8cdc6ff23351cb6255872ca3270dac8c9516d8c2645b2401c6ff1005462e3e1918a982f1bec60b51418df645028a7c6fb229d451637d914488b310e422c44518872114287ec43921f912be21d84ae8e2f1bec38b47138df61c4a388c6fb0e21033618880cc8e2b1bec38a432386160c8a2f9c6ff0be534e636d8d3888af10e422b44538872114a2d9c43d0b6544063809100899f1c0426744d78e02135a268c70109a1135638084d48a77124429d518f8f8e463a903c2c31ab92fee3168bfa9a8f1bcc6a3520380ee051404251ed802e0a7409b51e38e0e183a8d0c48908ed2e8e27b8ba2a2b700848f6510d832a12449094fed88e614aa709c2bb224d2d4e39482a48a7f00c429f4b1180ee01fa235c0b708d514fe019834688d705d40e0c01f011d069e0b58770834b03fc02340758afa126a039c073001201d2041c73d0a1d02060408083214611e408c868721221a44852848123c6427a041c11908f61a4c84c40818232020c903808125d61204870869121c5020608c8083240e1a1c23c81a50102069c2408e0f0382065429f41c1810249120d3d245032a1a1c5884081834a046404192070382069c24080b301023caa12bc289068d069e0d281190106481c0e080b3034d02062358080849f095c006824e8a7700e417280aa834f11ac0408f38834b04640419207034a069c29d8481207a435c0ad9280962338a423c853f950248ba29dd207034e119c85d902f217215d40ad850e834f4a2c24090d70e7a43820d2c1a7030e069408c8083240e11e45888481207a14ec94d853f1ff12c460d38187034a04640419207038211e4941925f23423fac29fc16f2491069e23c9233034b0464041920708f2069429f8187014a2c442408e291c5640f420c8b53034e120494d8ff8974713d43664b5383824a1a588c53f014a069408c8083240e070423c902f1c1e384420c92831746069e0d3816f16a6054c5884b5389f21d5c3a68b2da5c6384a588cb53165a10b41788363162114fe0d281190106481c3438479246214fa540d10d251114fe08c8083240e070423c9203249640bc20c8479247e4aec1da41a58106046490387332412061c0d28481207a106429d80b11d6e4a6c7fc84f902de14b42b68fec8a7712040e092b2834b061c3999207038242ec8178e1108324a0c05892430a7613e40d2816f09aa04040a9853e94e3000c022453f8a5a29c43e2915b150214fc53a523b8af648ea904c1190106481c3438479241248c69019231249713e40b78771026a002c0088095053602ba918c479251212047148479256948260418119240e11e485d920324f240bc91f92a11fd5481e23d847d0d264332041c4790106492c08c920925d611ec9778153023248249758083240e11ec9778419086648c43b68a2ca4634bbc20c84f3251d481e08c920925d6020c90384790d0e4a22903c47b2462481c27981c125de106421984790f0648cc0d4855707124b3c23d92c72571487e1468346969b2d340ab92ac969b3c040a58fc8901b0c5406b41818652207440640838232020c0c080b324121db4975847b240e4b5491881c1243e4a545a6837107694a5659181ef18a9487e23d846b0836487a0c0c08302321a1c23c920925d611ec97784190382481c918815b08661db462a818101162d4a918c7390e7a43a2903d0db0d2243720c0c433240e06a40c08b17169a4b6c944520988f2046434391e38efa4a228c1c2c124352a7654e814f02b63f2254ed03b02823fda041c11908d62a74059918325d611ec0e091e31e7a4b4c04151e382324bac23d81c108d61a4479f92310105460e23c84f3252a2a7608c92e925d611ec97781530232478c974843325d611ec97791830ada10640588479257e4bbc20c843309e62a72538c10914e1460e23d81c1083213cc23c92090e66460c0d4928f02823ff43488ffea51f070423c92c4a30713cc936856723061e0c35c86e70a5605bc947520988f614b4904808b258e31343d290e8a3c70464976847b25d24bbc8f181571e7a1a4479f52efa0821a4482151e3a5da11ec0e0846b23c64ba4976847b03820464348846b08f6487a974c1190d0e11e497452ed82321a1c23c92e925d74bac85f869b21a94bae348869321814ba63be921d014a1a0a96bc4ff03524b5a973d2e71dfa3bac0a18f20a5cf4b9c09f81591fc94b9e813814d1f894b7e15a92dea5cb08f414952e3887611da970c02b25454b7e15482af24363c3296ec2a725b70c3488652d9925e24ec3ca8936a5af04cc00880a89de74b5c7a0814f1de54b5e0a58163200130de3958786984330cc6108795186d4b46196810ca55f1dfc9574535880a14d40db52cf969a27da1c4c30d08160e2295ad10d23f14a3694681570282056c778529985c6442a946d28d02c6053c773528d9e06052c7e552558d8217cc3425209a51a14b26b9c2b1224d) (ReplayFast.packedGroup 6 0x4a0e244869f25054bce24292f2a6830d8438a533f802e094299ecf8d1d3a4cee01481a4a6730d841915337a43a445299ac5c526494cce1618250a66313dc27c8cc6a65f0aa4893532d974611da995c5010d994ca61719206a64f20ac40885c0a64b198c991c76125c71d445d192e30d994c860a292eea6330b0c333421b8236086c98c931f803e4c7605b911ca637124490a52818eaa1b325ebc75b0cc5086e10d811b1d3a4c640b38175250202cc8ab905b0592024400682a1054a0b7c66386c30d661b043948275097219ac3348bd70c52175a940ce9d263205d484e8167023604ec7c682c925014c6678f821b027601da98bc0ab03ae02ba8cac5c923294c563d9876aa62720bc4035301815200dc1a352fb8946134210dc2a92602086c00f80b70121086e98081671fc6031403d8175213a0aa409d8e9d25f6416c10d909108724a047c680b3091648c40488477001a4a24152528182363f8c014927b25f2428434f86690e664a0210dd3130436035a989c02b000d4bee98081670552046c8ab80b303ae07c47c68029240e491c97d8409198e4b6c23c84850e5e159c84f53118d3e199a982c35d06454c0678f92e982762c42969c4e90a1944460829110a59f133407b529589d24c0290ec2d5240d44d62048cc6862f04a42808503226a0a9208dd0a3243a3c7c18b846908f2389c84e811b01663e3424184852122427c94a92cf227642842f392fd24024292967d2cf243a3c7c96990a2a52b0c5c90e8f1f023602cc7c68485213e120c8488479252a428a967c317243a3c7c08d80b31f1a120c8488439090a427c713909d08f211a48518167011607bc0f89295259e44ec97490a0a59f0abc967905aa5d34bf432a90a50e661df435187e0a59f491c6ae847705c213f4663411b862e11e49828317090a427c2419091243a3c7c08d847908d2428c94a92cf25ae4ba482d52cf85520abc967530f851601aa08dc31708f2046c982cf8d260a068484f82e3090202ac01d9090a60b4c1418b411b862e121484f84832122487478f8e2708f211a4851811b252a194c2df905b058212cc4fd411b862e487478f81671fc6031409d846721460abc82d811b248d4c169188080a4031a8c9474e27862e11e490e8f1f1c4e02cc7c68483090a424484f843924d1389e18b9201243a3c7c0ba8479011e0034007847709f213cc944909f054e12147135201862e11e490e8f1f245a3e3424291ff213d0c5e90e8f1f21460c5c9008f8d032a02cc98284910a760b8c92680ab1d3a0024009803b011a0a9c160838925b6416c35986c1241220d434285bf04ea17648cd861b18094c360628149022d4c1618b92011f1a068484f81951fc613c498252898e5e0e22900c317030e487478f9289016e4802985c34725d703b4078801ca5130c5c8518187243a3c7c97592891d3a007c04682a90582416c2df930b0006009c01682272236424413990a108b601ba985c31725ef061c04252eb862e4bac97b9305830e48749828f1ea59f4b3c04653058276059c9778fe2a5ef13bc2748fe30332427a975c317030e487478f909d08d648069448e9c9c0715bc2854dff8dd612e2357c7350d221962250c73521490c5e90e8f1f260a428c975921d1e3e37fc701807925ee3a7400f80b7011e024409d816705823f8c82d84ef018a11bc94d8849022e191432380d7240214441fb909f062e1cd41b990a510261df43578565097a128297bc029243a3c7c97b922b26134bc482d53078bce114297bc02900f24bac90e8f1f0276059c7f1926d05aa4bda982cf8d246b124491a530384ea01160148044a2571234895404581fe0112980c56f0a194bfe01a801ca5fb1cd43488654a5f3031427792f90546046e1b8811aa5f7357497cc2d501354bde06280072536082490752eba5d64272978c27500914bae90e8f1f08d63a749758f8d23fe427c0ba92f51fc61dc427c92f0a5eb00a4979c18f01094bc60058019012a0b0423b905b0912449484852ef818a045a976c35f06414bae248922ca3ff12348ff52d780464b5a410c4ef09d23f8c410909ea5d316fc32952df8a7e01aa96bc2c101194b4e15482af012a4b3e011905aa58f4274962c15f16214a5634386910d1a429494a90a08b8b084c2e252bf8842202c40c52bb8d0a15942ee84bd088d4ae62ee8444a56b083c00e52b3902e216a957c5ed0b651d6627f8758a55b1df43f052a182be01da94dc4ef018a046a94ac5e7251f1df433e528b89124a0a944c0290109480e005877124054a1e24484528b8b17142f285b2a507179c34052798052011a936c0290135497e0ca9203a4063f8a92ac48b0076473a925c48b007602ba924c06508a517a62f48270a43b48748935245805a490e2618442a47f179c22a5233805a110a918c48b007602a2917c0350872456a8e9c03b0916474a404c49123f108361068808a43b0ad485144bb8ce212ea904c6bb24a946fe2c1849ea20f128c88351a988f612628a1c2b325bd1fb60de87eca1f712449574759891a1d62425c48d24d9212603d91a890831bdc8df483b8dde12da41cc4df22851dde37b90fa8bc31bdc2f045e38dee178a2efc6f70bbd131637c84c48e171bcc38547758dea1dda1bbc6f50ee90c661838376823b01ec08e411b80f6046a08bc07b022d027603c809c813f0c1418c409980f2)))) (q (q (ReplayFast.packedGroup 6 0x9520cfc2e7033e02b2410c45b10414ec62008cc6a75f00ec24580aaa75b1c741bb53ab8dd21ca4663832d0812481c19053a98f224e9e1f9842087e30fc421053a587b646da9d1c1210711348e6918c0b180e17e46024d23a746181c3008d22a74734bc2fd8d26a27744ec9d0c46909314e7e34991a8a73b11fc24c537b8e4a1e1a92cc4e924b147362799214a1471fd43ff50a189f214aa84ec5972049424625e9024a0b713e409b5025891a47327c6c14d09de143278fc6fb0c753a7622184db01a52a6624781a10151128623f84968437162c24b40a79e3e427474e801f094204ec04a82c9214648ac82d8f8d006a029c2df84890436115485085dd04ee1a3430640a79e3e427474e801f094204ec04a82c92146023c915905b05523e34053902508b6019403390a1022216fc13b868d1532071c1814fe38b2e14b27c6d0911fc63e329bac01100e1427e27f81b69fc73c7c84e8e9d003e128409d80b1011d3e367c6909d1d3a3c7c250813b003e029c812808f027a3f8c0168b5526ea427a84ed39d0872029c81284a1027a3f8c0aa909d09f24dec2458476a73b42449ce912520b54e7678f84a1027648aa9c2c6ed27094e6e13a9399844e000c02453978e52331a9cac01305414e4e2d686cca71f06044225389805a120c0425385848e0c829bac4ff090600b478f809b010a0b540c3912b0032006c099808b054112862509091014e40949c49385213a4d1c84f84ff090e03f42c3851309ca138c25e80a7204a07340e981870f464dd48525385894242449afc43926bd4856246847689433c7c9c2801f014e40949c484a11f1a02c490a909f268e42749c6c16f011d128678f8483005a4e240539025271a4e3c84e9347213e13fc042809b0886061c16a84bd094211dc851801b27230b24150538fa7123c7c0b7802d09064e3c97bd2f70ee14e3e0539025018248da9c6c0a7204a12345aa909e8943029c8129347213e158c2b5856d0efa1284289538b869e1c2a9c4c0a7204a3f8c9c3c0c5246d4e1605390251d3a4e0e07d938181a60004023537f818a497a9bec4f9036e102c09b537b9f1a00a405392a32049485624781a924294de64118740a6ef0e1c39853758efa15aa9b7c02916a9487e142921ea6c30564588533384224cca0d5c1ab035a0d1a9a6c4ab09a54d1e2ba92d2a67b1df40c3856aa6432e8c984c49108ed4b1e11b801ca4bf062c08bc4f1022d00de01b8039068d48fe2778189022d487600982528c231a0c30886849e3f029c8128f1f02a22c4478f51a188724682901c03f068d2d56242818d0109208601a821a85bf09ec89140a7814e0b7c84e421b891248fa08dc5730a15029e10d80a716aa424408d8f8d016620849b792308237046c10d80a70c7e416c70093031d392d5610d80a70236380474e802b16a93816150800d0129380600f80b7011d0b7e08d821b014e380416f463d8bce18f2700c11b0436029c2358e9d00522d56984863f859e008c04a45eb8592025216fcf8d01660a361648092814f029c5aa863e814f4cf42f58f8d016a00bc1468105258e380470282852222470416f80a696ab4cf42f58f8d016a00bc78f9321043601bc010905b055a497c90145eb8bd618fe990821b16aa3c7a2f5d33d258e17ac145934720b517ae31f9091267a0a3408d92c7264203e478f821b1c0238142f58fe3018a051406945eb806a13e490e877103c2065c0cc852b22222ff42f58456a43b13e400580cb00de07dc295852d0ec212da31fc11b267a0a3478f92c72642086c241802d0886111426185dd213e461c3ad91b30c7e0a2c9a6463f8c82196c31f428da67a4b1c9908f1f04363804702921d1f1a00bc05a8073051a0a148e080a703fa07fc201842f0b3a2d5290ecf1f267a4b1c90e828b26c14d1e9a38f1ea6e3085c2d9521d9e3e046c99e9321243a4d8682d9347855a4d1a9a0c6e326814d1e8938f1ea43b008490e8071006a44548485321a58e4cf478f821b0236116c84893611f1a4dac84f848109864c8407c84e3088615b42b785790002427485280d30eb605149a3852ca6434cf49b08f8d016a00bc963821b023638047029371051a0a1431a862f2382029c0fe81ff08064c8421753719e3e4cf496393611f1a00bc05a930f20b60ab410d806b26e2497c901909ca61f008498753619e3e4cf4963936102354db63718322a6c34d3422d933721214b1e99e8e011c0a4d849b6933d26c202d401792c71e3e086c03680730042416c156925f014e07f4131836305214d8678f936126992d5684e84b302be2d529b0cf1f1f1a046c90e92c5222a4d8484e5373890a063c04e5361a6c242429b8c21b1042057c286856d03fe4dbe0c38195261a3f8a9b6c10526d14dae0d0848f24254da605a84910a7647049095367816a4d9601793638922473a990c7d10cc54b1e99e92c7016a3c7c22e9231030e06840ca909f1fc613c4990535b8b3a14b2963cf1f26b64b1a9b0cf1f08722c440a28fe326bf13e48d0535d8dda0c9a9adcf8d1e3e117421c848908ee13cc27c909f1fc64d66062814510914d5e10b85d6a6ab093412885cf06454d4e3ad8668a6a3111416a934f8bba1a029a6d13f20b54d2e01581a4a66b124434f85cb26694d2617182a6a67b4cf478f811b227e4ca482d534789f23f8a9a2c503070e04da9a1c48524d9) (q (ReplayFast.packedGroup 6 0x14c43ef86e10e2d2b2e35186a1001a099c27c84f308e64a245ab82a7040e0b8433787d5037243f422e8ac995922d6456584d9159d2d6626e84db1a392b266888ac909be344a17ec4f309f2099c8da847508e617d417e85310eb61d7c3ab928927de2b9c0dc833906820d1407880ed1746085c18c801d054a2d645bb85f508b92dde2fa847316ae1c5c10387b90f9e19f42d68d2696b308ec1484b5781120b4c58fc02101712b9e19f93ec95b348ac0448325054a0fa494442fd85fa505a18cc5ed21f90bf628d826709f213cc23a84730d6a1bac37086ef179a0bf4944831903c610ac21281b9068203cc0788a7723ca34dc07983410bea43f422e8d2305220a5401093d294ef17d4239922b08d60a4423284530be6348a18cc4f925122f342fa84f30fbe1f943bf866d0ce606e415391e506620d04108846b0522119469142fd8bea10a41f483e30fbe1f9410382c5057e102c14e866d017206e40188331068203b400e829100b6348a133c20108522b6429894190dd61b843778bcd04ce1a1c3518201082a0c6457384f909ee4ec42798b1f014e051c9fe82fd0b6e3eac0c790e085fb0bf45bb84df14ed2c7e2798b0d893211a423f847d1f723e44159913c95cf13e42798ae71ff24e747b04ae789f22b340538ffd0566449c777846b060609f4739449d88fa127218cc20109f213dc9d884f30e8e0c647fd8acd88fa12623a3cfb7273a437a18cc3190e8e063c0a38e270aee2eac550c0cf15191d1e0a38f9286330af40c78fa91f2615dc59c8b4307322dfa15ecaf915e6137c533426795b214c4a0c86eb179a1bbc37086b90d62080427c84f708524ec4212842b09ea13cc3ed82670cf20a9c8f280170026084410a846b068e0a3c07b84cf0bce11246938319057a403c87b90e50aee2d5a15ecd2705790c665ad8caf019e2b3215ed3f3057a192c5ac8bbb022a330a15ecbbf057a2d7a17ecb8515ce033c65c426795b214c4a0c86eb179a1b8410084f909ee10a49d8842b082a11cc34082d505ba099c915846b283e0a3c154863b08ca34fc18c426788e61a0416a8ad90a6250643758bcd0dde1b84358820109f213dc21493b1084a10ac20a84f304ce084415282a90e8e0bf489383010d1a509217ec2a905f91d1e10084f909ee10a49d8842b084a2b64a0c86b10a621bac37086ef179a099c10882a5055211cc34082d5082a1d1c17ec63b04e60bf23a3c20109f213dc21493b10856109456c94190d6214c437586e10dde2f341338211054a0aa420a831988e61a0416a940c84cf11cc34082d5040213e427b93b103fe13d427982d3054a004c13384cf08aa02e4410806705a60c6455087468633080427c84f7276213cc28393ff17a20c6458682771f0e3f7c0c790868e8f2a945908b1f0c962c8a18cc74706312a865508aa5856a0abc1598f0c95432a840678c41188a192c6214aa1954a2a8c3258aa097a34fec8074bcd8d42198a5cbc6d527152e563f3884e961b2f343008bd0863330c45cb8b0d17ce2fcc38f86d9073e045418c4ae9819e2ba23a3cbf1172a1d1c58585fd161d1d1e08a942718662fa438f86d9073e0c663a383192853203c42354278bfa306c54dc4df15352e565cc85fd17292fc65fa85fd17e134be30485ff1a5d506e893941b222a3cc2a12cef51dc24dcc7a4542388e6508637f86fd0cf9507e04a941d801a0a92a0dd1271dc1506656c8531282f13d425b54118d264e729f8c475067201048ec4ff3a7e203147f953f1a7e23fcea088ff3222a3d92a08d4110d260c02a08cfeb1ce644947eb53f1a7e2504418053f1a7e244547ca8f87028e2032a08c69328224dcc7cc94159efe504e8928e60a82342ec75b912520e9503e0a380a6995b13e42798cad281b4ffc1804cada81e503465680a6a81f4fcc7f891a91ff532b6a068ff91fd63f5c2618315195950363458300a8170924088540988e61efc6e8c7d50cf92d5e5ab8bb9022a33026e5cdd11b9a372ca03c4c3280b15dc68854038c3e1c5aa00c5e50e2d4ffe27c84f327fe403c34c8ffca7ff4fec9ff93730d323eaa9ffc69921c14ff657d8aeb07322bb29fdd0f726e63ef269fc4f909e634fc18093f30d263ea49b990dea7e71a4c7fd4d3f8d1a16dc6924d3b854e49d41878ba29a6f19e433787da95b30804239851b0eae1f2c3dc87cf0cfa4fcc41ccad9107234ec26d8d3e907320e426e8d36a7f3370488a8e1c84cf11d400b8013001a03dc13353f78a7e01c2693d3f71a4e34943038d309a4f18143048d26a7ef3024605860318094fd634c91a8a7e71bfc27a84f309a20ce45d185ed099d4fc68668ff326e63e829f7c70109f213cc07981b925124fb619a840f24ea2e8a9f5c4f709f211cc17193e925124794153800d23f94fa610093b123f14f9e349849aa7cb061c2b153e3a58a41fa9f0c4e90ae214329efc73d0a254f768e18f16a7b705549a353d989de050c83753d7805a11129eac47d27914f4e07880e700d94f4694d80d7073214429e7c73d0a214c36277930ca79b0b2415253cb805249b41748048a79315dc24b53c786fe4f1609b80170549110e0158442a787160c24b53c1829a2c429dfc37f026d4ef6248924ca777096c2fd827ea7730934128862522d54ede1a085f284cf00748ec8267068d1c9e393847687fb0ff41bb53b58bf21dda9d9c0090026) (ReplayFast.packedGroup 6 0x32be0c7831513912b66350866894274e8c9d8820485bf3c647a785bb1965092623984f909ee01640bb81750072147416f8a8115b22fa412482a50586284a621ced71daa3b84618c31504ee08aa509c51f0a3a05dc0ba813b179a1a8427984f915b22efc16a8b1117ce361c76b8edb14263b525f3c4f309f22fcc5f38d891dd6284c7744be789e613e49b98d9f1e463c54509cba3062a170ca12869904ee2f9c5098caf00ce0a4a5f9cf3926e63bba5f8c5c317452c7e34c849895b31c0437d883886333b8c7a593731ded092616f8a8100b205d40bb8be9054a0b4c56c82a905aa11cc27c84f70072147c09d824903de02e48e8831908962c4427c84f3284a30c458f8edb23523b6258fcb1f26e63bbc8d48eec963f3ce48d48f2e889713d427c84f30b8a18ac5d184cf17e10926239847509f213dc02c817702ea00e416f8be9054a2a041698ad904922c7c11e82dd0a3a08145f986a30b8a2e8c8ec8c4327e2179ca04844b0c81310e2e28ba3067213d4279831900e6135c620c62b10712fce23984f909ee01640bb817500720b7c5f482a515020b4c56c8249163e081411e82e105ba13d4279842b08ea11cc2e886c90b5a476ca0492df17e600f422c8c3381de00725f9c461099e2b2256cc2df150201640ba817717d20a9416982a90a3e0b5423984f909ee00e409d8ad917e617149b886790cde17b43f081ef08c213e42798077284a28e4618c68d27fd2fce16a8175027613e42798bf317452fc66e5807717e12fce03b8d8917e3367c9b98d868897112c41c4ad985be2a0402c817502ee2fa415282d30a3e2efc18c8ad917a12fa6187821717452f46108802104a52efe8c0832306c2474218cc02109ea13e423a8473006a48bc8ec80cd01de0c645d14ad9851611cc27c84f700b205dc0ba803900420b7c10882a5163e1474540851f15b24dc48a28d3695b313d427984751746465c19c91d909ae013c102940910712a061338d3a85bf13e427b805902ee147c96d8cc727621f843ef832d0d461c5a01cc2e3262e0024009803b005e00e415082a7061a4b6c6638a810d0a0cb435086a310060b4c2f9829504a61ad4191405989ee13e4239805905c6099c16f93eb27d21d6c5e69289177634ea16fc05900b613d427c847508521d7c15f82c5040e080429880b50142066c16f86ef07c60334012829d00390b7e16282bf05c6099c15484f509e611cc69d830d174613445658ad90526118c89382fd177e0b7c7958f391e22130c13d8c0085bf0b7c2bb8c8b18060bbc66e42df9e2a0b7c7974bbf9ca2392ca038e4c95b311cc35185e50d012b2e2f68458932f449c17ec4631e923cc426194051e75099e239823f8dfe1bf4342405b85c613d427c847305420a8c009830f042e02ac88581e325121d7c1f485310dde2e8c8b186fb0fbd016627c84f304ce46d402d8059132e4a24214875f07d20bf4298823f154b1bbc192499780b2016c27984f904ce46d415282a3283e00341878211042a085c17082fd052206e43518345063e2e8c3ab870d0cd247440f1823b1352265c06789f2847708ec5528ac585620ab4831423b954a3c9c078c2ab1e31016602d84f309f2099c8da80f100b22c7c3ab8bbb0a622b2c5e686ef0dc20f8c8e887e523ca0a9c351922b2251016627984f904ce016c07891b5001a08ec5ab82a703720b7419c834505220a3c7008059040e10a4169875b179a170c5dd8ba281e346d423a928908160ee414e82bf0372081c1a080f101da0a3c02c801c80b7099c27c84f308ea016c5628ad908160a7497581b895b32b1402d8267163e1d5c56c8530963f13e4279847515ce06e41a280f101da34ec14c801c95b3099c02d8ac50a362b2c27c84f308e61bbc5dd86e107c6387c5e687df0fca1dfc351866d03720b4c079846b21fa2efa565c4f909e611d40f18429084a023c0dc834501e203b400e821105320b4c69d8bbb17992b1602d826709f213cc23982fd25120a941518013061e085c17081b9068a03cc5d187570a621b8469b90fd23a2078c035845f15910bf627c84f308ea10a43af83e907ca14c418586ef081606e41a280f101da2b145d1405b89e613e413391b5001a016c152928908521d7c1f482070a621bbc56c8b1f0649016e5f4826709e613e40068b57037203cc17e84290ebe081c29884f50172016c56584b6959f3c5c2df8f4e95971b8456442fd97d20bf4567826709e613e40068b57037203cc1a2833908e64a2456582a717ae19e416990fd26e200845d187570a621b845e84be985fa2b3c13384f309f200345ab81b901e611cc2358089058a081c9448acb0f721efc1538d3721fa2f4631d8bbf88c22b2217ec2a904ce13cc27c800d16ae06e40798345067246d4239824917762e8c18c85ad05fa1a8c2e1868105aa0a6c5df82d308d6022410384151fe52efe214875f064a0f8a17ec4f304ce13e40068b5703720d1419c8bbb174616b423980f306320aa417e8bbf0d020b54a0582c928352efe12486a102212eee3ab86eb0a612b3e13384f309f200345ab81b901e60d1419c82fd08e62b3c341867d05aa2eec28d8757174617941548bbf0112449ca124bbf840e1f2c41c4bbb88e619f427984f9236a14c43ed86e128022e8a5bbca3d147228d43258bd096af103c20582a6959f1a8c27984f904ce46d456584290ebe))) (q (ReplayFast.packedGroup 6 0x13e42798473040626cc05c82e300b6099c89a80af05522e8c2f785ad0bda03a48ae84d708c2321c4cb82fd0539147627c84f325122b9c54082e30a3926ce081804d019a34fa3a3c0250ebe1d5c14c851f0eb613dc27c84f305a6016c4d98be9068a0ccc19f942303721a8c3a347f9a5b61a0a3a3c0250eb6044414c87570ebe147c01c805909ee13e4169805b0e8e080c4d9821517d20a4413387f91dd2019405c49b39fe60a823fccda31c82384c6f947478eae1d7c27b84f90f9e4ec4a118be905490a6601287570ebe147c02c922b25da0a6217ec2ef18210a766718cdf0c0e2fda14cc46b004a1d7c02c84f709f20a64663833d25a10a66012851f245611ac3ab875f0eb6359c01c805909f213cca0f8a8105520b5416e82e305c2147414c86ff0cf219bc5d187e30bca17b420a81f523b603ac23087f8853313cc27c8059004a1d5c54082e305c2147428f941f053248ac3ad82a908d61d7c28d87331ace13d4239829d17464dc42da81110d4619f43dc820301120bf43a380a71d2239cc18a814716691d1e3a38ec91cf63a942bb814716c91d1e34986588a3b039c0dc42fd81f211d489480cd2472007214ec34506660432012c4f51b7a12dc0128dbd0a3a01643a381f5011e00242798bfd08e600e427c84f705fa48ac552829d196600341538d3708b211ac16e828f05aa077c9168415283e0b2415486eb08be389c3fccbb7195a26cc08a8a188e8f016401c8dbd0a3a009491584f909ee0bf4552829d1966507c164846b09e62ff46b384730fca1f7c8e886870d461bf433682a724ea0a4c0888013001a085453b845923ae023c2328746853b10a45de402585fa36f46b3803900b21fe421487e50fbe474435086a30dfa1dfc3368b77004a2e8c5f4937105420afc08840258a3a13d427c84750dde0fa415f829d004a040c888853f019a09c402e801c804b0094894810c96ef14741f186ef15011fe617e8dbd0072359c02c84f709f232cc3fc86a115b20b0c18c94230dd634ec5f48c4317ce009489447f980b200e427c84f7196636240fa847303be47e42798dbd17fa359c27a91e505aa0b7469b8bb90ff2508c62191db21fa12dc22f86eb0c7245746938b7697731bbc5df47f98d461a1c01c84f909ee32cc6c484151b7a0bf427a84b70dd6479416a8301055232e411d42fd9b7a147401c805909ea13dc27c84f308e60ccc1b28369020a0d7c88087e50fbe474435086a30cda119422887f90d6a457c6918bb905fa32cc8f242fd89e60bf499783e8977301641af83651b7a14745dc8bbd858a0fa25dccdbd0a3a13cc02c803906ca1f94351810508ca11cc27a91010fbe19b422883690d420ccc8e887f90d6a457c691868709ee13e465982a7001a023c8fe874783ba1d1c5db8bb90986322460082ef19b52ee67cf818f1fe12ede5dc8bbd09b22eda3fcc4f5096e2f4489a42d985b21fe44184dbd8a6205d46de513589f211cc69d92db0d0944a623a906381d2039400e500fa8462e8a7f9c2e105a6331c1524dc9a26a0a926decbd10072016427b84f90a6232cc0f58d898fca474435091e49acf1ae41868a8105c60b5402c80f909e6359c6c492791b71362679393d51b7935f616280a69acf1ae4187830d054a0aa454082e305aa13d427c84f31ace11ac25b8bd11afa37249b98d7d1b0e36246d94dc99afa367c7038d89829601da6becd891b9235a60ae80769acf35f46b393731ad13d8623f809a9e4f11fc9364ee99a4619bc6934e278d46190a6e5c32b06720432609cd832822359a5f3c2dd05c20d1a5e8c1770ebe14c2225c277184d0b7e2e882c30bad00e601c84f505be05dc3af84b70a610b7e01c805906da1c5c37d8be909ee13e423a82df02ea11ac0868c1306720cf407380e91746331c00e85e5283e5024044820285bf0db419187170d4613d427991010df62fa427c847305be18ac309868108a219f496d82a517a20b8c2258ba297a317142e182d288970aa435184730c2619f43d9868105aa1bec27a8bd105a6112c25b813b0a612f4627a85cb096e14c409d807717ce361a16fc32317d20b7c5d18311061a0ce4152810d17a20b4c18cc75b17990b7e2f29370807301641b684f509ee13e427984730eae1b8438686e30dbe14c45e6813b02ee07a40ba80390632040c0668bd105be449c586c2b515890b7e58682de98870b74170911097a334fc0298bd08633043419e8cc723ca0b546218cb90552449c58683189887119411d8a1385a627e2124c2b500ed016612492e900b1092662182490d6a11cc27c84f700b205dc0ba80390a3e147427a84f31b960c6416a91e525b6331c5098cb30d0a0cf419d80b90e1a1b8c36f85f3019a48bc16f4dcb9886092423984f909ee01640bb81750072147c28e813b09e62c34351870d0fca32cc0f791e505aa2fcc3498a4497e72fcc76d4d3f88ea456a586cdcb0d2634fc2bb8b0d1e91372e79c8eef10923b6a69fc6931a222c347704d1188fe126a16fcf191e4e0c5416f4cc38d161262424c0c5109132e61088d5d04aa093c16e8021052932ce96d93b10fbd310e124847309f213dc02c817702ea00e428f86a1179a2b642da86ed0dbe17242e782a90fca07bc0ec817502ee147409d84f909e601dc6214caf862a08aa621cc43148a32cc34c80a71e223ce46578eee99673c5c77a8f491e4a) (q (ReplayFast.packedGroup 6 0x1b042eb5301a93a11628e0d1c12601527638080f3068d3c7e37f8f1ea9370a947f89356a9331d940bb9186a92f1b942eb546781ce042a40dc791103548fe0a1923ea8b71b5ca334c898f46516a14ccc890361099e14c8266a92711ec10d54738286497a900c48d2401441e3809106836b0d3c0da54698d324e72a2ec79f28b949162419244804b167401252cf807a4b3a794c2c31e510de61638378a8a317dca3451f9804247e292ec0b324b9510e1f99450a7af120c9eb45e18bf61782697c2bf1a5d2b2e2448acaa8071b84a014bd18b3a2f429d5c3c32755067e248819e8eb306643ac529b82924a6a420c5fb10814e961e69442954b0d7c55251e98dd24e928c9c0eb23391cb6380872ca31b1b7c8c9512f8d3e19a2532ca63145e1e8c53250b789f205ac29650b58eca19aa858d18d0cf9126e2c4849aa14b03e406a4cdf88f6337a84dc4f902e214ba832c169225d40b60cc84ff02d204ca1bcc37905453e5e16880909d4f3a9c8524f2980420a2c10885cb04a13a9e8168f2923d23a9c89f925320ca42dc99492071f2e0b549ce91150d32426c41090b4a15711fc9e1502da14a524c8f48ea7215611fc23e847b1f2e42c484d936b08b640b4a4a90b4a15747a4753801f092e2c5ca398583215552562c890a0a92747a4753949301623e5c053847f016e2c5c8165493a3d23a9ca49846b2156029c2c18a330b3e4dac2508f96a92747a4753902d014e164451985a70382148c5185491826611cc054548d88f6125a8f4d1e921494ac628b8476a3d352340d280291f2e00ac84d848b004e4ac48f4902ca91f11f42b88496a91b4f54858547588fa51d2935c43b24d54e1e09e9386a6ff04f49bf548b859e19aaa44c467092d4e0607d8155270151ce81691fd02ea51cc7cb5487a80a4452a42c4e9090211baa41c5dd19bd52062798599091a34eaa3fc02b248551f65d191a0a8f700a423f809b00920bc424c52b181f64a947cb80a70922012c023827d004e00ac85a909b0bce11642c892b0a51304bc9445473a05a51cca3d90b6a8e73804a398ea6a8f7504405354798d261262a3bc2a9054151d62bf8496a8e718fc9819064a8af11fc6614dc99b920a82959c3f90e420dcc9598376836b515c0da8b96a56b10e401f92b4a4871204921547181d6042a33dc67b08ed206e38e881b275151be38f8742a8db1b5c38f864b0e814b9e0a281491e894a3694692e6a8d71bbc8db546984be1ddaa33c3a90ca21d02a32c6d30c0e518e1ab870aa8c303cc0dc545f901e357aa2ec6d10c121c2aa2dc3550da20e4c38f84211037206c3a054598c66452aa2bc6d5013d0c863748320a8ab1f2c1b39120a8a714942d354518f221dd638e8774a5a3050c968544f8c3e19f2a26c743104620faa25c75f0a5951261ae86ed04820c928a3d1470ba9511e1b086e3064151162418e1ea8871bbc8c054418eca19a2a1fc43908762ef2a1ec875003950ee3d99120a29b0d9c3df914ca7a701bc9e9921ea8730d9408554378dc210daa1ac265052150ce1b48346a8630f4421953bd85c64ef2a17c02106360a1c126542d803e02dc916542b858a146aa13c17927e150960b78094a8371a1c8d454198b06126aa0bc06d0c6a01aaa06c37f035204d2a05c2a924354efe27c93bea3cf13e40b891e6a81313ec2b05407807600726c4c2ab1b11501616a9266a5eb121497a5401858a024a9f8c02327e14ffe1628094a7f7162c24d53f380460b2c04853f1859602529f7c341051d4fb6343939ca7d70d7c18f53e981fa07329f2c03500dd4e8e2c88494a717189c08853518f3a338a964c00925914c1e01a8454840b03e42b68204a5db05bc0e052d18312073a936c0c7032604ca91cc35d063d48ce162922d82e60232901c2bf1ab947e6140820f0499475e1668d2ea3a3173c2e386cca2b715c424e5145860e0fdc0c0513786be04322f0c25b0b52178289ac3d30ed944a6248803b0bda115287ed15703e218fa850c699093d403e1bf82a29a77120c69d4ff38b9e171c5d14ff185864862774d1cd1c8330dc23b4e278b960b3c9884e1f805a4d4404d4dbd84a2093c109831d0d99368e16880929b131064181408382b615d427480829acf055c03b4d3f8b1e125a69dc02d2466021425e93e49a6f00a489b4d2f84220dfc1524cdf8056111266dc101133532e62e58664996702cc0d09230995b1d743324c89802e031c643cb57036d312601e9202988f05bc850410f80c6043a621c0e70ac530e634a849e980f387c1694c01862a29b25f4c13f16212efe2449306977b03ac2694bb9801248725dbc47f162d2dde23d8b178b22125a4cec0fd13392b9e31a829295030e3c5074a77890648ca4d9c2c101210ade0ae82b700ed265e0ba80928e8f148437387668bdf17bc7c285b71f0d17be2dd85bf1f79147605d84330b4e146e0bc809485fb1bcc1ac80dd10090a761078475004200cc00e4299874e0eb41cd8c9280b301641338b13071a2c5a133c05907220e5c61d405b9a5e302c2fe8c0680b32c5461c83a3188d00e601c8c55188a0e3462440398072311c1cc8c3a80730e4c1d28c38804b359c01287570e8e00e435185c5201d00e601287570a36359c02c8473007207d43dc87cf284619f43418ba30bda310c2308a3080730164012875f0eae14743a382990a3e146c6b3803909ea) (ReplayFast.packedGroup 6 0x19629b2c0b326c54c5e0049362a43f02cc8a1c2e3294d44ee05993649b4f487c88880728e1f0b8c34042e5a9ae44ec23d804b08f211f417286930e1e369c8df95289b4f46fc796470f8096535c89d847b08fa11e417286930e1e00ec23480432a2e127c906856d2a4e3d34171910b262e066c26884a30a622f4439991430ca91c3e79781a1103a483479a42e58086369c6d28f331e9600eca8b81a1035a133492582e5068e54b47a291bf0d0e1a6c34c8f531e9e166c3be91db0e1d54b60d0881d1ea654ae34d920caa53549c7a0513ba8f244eaa93c1a123a544ee025913b27923d2a89dd3c31e8a068469f913aaa431cf40a7850ea9af012ca6b8e552a4a548472755258b061a4c24f55218d262b3472881a1093e163c40e8e56a9eb189c23054f1832a069aa72c3e905360f8aa6bd36700954da63768322a45351ac19186e90a61473e01780b5158e4da273ec72d08b12b1e0108105296104ae131829081ab100c217404b825603548e79229009641048c1952294e3106c821404b809648a4563810114e24e1c73e94f11fad29c65389520958f43842bd937f1ffa53c454fc41929c929c6a138a7129c25492538d42714e24f6c08994d694e34e0486b404ba9ea48a402580ff153e405c2df82af04ea29c41134a9f81fe0424a938fc90352538405382b329da40ec2598161158e2a7c539845f011648c2a93c0c501a6051c0a480a7284e40eaa91c101202d53d60259229270e0404a918fd7270239f483994f5014d548ea91952529c25482a92d3811fed548ea1395219cfa029a080c5bf055e4e6a025d22920820404a90907904ea012aa90d229208254847fe938129da436aa90d387208148a69148ebaaa3f130c49f522989223a049148eb705c6547c75a84e9010641bc053814329c239caa8fceb70af63814053951f09f24d7c23b8ea908be10ec26184cf127d547e75b923d1ce5539607e94e4a45348a49c38e72a39f03540958e4d1e0202fc95182d98922009c8e740d58256035416c509189ce4242a8cc1550a25545e22984590bce1192249c5f108b1035606a84930d2611048c19517237e4062a8bd18309260354220869309224e7c80a8439159a49a480d551588ca1152249c0d50926460c80f8fef84ea3fba06ac49301f6164491381a51cfa428434d800101aa13940258275036953ee10985b2a74311642ee860ca64f177422a4e7d834a054c00092368927124c7449183088239f27f1c4f31fc5124ea7e94951d9a2c5c248847b1d6200ec2f38459244e12f4249951aa3bb008c16091dca52f1e0c39845e38bf6105e2d493270bbd0b6620b85e305b144f6a328ef7905e210a2f1c12b08821a4c05f82e3275e46a478744418d264e8220bc2e3025602fc16c8693275e486c15f808109310b6609580bf05b2395478c82e3275e449479942d9892204ac05f82e3243602ac9d782bf004e3ccc04091a90d0e4ae4340420b89221bf437f929682574ef4a8a8ef7012e3c040958f110b7e0abc2208f2b10423cec3468277227a446ca7d82ff0606191410585e3082e0b62220cef7092200bc171910b030e3c04a8c8f39090215ec26184410a9217743b9868482573bdc78095152a3e04ac01788212a2e3ceaa8fcef71e023caca8c8f392a3b15ec261951b81fa138aa8ccef71e0200bc171910b03524e1c777520f855e44f488d846d241d545e34685b705c6486c88582a9030e06a43298eef08da4bbaa8acef7277a3cf2a89c187261954464c3950f89ba2582a86c5bf044d542e20283d1085954261d281b4aa0f031c00e550586160c3c129550384720d741eb831e9def4ef477b550186160c3c35c86c90ba2094a77bc2e31ded44ee40e8f529def44ec784802f22163bdca3a8f4a9def06a49c38ef6a9ef0a1c1408346a2774e7c89d54d981ce0d1a932c2b324c944ee89d94fd1dfd4a7e07694d8a47b062c94f513b891648f489d94f6a9ff20847a7513ba27653f43498efb274316fc15793a10ca553f63499226a9f709dc306513ba27626ce0588021136553e62bf91d4a27744eca7bcf090b2220848508f4ea9eb06a48f3513b90421a4ca7a921b055244eaa7ad2271e0d06b60d694f385ce492a095c48b245e0b8c108924b01da04aaa67c48b299d4af60a192bca5df04f4977520f800a0824907811c9c0b05e41628e04a9e3538405354ef800a035aa76c16f245553ae07380c70ee153a610a85e8a9c7107c2c081ce85070844a7142578506095a914c4ff0352123c91454e782de13e429754e582a6074aa71c37f057e0a7aa70c2c506fe05b4a0f54df82de537627c8134a9b716fc157865296af1cb4917412b85c60a9c911812b16ae06caa6cc40b025606caa6bd0d720764dfc7fb54d5828a05440af8fcaa58f092c963533f80164cfaa69c30b061e0952966c1a9259a442aa68c43908c221baa67c6ff0e0200ec22c54cd82be057481354cb8ae216247654e8b9d16162474154c98ae2162482854c78dfe1162a62c45d00dd530e0ac9346a98313bc2748ff8a97f0c441868136a97b40640a68fc2a97715fc2ca90eea97311f403a54b785f646a2a5ac7730a8d52ce1088dc8a9630a1c03554af8dd612daa56c2ad22354cae281932a893b15fc24e54ab82c601daa54c1631621529e24781a101595296007801b0499528e24780aea9430c6c127549f8d66))))) (q (q (q (ReplayFast.packedGroup 6 0x371c5138d8b1bb22f861588076944f56640258a271b8256942208db0944f1b2435c8be12b2e37546f382190bb20cd4195830f061a564c162842d144e0a9c5a7c2d52229289e186830b1c3a37ec2df8419194a32f45a78a269bcf5694a088df49bab379cac982c1088237526b8c01f0d921ae4187830b05960954126828b0ba135ae20c886c97c3568cac995a52b5235ac19a832b085a0cdc14786c50d720aa41648d7117c209d413e8dd51bea37c420c86932b4228a4351876897c30c3418589e113c60e345f04d719c1a11046f54d6b866a0cac2168337051e1b2435c830b1ad635bc6b882ab083227dcace95a1144e56ae33085d8ab5302f4acc804aab4f106447155a5861a491aad1c2c52b255686186830b2b3f283c50b839914594d26186830f26912d3e1cb808b169d2f86186830b17a62f8404589e4ab3b27941108a0eab370b541725599861e0c349e65597803e4bfa6f1c2d5054d371e09d815f028a378ca5f8dc6a5ff0c3c188843925fd565636c946eab270c3c18682a4ab230aa403b558f861a0c2c4d789ad071a26c24cfc0fb133d56361688094a47f031491f54bf89f252faac5c08b0309562600f911cab0f1724996558582b64f7aa06c4ff28192fc62e48bf0a4530d7c91455838b2e12caac0c16127bd31be2dc8c6eaaff237c11088eaaafb0c541145497887a19a4a4b86669e4b3c940a08f0698e74e1c7804c6f98de2f6c3008c72aaf716ec1154fe5828a3f92596c7510ec22cb234ac69500e94f9602f93e4aaf3147c33554bb8d0e126290bc17129d53fb62c594ba9a63163486b4d2d88e63fb490b852c80b7016c6988d2d0c023022737c15d028a39baabbc6eb09621b1c2eb5575a2be1b1c25b509fa13e04da102d30d018a44ec0c3820501a555ce9628fb0aae3470c81d556fa58a3dc2ab6c8211f394ba6974852caad70dfc09c5569a58a436a926c02924994f1e27c8177278d559e5a98dc8aacb0e945995563a9963afc2be8ec4a4b3058c39c92589b6f062c7ae4db59b6a36dc36655618e72144aaafc4fb0ad5557622d8452aab742ac82452798e961b32926d27908fe128404280f90ada4932aacc6bf0961555e0c69388aaab4d0438a86df04a5554e20386829c3f120c2468e1e86db0db4a335551a3864072aa7c5230965553616a809caa974b1483953bf82e24efa694c1871a51552689087150dc214ba1c4c30b0711551e588813b026d55163e49340aa8705147e15541828a3d52083c0e7020d54fe0b1814b1fed54f62df8656aa771bb48db4457806a115a141c2d5050554e61e182a49b0336046bf8346aa6f31242668458aa6b162489d55338e6e1962a98c15d014d545e0ae8ea6aa271cdc52e54d79ad2029aa53c46d0a1552462df865899c71e2c67154838df61bf43f153e5a3b244429cac19902d20dfc93b53658a6250dc3f2534f85aa4dca98bd32b02714b3622d93e4a4bf05147ae46418c8619042d685d8a49b061c1004ac585c64d3a025c04b158a497c926913f20f1497e929804a958b012c929804b158a493489382a9055a0b8c1508013243e4f54843525d89fe4b32562c04b24a6012c926925d055a407c56282a905c6403c5f48fdea4bb449c025524d809648d6a059126861313a49e7420d86120832916c41f03a5483e27c8138a3fb04fc92f51138dca17627f7c85106ed212e0bb85308c330b8c9ca438986b60d1a172c30d061e0a9a0d0c02122250206011922c80970204172804b0922068405982d905c64934a5393af1ce63fe4a3f8fea85b3483c92e41a181020b940258eef032a0b8c925910b1e560054013924322563ce2040c04b010202cc98b804b010248d402581a105b202048fe80b305ca186427792330712029a30cd0d705c64d8c9d78027248642e21c4c14f279d0b66025808105ca48d48fe951321b5028607f814901a502061728f3d0096020478882e301420b649d78f2b294e490c79c40a1816a0404726408185ca012c24880a124263934089921b05c60afc9258f2b01023fba0cdc59909e6212a050c2e50096068479c80a126c600bc01d8e4d28fe3caa050c04b0336068424882e5022602d40f281dd014a0284726821124360a9c15f92db071220d434286c309a2545c795845f23ee2b2430c8f3aa43f123c0d080ae9fdf1244404921b057e4b6ca4186848c2319cc33c863a85cb012c172861101664c5c7f78693237e3fbc3498acd243e47f4220918320f93fbe05993650012008c54c93d51fde421a9b2d3d523fa49749b2921f2016160c0a491caa6cb02cc8768a99004e0692907c009001602cc0ca81672921450e2df82b929ad44ee27781490a191846025861105c93ac6269856a9a5312f42b5461181663ac498b913b0d264d9401d845f159a4d94009925d0166067c2489143241e460c1719233294e0a9c7508e9525b6331c39e85bf0c221ca4694520f892202cc8c182e3294e02b473b8ec71d2a061c9075143a3fa02cc8a18ebe9d631244059913b1d62002454c80a91d92061c0ca847d0aee39ec27895330a893ac689d95311d9254d4013803b24863ac2a9ad13b23fa3b0c92e8e7b01661244a8980a8aa6712f4a8b84c31d6154c68fe8ec30b0602cc6598a991d62009c23d8445092a177434d86991da24804766552f82222962916c2cb245954b638086fd0ac954a615994d78e7a) (ReplayFast.packedGroup 6 0x29c18b90af00961a4caa84317aa123a8418b9095224a417c8ab8f23215a449482f85cb224e0aa49884317aa1242b475080a728021a1c34d8ea70bce122433e877925f63c8c8ab91a120be0c5c9cd85b522650c5e7048e070552024c98885c9062e501a97dd2fb0b96549c89352fb8cce2f5c15492faa80350040535551a73a3e42a93c2ad20bd542605393f50d324254a00d39d1f22122c92653f9859e199a9f4c67d216230da9adc41f1d4d4bee95090a685770aec03b524da6c60b8c009801508ee02b494482a6a44711ec9e152198aa24bea846c2bf2431422e4fb82fb13b9421615a92a0a1030eec152507f855a4a8283bc34d167d41b6005801100dd4186009800d00dd407615682b521013f8e6b08cfb1ac735846b14d019a0233ec6b08fe29a031e4c3cd878d1a01358e3d38d629ac31eb43cb8d609fc71e4c3c58cfc9ac31e8c6b04fdd8f161e5467a4f8586c60352567cacf0b6e16ec78c47238af64fa20e7c1cf20ed16ae0c39388841b16ac391820c9e2f15bc89d4e97831e4c320e7c1cf27aa42126f9c75b26b52a660b38e008613058418441cf839e2a648454df1891a1a14340877d0d4d2a6683b869320da12623fcc04b0171073e6f98df10ff241fc9118f17039e05d47f19186883b0b4428d41cfa49a41dc80e93f91532418420e816f08323f742c881cf03a6062407d8f8501623a5a20ecdf31be210747f1c7510ec249ac8e6441d9fc6418480e908d083a10cc45191cca7f349340a99060a49b0b4428d800f2399488e3fc907f1622554409d815d230e1d9483047f98ff24b1478b47f9a0ee2a64911901d016602dc7c28e9728023f743fc8173227649342c4842921191fe6a008a99016e3a5c0598f85005241b4164809b05aa12349fc87f90545528e16a8f26a80313fc0cc81670266002c2f553e382f250029e7c1091329069e0cc81a6a43b162c89d4a99a43a2a6478b93cf20fe057c92ac4b313692a669e7921d20fe495480e906d011e3804004800d001e3a5c54c8f850052026c16a912b054e3f749eec37125354f3e9ee84fd09fe4f8c78b9255203a05cc83084e70276487483f940705924f3c8455407812200346e453e3a43a4f8a956c59b25594fe683686870d4241dc24d908ca72713ec27e848d0efa1a8456c86670cfa1d549c953dd891a11dc947c43908ba21ba92ad22320fe4876279921d23421172916c58d2275487690e907f09e612344378476a44741dc836821aa43b41dc83693c2a3e30b448e9c75d15b1472600f8f96a0db41b47c2847f20ed41b602591d3239241b28e9d1f1203a474c84291a126fe3f7427c93db20fd474e8f8901d27ba41dc23c91a124aa02c48e98439239a41fc8f8901d22563f740a1858b007611e4350908d083e487433780af030e073a90ec03b08f254528e9d1d3014a157434151f1a0ee11ec23e906d2a4e42128e4c47b20ed467e0b693f0a14700bca5145b184d216c42f950258faa18943894eeb8f4654220e1c1c307e12cfe04f90a304fd099e36586b90961016602c8267167e2cbc1c78b30967f0e841ca8b3e9c87390c7758cf30f363542775c7990f62340a721c7ad0f561e4c67b40e981ce03a40544e1d9e4205247754a2d8f1628b270cc341065e0432706c2e32505382e2c491f09beb13cc812919f103937ae055840f01511c86010921d00e1154e39083728a97154c2a584769bab0084128835d29ee14fca834dc18eb62b625f0c14b17c1360e2c6922c996712ac07780cc97c71b8438a49df93da279417989de810f0cdc1958ded010e172c14a463d82e618fa172c7ad0369021e187830b010d089e1868d8305ca37ac7f88226810f455c167863f010e0952113c6871b8237d41958337051e1a6c11384650c7a09d402e86c5066a12242f3867d17c61e1c6ea80451b5232cc6e14be38912179c33e86cb06721df42688459004e012231ed5992b264cbc6c742278d321a6c34386cb06722f8c1138df7177e12242f3928f09a1089e13a863d0b6a01240018dc7044d18f6343863c97c71b2435c85d717c637c26facdd5269656646c94be384ea0c2c6028be304460c545ea91271c160b446d0484b8eca212a6e0cdd51b8137ae6c1830d1fe237ac9ce93491b6137aeacc913f269237aa6f6c30f0616008c167824c8a3f0b3428f4da382e6368a6f5d39d1b0d3706acc8d649b3f0c3c1888439280d0b966c182e5001e37046ea8d9e9b4b390c4108e209b3f56646d2847f27864f546cd91cd1b3d3706acc805d26d637549ea8d9e85cb360cacc805d05ca369435c86cb005e02d48ec84b710e136966ea8d8685cb360cacc959305ca4bfc15482d5222a449c6c94d839b82360c0258dd51b4a565cacd93f89b83012c6e08de788fe00a46ecd59b013537566e39126944f0c341888a269b230c347f84a2782d204c228fc30d06161d940bb83e680bb4d2402e8a272b260aa428f91271b49147e34994fd273a36b202eccbd0a3d014e02e8053003932962489222941f386413b8dec8a3f289c1868ff10a3e364489f8dea8a3f32940a9851f061e0c3415382d51b8e0b8c5138077222a361a28fc51f194a371c5138d671b25147e5138ca508324d2421c830d066a0cac216830b017656845078a1709120e5c23b958f0a3e06126e3c2a92b25362e2c591c9043532966528cbd858e564a652ca271b16)) (q (ReplayFast.packedGroup 6 0x1e2428486d128c620fc4118a1b164f0e7ca37474997222fb41fb8115073e1c7c3a4946e961f38741af833b085a07d40f5946b13692c2e5828b2705d22c62452c8a500392c265848b0f17092c265c18b090bf22c2a5c1c6010c0e2e0aae3c2e9134d3f9630494629c3b3f94a358e1d086607d40f589b4971f1e843c78b8eab8b08bc11c829e9c3b0c2c70e833f23b6483a803c9b7134a14f44e04fe586be3f9480351d58aee4752ae0c2130d9948a609d922927d649dc6ac8801012a08cc00e847108ea159a803c13b1c3a1014ae08271200e04c4ae1c017054d401e09d922927d6491c4004afd95fa2922526c161014d276e1cf93b0939f400c383900682af055c52689db0a6e273a779cef3062d293629c853d149938761af8e1cab830d7c2018e1d9c3a0e22135c40304d60e226acc35f1ab153161af8fe4892700fc2448492a7631e847534fe583f2042a792c20f04a138763588322969b11d4295480190022d340af8fe4969b200470e4a4b969a029a0abca57149615044e8414b82963c9477a414b82963fa40ab8fce8297052c09f902aa59710146174d5b8dfa101c1c44c2f985e06ba612c0651ab518162da8c250c09483e1af810aa13f0614907817a900305740a3880098471e2c6114d5986461adc0664d57827e3f4a587cb870bf62c3a617d09f026130a600d82a6984b181c30188d68c0b23644c3860512f109c613893ea970330946178d591852355a5bac50912a12bf62848a4284e30d7c2008271085917a62f48afd16d615045c04afd8a7a14e45ba45e995e62bc429b8afc853b1ca4903876e84e307d40ef840106be0c8c35883890d660a7414d81eb048a08e49d882110bd209c4008826f026611cc34045e983ea077c20081f903d64b2c10887c304e20044137813308e61a12138c10d04e217a42f894c4853b10041af83230d661ac49d886ed04220c2c14e80191baa043214ec1df03d60d7c19184010d620e2435993b102660a7408655bf8e7a05845b453ef86d2043c03193eeab7b136c53b55bb81fa1392adcc58b02b2472aadbc16f0bd556d63ad8ea6a053120c81455b3a1624deaad8c2c31fe2084433386690b9e171cab3872924d61b3428084768e231c448a086dd0cc550ce00f80b1012103a6248802f0a7601b40378deb01d250caad7c47f271229dc29c8496864308e419055ad8a4212caad4c6d30c061c2aad1c5850a194ba6279875b25d15676261857909c149e63529278ab2b04ec2f5420582920812ac7c52507aa1db2abdc6d5172e4de441f52798cce19a42e485c324f1549e3978dc8a577355495d8e929aab09dc13a8ec08d8f1b1c3608504985317fc6144c2b831a06248044c25984a355461385f91855355630386011aa9309630485fd0c063092a85c621232d113e396801d089e03d426a54f98442073aa74c33b065a0a3aa64ce27204151760ce81a329ed484e0ca9212a8530f0c3355401827e21229e4c405085d4e6e0598da324994d362d38a328e47063439142e785ce442a775c4a7094a04da654c3152af531166228ca907660eb46534ca9988a31541d88c3a988b0e9c1d583a318891d26a1491ae8e8b181c1108eea86430d7419046a98e8a1aa43a44ca187ee357a59ec239288d0e6e1cd8395075e0eb45a4439b87362cbc1d98c9e87370e741cd8b3c974f32a46508541174d324e1d7839d192535860fd842c99ff0e3c1d483a1193d33ee6808cfb1ac233fa97dc03b275e487e90f80bea5734ae497cc275257709f40e752b99d4609dc74652af8b7e073a680c7731a013f763cb8fdca5170e64aca41c386a6070a90cc2dd29d147060ec950aa16706eca7c50af8b165322644c3ed191142b62e392aea04b0d9c812455387f2154a0cdc1a30335428e1ab945ca13303cc90c4f9581de4d326efc05d1bbd38c61138e309d4b052497c4261891a4aea03fcc4904c101ee03d807e9b7b54146de451d83f6147266fccdf014d028606280a09d43160c2864cdf9d42337c7524ea180963e5423f849921462c7c7509098a147012c7ca868708fe125c23f90a30931429e29c8316a14711fc34d8ea7205215dc18b5029805a1df424692b90cf9337e053804b1f2a11fc24c86870d363a9c81490991f22337c18b85dd212b1df482fc48d0cf940a6053804b1f2a11fc58f90b309321a1c0148f611fcf0b549454f9188fe4f22791c4812791067e29d819f23813a8641090b29c0f0b8c0d490a2862f381c79183171f22012c89f939a862f029c9ce80a70d32381c79190ad224e381c7918317056a0ab48578f2920bd382601a81a09c0f0c5c0538e091c0e3a847f3902908d6473c85390ab1f213a8682f80a71d4211048574ea1862e007c7508fe7814e3f9c5db8f909fcf4ef418b4ea1a63a40a218bc0a7062e4bec7c895271e4602cc8148fe7212a11ec750821b214d3a867508fe7212a4bec7c89401215e3824703958f215a449499a905eab1f0c5c97d8f912a4e3c8c0599029292a029a7f3d2fb1f220c5ca938f23016640a47508fe72702429a7f3c43925f63e44245847709f2563c7f355878b86561aac7c31725f63e44a938f2301664e1c81455518d0e4832a93d12725f63e44a0090af055a4e6a957c213255d54260ba922aa803029c349955124a63c8c18b80a7016653f4814539ba652417a97dd33b1d414936248924c862f) (q (ReplayFast.packedGroup 6 0x1d4c3664d6588021f441de84309a0b1ecc9bd41bf837e0fc261bc3670e2530ce1b387d717c5304e2038c369823103c9854bf9881e53625f6c6d9074a027a57ec3db22ed291e1b493ef00c6043c10c8341036a17d414a4a4183e2562a510c3cb27d527be371933893d7048405281b0864b1b8c1b0832481eb03d461949e5a0c6017a3ffc8250ffd278e1e49396850b11b47014033850a00cc0188da6850b01b403782852221278629184b0939f148425849b58c0628ea365c4e90ae2143a364c1ef19f91b16188922e8bf70b547b045d39a023f8c68240899b8e0222298c03b09165452187c5fb29f10c065fc8c210f221e8c3d48d5085971e2c49d40899482566471886cb14820c0419b832b061e0c3414a80891afe38b402e82cb016636fc01486c485970c3492386c90d7226d2044c32b066e1b2c180829514821b2435c808905962884ad285310ba627aa165ca410d960c0404486a706560cdc14a830d061609f44ee89e113c6273c52382cb014e0e341cc89e50f9e27ba523c6c90d72174c5238dee939f09f436486b92b4a174ca2b89eb2692273a044c32b066e0a54185924106560cdc14a85310d721b242e98afd08c216dc21c8bdb011247646cf802724f6304c6bb4afd8b6e3012523c5b913d5283e3d18ea6936b14c42e981cf0b7e27aa365ca412b2e0c0434386cb136a19241138a0e936b565c4da80b700ba283e707959b222926d6acb801f066e0cac18689b50232491c1488dd9004e00b48ec8a0f10c526d671886c90d7217446b889b50b6e0b144ff49b59c5a11040e746cb94820c04365801f066e0cac6dc8e2d005e02c402591d922ae26d414888628d970174113864926921b2a520d3490602449c6cb8da11b0e515c1134a21866e0cd419583390b6e36024e7c5b71b7d26d63248227061e0c2c13982771bde00848bf824c8d9711ac00f86c90d721b2c6df85d1097216dc4a98d0923b2015ca808c1504ee36c2298d2f9066e0cd419583391b0209dc6b743018d0e1a7c29889b51c620c049a495a5139d286e39b9490939f11049ce8db086034d242988d771b72566c014809b2b3614c43518e350d0e1a7c4da8e3108d20c34185865525fa0c0439987371c4a1054053817907c526d69a489b5224e365a4dad1271b0e379c6b246c59bc63d82298c69f1c621a8c34385310096008414595050b6a0c3c185824d104217d41868de3057e273c3629533235237ea362d1a91b4914c6351869f0a62012c4108e310d8a1ae4195830f061a0a9cac982d5058a03543b489b5139f383c88a8db8936b0c34185805d08d602dc4e789b51d4e38ecad0873d13f728541c68a20936b26d488a8dfa939f370c6d989b588365682298c687104214c489391a91b2514c66cb913f1bdd129e2af841301e61e1c36184d684e30fec06e87e882af156461b413194a629543c58a5680bf44dca62805f04e20f341db83cf06be483c0fa81df084610a48b294490496055c25380550261129e29886ed096e10ec25392c682af12cc0ab830b06be09c41db83cd241e077c211805f22ca08dc1258bed298a26d4a248c10936b1c04a1f853f003a1cb493b8cb282af483c13883cb03ea27ec138805f17da531490781f508520d7c8b282370496512421181df079a0edc1e78afd0262273c4da4131861601bc83680330a7e04c46ad8156939f01544e68a4510e2291c5218a1b022a189c00e84d9139e29042559277220127ee17b89fa96b72d74582860916b548a64d595c7135145ee21d852d097145be398926aa03b0cec14846418c820442792c6690bb13a7e20184349c73101c3c34ccd880e1efc21a4b85a9aa0234778813d1e052c3e395913080bf44dc13883cb00be2a943778b8506be0c2c56b810b084655648884ad780422c3a02fc35f00be042a046c15522f5017e6668271079a0f3c0fc8afd04e233345c28ad707960f341db805f011a42345e1405f84e2333402f83cb13f10236a0e808c9c3b007c0464dd3809602ea666c1f5241d3096973900497db1b8c138835f17da1c525c0c6ff1e3e2e0471c4389890e118202fc35f021a09c4907842303be07e46668c2507960f341db83cf00d2017c6e9933f1e4a04c46ad81570711374e13883cb241e50b40fc8c25170a2b5c1e683cf13f62bf45e1d01d17853336138835f17db10a40854bc39e8a0abc7894b91803e146a5c2d4c504e20f341e78531154a2e0e1db908c961f0a047924157aa5a055a4ecc01f01291d268b787491dea05647e74749961e45ba0abc6fb0e02055c6e98e3f13b21d22593c47d163d2c3e0a1814d1e0d2bf657e89b495af09c41e783cb0cd5287e0a481451e8d27664ec8a1f022a26dc3d089be943f28843d08a1c93b327443d089d88e9326f450f811513ad09c61388e1d0e92098cae293ea8e9346243a44a4990f6219c17888628e930d7c9b6874886eb0fdc1ba474986be387419d842d03ea51ac524835f1c3a0cec21681eb03f251ac29881f514862c3c1af8e1d067610bc3c4842d03be09c4a3585090e922f0c66683f7022a0e7c38f91af102e213c19186cf164d1d26587850906be387419d842f0f1210b40ef81f9068609c4a35830b0da21d245c186070c122e141cf827704fa417474f853f00420c8c35b86ed15ae350c3e19228970b51ac1af936919952e0e0fa8b828eeb14f41ff87749707) (ReplayFast.packedGroup 6 0x37fc97492251ed252dc89f8ed31b5e36b47928f6b0556106c7bc822b074a49e47bb8693292149e621d82c924f13c969128f69227e3b4c21c8f6d08f610f46d78dad25fa4ce47bb85c9203e0b44a5d8f24a67348942208f68a5fb4ba49128f691b5e36b497e8f77055e0b1447552fda03e0b4433552e988723db4974868726714ba69128f690b7e3ddc2da8dff1b5e36b4331901f25d1489691282c1265e3b4a912d2251bfe4bf49a2ced3261735c489352fd801e024498586ed1eee025400d92fd1cb20a2c7b7824d268a1a4c472862711d94bf621c934b1ed91bb621c8f6d087a17448af86ed294a09cc97e806712794c2e0078095260a3de420d8f6b284e375e6eb8f70a60b36bc6d6906d15b148966ff92251bfe4c2c76993491eee0b0421c8f6d0036003c47582510b6e09cc9828f74a6934c2c769801b001e0aa404a8255244a3ddc9a2c2a900360acc7b583c105494ba683692e91ed54ce68d48f6ea61748949298f76a44b36b46d792e71ed64894974c41b1ef14b9e80f82cd0cd548966d78dad20da45fe161866aa05710e49858f6c9bff10f421d8daf1b5a40ac8bf8dff244a4ce418e92e6a44b4ba46ffcdff244a3dda99cc4391eda006c0078253261709cc982c28b25fb448c72c52e9a2fe40ac21e843b1b5e36b42e692e79afe1b32912cf690b7e24c421e85d9241f1bac495517f9bfe3ddc21e8f750b6e24c48af892aa05740ac6ff8dd310d940ae6ff8f6b205624a48bf920f12620b049c5520f9bfe3ddc81585bf23070b047b4517f9bfe3ddc49a91378d263dba815cdff1eee409e15988e29bff11d400d800f08e236bc6d6902b11c635c476980951bfe3dac81382ab20da3da4ad882a50cb62cb4394912995fa09526ffd02b11c635c4769800f087636bc6d6901f083a19ac6ff892aa05740ac23a843b08e236bc6d68b2d12561b9c258502b858e409c769902b214b44fc7b4506d8e961d54935502b9ed624e416586a10cc6091c48383b11621409e16590271ed20b247b582ab11c5409e1678ad885973dac7bc82cb0552409c39b8f77059235a476942cb9ed63de420d8433204e1ce47b888e31ae20ecc1d7839d1da6228c483891b02de27bc96d82cb126d409e7bc8f6b0866106c49c4dd782da375c060501f8ea61d8c9354dd78036375a16dc4e90e6a046a10ac21505b60a82809c2c909220b8c15082a30026006c057928908ed371e164866b004618fc7f8821123ba0f246e34fe38166368a7e8c0c509de4f427e7c33b065a0a527e6d32f28813f2e1fb91af03221fbc40a4fc9880a06da7e3c3c50cd53f16a44850a9f8700d422d80709ec30b8c97d4f5588ca44a2773c4a90ab21412744d5670cd139ae38f83749c770d8c131828e9bb3376480f804b1eee38ec9818e889c770aa46b88f0900963ddc5c8955b2081380e69d8de38ada52326eccd711e120aa4a139049042253840608dd7a7ba0a926b8c2b51ae20ac466f82ad1bc6407a6bfc381211935c615882ad055235fc6ec9013202e380c5888dd7039e1a648d49015091210e458f939d08fa3da480d92691ae240626ebc13b1bae564c2e485c30d9a0e043a982a505460f9c1f2801706b6100c9a28435297a1a94a204e039c060dfc28080cb2a8d380eaa18b109bb3172c6ec8de32055376670186991bb1380e0538de39a5e36026ecd59300fa46a45888b1f273a11e423e8de31bb210ec9948f6b1ee634bc8e694d49bf7131c22c4dd99fe247446ec83810872408a6f1cdaf299e37726ecc5c70b9e3fc48e8932d07020e1c9464d81962205140604d7f9b020ab415482b11afe368696290189b030aa415682b11afe36848eb8d809b8f09541ae8db18dd20c8a6d0d2c5204d361e98282549aff564c33590b50cce1d443b090131bb649ac6ae82112ace13e433a847685ff165c97440c185fe0aa46bf8fcf1b0e36847e480c11fa23ca46d28fc31eaa0aac23f8fc5172236c2060cd871b42007c17f8d7f1f9e0abc7e1828b1bb248947e3831308b600d49178071018242926d0c2ff1b423f0c1578fd11b0e0aac7e28d7f1f9e0aa47e48dc705420a8c00685eb079244ba6e3c2d51cd63c9c1718f549b43361c17f82a91afe3f3c6d08fd105663f149f98dbf809602f26d0cff1240e18fc2e5840913c619aa6c3cd7f1f9e0bfc1548ee7055a0ad41588fc31fa23f142e590b51b0d35fe6bf8fd11f92012ca2b8f549aff35fc7e18da126523d526d0d4691f9135fe9498e6b05fe0ab47738fc9055e3f446d294691ea9113e00f844e8be337ac0d942ff85fe3f2201fc03f0be2115217fcdbf1f8635fc7e78277223608246d0869908820bfc7e882d5272136866df8da11f8536fe6df8dc708fe460c7aa4dc79afe2c7c7e74d7f9afe371a6ecc9b3290e3d526bfcd7f1f8637646f18fc7273e3f226f3ccb3245d378e4108dc69bb33ca47e84dc79cd6371c025933b1ea9371e6df8d7f1c4e3f0a6bfcd7f1f9136fe8938ee69aff35fc6d0d13f1dcd35fe6bf8fc7104239ac6d093031ea936866d08e0d1fa135fe6bf8f551b7e44947354dbf9b4236947e84d7f9b423f4434f8d7e9b6716d416493109b634f0c7e54da78d4a4d4a6d2c2c9286536862208fc89b3f1cf4a484d93a0c6042a6bfd5af1afe51126c3d2c51f953606a6a8b109aff12347e64c398b1230e26b8c50702765334a0694d49adf)))) (q (q (ReplayFast.packedGroup 6 0x10cc0f1913706510e5e12d825f15fd0ca639581918ce619c490840e1880e1f0c815918b234610cc0fa81e3226e07ec8a687ed080e1f0c815918b234610cc0fa81e3226e19cc3c3842f069207ec8a680e1032219748be9185198a325415e8abb14de1fbc56142bd89be33020c8c191057a2e9457680cf15110af612d86f7057a335464e8ac1190a210418280dd06510af615e8c9909be2aa215ec25b0dee0c1415e80dd09be3344641884106530fec98942bd84b61bdc55e8aa7111221041fd91bd106215640c080e31571064654b8bef09be2fd2070c4070f8640ac8c591a3086607d40f1866d0f0e10bc1a481fb229a1bf40448415072e0ca432e80e124d646f49b88b0e81c31e1c89b86730cbe461c0dd82bd24ee0a9c32e865f04b619b4299801b237a0b244008559161203843fb8190865310543e18407205645348c591a3086607ec0fa842f069219cc3c381e3226e0af419483968fdf1e841d88ea683230644557432984b6123429984070f8610bc1a481bb229a40ac37e808924ea479490891ff0ab22c3c35391350bea03843fb819115562ab426c8ab283230fdc18386f701ba0ca43f78191022a2cdc26d8b388fef0fdc18386f70fee03740c08329100a20c43f788130bbe0644355811506e60e645bf8b8d09b22dca3fbc3f7060e1bdc3fb80e303020ca440288310fde204c2ef81910d5604541b9839914fd1fde56f86eb15a5038612d86f7108220c48a280dd01c2038c555884110621fdc11081a527750e5e154868706050af615e8b991726137c54142bd857a20ac1cb8a93019e2be21cbc39715422bca1cbc39715ea45f457d93fd27610e5e1cb8ea70f42137c547917d152920ae5d78bab175a2bac8be89db17610af6420882b0ffa0af45438baf09be2eaa15ec6db0442027c1cb82bc8fdb19b43c385330ce6334c3f68bcf1522137c5e347ed8fda306c54d8c2c8fdb2ac43f68ae9170d1fb63f68ae314f20e5c753858f014d1fb63f684df16f11fb63f6825909be3242558cc8119762cec55882590fd9334e55f8cd709be334a89bc40d25b6482c27f8019237940ae1ad83cb085d40362a78e38a017189c22e426d8cfa09b434150038b6217cc21e801ca0031a7c33e4c578b6e4aba589c3991625314e6298c569fd34ca40254fe18922508493593209fbf36b49844bf984c62fe2737c2c70cd137fe2db86589aa70b3485a448b89ee1c9c29742ff9afe47420a2c151028a03042458d5305fe39bc73992531cf652649ea8e7689c31674a2542ff85fe05140ae80a71b9e37346a98151018204ec2708fff1bfe3f846f98bf18d4a2fc26ffcbd108521d7c7f086a10b3a1f949b292ad0dc2081c1008717016a46d2270c2ff028a05740538d5302a2030427094991fc113860a282ff1aa613847fd815d014e3f847ef912689c30bfc0a28ff902ba029c6a987070af256742708feb097a00d46ff8fe1a4a63ff26ffd1271bfe481c7e6866f0912116217fcd5302a20514060815d05fe012c7f0925319be3d943af842908fe4f5480584990d0e4ab27f0d2532a5640427e9c66d0fbd3d663af8dd788524ab25f8cbf117ad0bfe6a98151028a03040ae8f5905fe1d947e986871bad3f4ea4c8acd227e3f6c90682cd1b82403217fcfe90d324f54906831705fe3a9a7accf59224e0ab47948fd29eb31a7c7e64d5382be05147ac900300fa122c73a8d53227e3ca47ec4f59828a057c7fb86991eb13d7e16382a09eb3057c24581451cea3fdc0a880c1159a40049b5939d1ebd3546163944089174cec24544518e021bfc228448b834a3d646a8814502ba00ac92f80a71fd64a4c7fd804b091610e46e78dcd058e11dc6d690b49fbf0aa46ff85cb21693d666a8814502be3fda6a9d253184935460a28f5902be3f7c8158f5e99ef35446a987a319ed3f7e793939d05da449a7acd127028a0574154913f056a3f7c66f8fd32652481ca518f589fbf44dc7ef8dc1288255447f05137a436357416a8f271eca3704a2095511ecd40ae0a2815f227e48d47ec4f6b8eba1a943324c7d86620cb40db4c79865a0cc40ed81210365314e63c8c550f16314a63cc7970f2231e262bcc7d18ae1e8c63d4dff855a3f5a6d6c4732b0d361e3ae82c715b12e0e27985971bea14a2376c2c10422361c8ee42cba68a0b2c16282cb1bfe006c007908101290b2e7b582cb1eee003c159902b1da636b447280910dda44dc47646ed97060b2c31386ed271540ae16592ab1eed36b68c18f6b17060b2c7bb8dff08ea10f400d82190bb21bac372926f085a36b4045852f2b7e3dc26d6cb8305963ddc15985b51bfe003c00a836506c601ac72c831504ea08aa5c1cdff1b5a2e0c7b492791ed640ac216835b062a244293cc2cb1eee2e0c7b48dad1bfe11d400c82af11d60f441dc82c5115a04dcaa08ed2970749e415f8b82a4f3003c00d8dff244a40ac216522586b60d8c129502b9bfe006c9374dad85963ddc6ff801b001e16fc7b48dad04a2094c1e5835b24de10b26d6c2cb1eee16fc7b485b720563dd25c1cdff0036003c5c18254859710e47b68f6f1b5a506c1654dad9bfe36bc6d6901f24490b2e1658ed31baf4cbc33442cb8592003c04a82cb0a36375a165cdff1b5e36b41659225a0da10ca165d305059537fe6ff8f6e9e4b0b4480f86689bff10e47b68dff27ea3dd26ffc4391eda) (q (ReplayFast.packedGroup 6 0x5194421883f104a208c2e086ab28b517a6201855983ea496a251c4150d0e0bec4ef442184220afca1743f1a99a0e440b08f0287d71ca43b743bf8dd655d21d3c9030f462402039c287004201cc830835f04990e461c8815102aa3c821c8d4cd1df90776018950683ab10ec451893923a244a204fc09f0ffe440a0e4d45f1079048624f80a6814b339c0528cb103aa072462f812103ba34d41d5839316c23324a818c0f05de15620eed1e906422d8460783910bd104860e48c5f014a32c40ea812107b251ac68741218392317c69980a51962048441f882319ce34843d78d350fbe1b4475383bf07ae33245b0850928dd07260ea8d33014a32c4090884522ea20fc411883d101e339c69087af06aa0e9c0e48d350fbe3a9c0ee8b61078233241f68d5e83bb142435482f50ca2303ca248d2a83930e9c1af830b23d22d840e481bf08422f041f783ed05ea323c6648c0f147e2fe41e181dd1bb50e9e1d483a71a6a47a45b041d5a3c23482090cd21113e339c69087af03aa303c456812083ab13640ea8d14814b029468741d597d6018c51f40a59a66339c69084df15a21ebc05284d91a2a03ac5cb891f0daa0d541f587fd0fce206442781d5037607242c38b61147e128c0878d350fbe303ca378ea705ea33241e28c5e87d717d44a6809f043209dc6078369286a441a0eacce709be2b4448f87af06aa0fc42108bc107de0fb46478cc9147e07743f88369181e0a6c090c2f518bd02966998ce71a42137c568891f0daa1ebc1aa883f108a1ff48ba809f014a2d840e481bf08422f041f783ed191e332451f80e703ba043c607821d0f05029669983550daa247c41f87fd013e21148ba84df15a21ebc09081bb038a28fc5e08a47181e0bbc10e8c8f18be02940d7c08b017504861f8842117820fac1f783ed03aa039c6478cc9024206bc0528a3e923f0e8c1d28b61094634d22eac5270ba9128e68784d90a4e1b9c25148ada8ca343c6958247154904361b4906300a60432205c1210816278a190c3d90641227e26f8ad0911307ac92d480b86c610b2251c4b5094634523f8c4df09b22b44a388d148fdf0d6c1e5842c8f070a6c62f45e985de33242acc29b191d0fd636f9024857b20a4420427183de078c2f44191880e0384356842703221f0c6098559057a14cc1e883d3230e13fc0fd81bb04e220ac1c5902b111202dc1fa87830fde2a3454a85090fee287c3d08a9317c62a2a3f7c1150fee1fbc56e850915c11fbe08a87f701c61fb438f8ae5028a1fc23c1c0cf0f0605143f781150fee1fc677c85891ddd1fbe26d8ba88f072eac65b811501ba1fba1fac4070f8606443398c130ab21ab40fd882b01c20f441fa8b2b14d6136c59443f5880e1f0c0c8866d1826156435681fb105603841e883f516f229e426d8b6c87eb09c41fa80e107a21f0c0c88c130ab2101c33688ad0d5a109c0fd82bd060e20ac1e9838b04be227c3c18a7f14ea038c3f884070f8620ac07083d1205629b41a7891f10151e0e3c18b6b16ca13745f18b7c8f07136c26f878316c61b845b8488981c21ab421382bd0ce6222416280b8923f0d3c1a68a7d0c6629a2456c6f70df22db2450cc4908b1202e8a78a7c8fe31fc44058ca0913f2bcc57884db14cd222620386fd011219c401b47f7828a3bc20b2c14502c91fbe38f8fca8fdb04547e54037806e02ba3c1c4df09b61c545b8419181c20ee40c846ad81c20b1435646db913e228411088ac8d5b0af433989da857b03841e883b90f86101c0f1843506620af46178fc9003215748de42bd8ce6078c20387c3086a0cc441580e107a60f441dc82bd0f0e15742ab855f24ba46f429686ad1152220c26d88aa8d5b2e14168804a86531b6c1108b3e857b19cc35642718ce60af413881e3080e1f0c21a8331105603841e883b906521ab6395878303660e5eae1813686531e1c2ab855f06522aec26c8ab88653137426f8cce857b038420387c304e2078c21a836720560ee464e882b15820f44194427181c20f441dc84070f8640ac13882bd072e0ca464e4397857a101c3e180e1077240ac1cb86e1192e03841e883b9019e2d021cbc7c306ce1c5215ec7c301c20ee4203882b04e22b0438c8ab484e3101c3e1882b01c20f4c1e883b9071640ac339866d072e07ec1388aa914de2b0c5538abf15760d3c3d0825f156a1fdc54b87ef0c022a0a138c38b06b209c43fb82bc872f101c3e1882b0fda19b4339878701c20f4c1e883b9071640ac21a834906c62224138900d0a96137448f42718de609c45ef8ba5165e327c63f8c9b19320374368825907f618043f787a10d5a4e3c38542718de60c140678b49168a2bb45a18b01164a0e5c30087a104e220f45cb48898cda2aa44448a6f15862a9c55f8a9704b218042a58abb0fde1e84541c6ab172e3bdc2ef49db994a02ea415c1f5222d1fb607083b9080e1f0c81587ed069e0d6455447ed8f861fb40fd87830b491fbe26f882b157d1fb607083b90f861fb43f78cc10fef019c31a8ae7059a1a9a3f7c6b30d86137c25b8ab68fdb03841e883b9080e1f0c81587ed0fde137c3368abe8fdb1c6c07083d307a20ee41c584070f8640ac3fb87ed1057137c54b8aa91586180436a87a10a12513438547f781c20f441dc84070f8640ac3f7cc991686033c55d47ed89be29ba194c0cf168d03863e180e12346) (ReplayFast.packedGroup 6 0x3f047138f251f123a9c13a82ab1b664e623f8c05f06b202cc21c85a91f4646a47d6462380be0d6405984390b523e8ca0d8fac86b30d646d484390b523b940258dab0c463cd479f93f51ea2172c973847123521a1cad8462386b2017c21c85a91dca02d472b8f35224a3c6a2d4c05f087216a42fa8623016e118454387f1052629e413b88ca950f17d435389470d321a348744a79a0f64fd483847f180be0b3c31f88e502ce05cc0f78ea712520e3c1d483a1123a252c9d589088c4716a41ac84391e7e4fd479a45a986b216a431185a900be02dc3f88a7928f63a647138ece94f3017c05b85a914f250447684a79a8f616a23f8c5a906b21fc4a3d8a788fe3017c2d48441016e1fc48928ed08fe3017c05b82190fe210e4767846125f20a4c46547f188e21a7ca2245a986b2017c21c90c11e7e02dc75e85a9224a41ea2d4c3591e7e10e4a4390c086b30d643f885a91507120c893849905da44522d4cb11258a05142d490dc94fb0514588435988720d6486047f188721fc453e8a7fa27e41c253ec7f114fa012c89f907b1bf237dc23d91270552277480f94bb0cd129f63f8913f1f111fc63f88fe91f591fc689382b50fe2012c7e047f1856a089c4ee8d7f00360aa4152843b0fe247447f48dc48fe3006c007942904a9188e21c8f3508ea11c4ad78e031e9916a621c90c1003253c40d38fad248a438a02fc1bb001e017c2d48f3f23f6023c86e87f102e6188c7ff45a980be16a453c847508e229f472b93d51e9a4dac7018ee494fb017c2d48a7908f6126400791fb14fa1a4c88e90f494fb003c04781670b5205cc753805f14f211ec53794190d2644748084a7988723cd4759846b153238048648ff502e6188e5378ea68b5310e402185a880bf017c2e0c4390b53117c437405f8872017c860928f087600642d48bbd10e62c4496284c3028a43740d390e28b530054987913f20f50d6600c8439258a4f5458890c9219e069c0a2405fa51e21bc00d800f06b20414034886300be21f49a0862b0c6246ccaaa886910ee21ec33182210d26423a02fc86f251e0d640348863020617d489f912705620bd40da886d00be21a21acc86f0bea003c00a806b10ba505c31786370c4621ec43b887d10f21a4c2d486d306b21c2c4218825227e170253ac43908b90bfe17f92e6924b24e448b838d124929be0a38fd094db25444ab843b0872137c26c888f177a253a535c4b310e129a6451891b073e24e2247c48f24fd091611982450039299e19891a6948f00d4aae49f19dde052479b49db80360a921e2c01902660f1409c491f86fe0b1c9e248ad870e3fc244fc5892ac11a569c38ef485bf171c2e785cb05be19a2188c311019647421f8c32f064647e2023c5cb123e011a08dc4e902350e4623e8694853b0fc40a98390848709b4401867c808f011c01185cb04860a743ffcf3b258a436214ec243008e008c2e58649044e0a7439987ff1e8643ac23e8b1102ba42a424b875d0afa43ca3ffd2c51e9215c47e2429d853a196c3ff905e8e231f2c61b4243808e092c2e586610cb612cc121871128aa1d7444f80a718b232ac1d08cd8913f196c02384b30d32342a226c5831a0d090e02382430cb611323ffc6ff001e123423b87270a2f13ec8e844af89fa4742226c4b317fe342c3048d0c8887279c28b8a38808f198432d824313b61ffc023805b0dfe171c37285cb2b262e8c0078477091a113432d824313b61ffc023805b0dfe12bc01085c70b9619843729593174646842f98e191591011e00791cd008e1bfc00785c70cc21b9422184770aab564c5d1444389121ffc25789f113b61d6c3b2829d0042008c2e58a4714cd011e3ff84af13e2276c3ad8765053a172c330865b115a19f423c80210046299c5889517113e155402393cb1f3d011e221802b16b2011a533ce531e9251fc7984a47962202e4a8b8a33147e1e5451d48ad93b600242448454913f227c4568c6d0f2631a22aace5305623a8a221c4790885145e3048a3a889b11349db84d4895f149400792b10eca00340058661095e15543b89566895f1d9400686612ace1484292851713e2276c0058133095e079451844af8cc2145c2928d5d026e10240998521148e06dc07984ae948f149428b87510cc252fc09b813323a235742048345036d27c63a885c70cc21b9432d95931fc127761588ea693b7172c48fc02108c922b63cc87ab18f5227e63a8c770f2a319a3ffc75b0b96196c38843899402277417889f0853b1984ac9829d0042003c2e385cb0cc21b9432d83890ffe11cc44f840d2935227e37e875d2b611ffe8d0846087131bf4587838908ed0a7633095930ffe1c9437e824b0486171c2e586610dca196c14e91d08fff171c33086e50f0a1df4ac987fe8cf712cc25742e58dca526a14ec0210046003c10c889f05ca1e243ae875b0f721ecc33d86790cee0a7423b8501030620045ae805916662d6c0da467b8432016c456867b0a02060c96d880116ba01640da8b32915b016c10c829d0d02124405c8a11143228ec4fc839503690b9639280090ffe103471c833b065a104c17385f3232202e402d8a11143228ec51189f914720e54172489f801212242298819895246823ffd37b001e1bf458792148fe3410c0b38f3e8f071c9436e87b30ed1076620281d908591b561b191b08d57087c32886d70c0e))) (q (ReplayFast.packedGroup 6 0x2dce21d84b096e310f436f86250ba12dae5b587b10f3625ca55ac01b001e2ad412a4b3980362ce217fcb7105fe25b25b8c7b10f5e261a5b6cb6d12e61e5c4b74b6d8f5e1e744c74b6b93161e744b64b65887218c422e4903887610e44814b6387ba006c5444b61802a11c433980aa96bb1b842584b5b887a1b7c2ec48b380be11d421d88b30a5e1e8c4588b598dc212da5a9c98713161e2c4c44b498dce12da5a3c4750dc245ea0eac01b001e1b940ea4ae980362ba25a2c3cf22712d0e2388b418806554a475c64b11d52cee47888ef0f3e23b2488c00f12212ce633982a6966722cc45887a111552cbe2ab840c9657200442f460592ee19444c445a98c0a16a2594c05f00360a841528e9f0ce60ef41b38b25964a2ca44b9878b12e12ca63ca87a113212c964c6898f0f1e25ba58bc3b705492c2621c845e922302540f78090843f55fc10e821f12212c0658089910f3a25c2580c7a90f2225ca572cae5131a1ebc4b84aff887a19a433182cd156d2bee1ec953895f3006c00785cb04a52bce8b182a4939f1b9c4e74af1931e1e444c64aed8c6618b43314ae9877a0f4c152488589ba221256ecae915ba236a574c8d706c624d2573c1f110f92b963d187a912dd2b8e44c87a311152b86394917695bf006c9384add8f3e23624bac32f22a1240e2a784ce8c0726043018974870f0e1c481898695a71bf4392926a95a30d2c5f64ac388e21b541b18e9f0d092b061db8ff0957f10e40338460957b006c55dc673054123de4a4894b0f1625321d3c3a711ed2ac655888da957310f400d800f27722ade36f85d6956b463412649038c02235a47fc8ff12021e7c4814ab386561ae43894aaf955e260a558c8c90f462362557c9810f4624ca556c92912921e8c4a54a7f94fe262c4c3879712692aae46b822112252aa61e28989130e1e8c49a4a95952a25bc4b8879f12d92a5654a89890f56263254ac7a50f42261a53fca7f0f361eb44c74a8f951e1e6c3d38990951f262c3c8898894ff24ec3c98936878b0f1449c879f126d0f163d687a713190bfe3d6896e838f21f43cf887e80bf071c21c83c51e6a29fc02f8439078a40e40e38f35151e388c710843b152a0bfc86a4a9588720f140e392531e692a3e4ee8a8f00be2aa475343c580be0f1454a9042878b0f1402f847b224e2c5c6b84aa98866569a553d19710f12a961b18e9e9543252454dc4d9127d2a5e44684df12912a568e183c4952710ec21c887d09be136442e8bbd10e50f160e383c495233c2ca498f3e951f071c99784391e6a0f1602f8f0b16ee3cfa1c7c47507890e1e2fe85ff11b107563748252838f017c0e39043071e075404582c51d4e10cc20c838683ab071c0ea804b1f5a017c821800f012a2a3c28d816d21ba48fc7ff4a8f838e0754874805f20863a9c2198419204d0e3e007808f0122071c02f9043286221b420c8d7c83ab071c02f9043001e07547cb8a8b071d2a3686e93db21c5075616481c70872430400d939105aa075405891151f5907560e38e3708e22a34753805f2086106421988e3055641ec71a95b1017a07544944a8d801e02540e3805f208610740b690dd1ffe4c340c48fad257a50cc75e4a8b801e0244a18808e95130f241524a8785f20bd44a3862f11ad29e61dd8094917f241c1cc891a908312cc49545a992ee234c3048978871f35ac753421b8436238c1ca890684370e3c1c688de838f017c0e38439043640e21c3c15311450b2e49b888b09ba24b20eac439016253d46e341c7838e0754353838705963a9a1c3c43903aa012c10d8fa321aa071c34385a908824fc48384359801e02441e8808e8597017c1c58419086624a48c286350c3618c449888c9126624dc89e884083ab075410dd41b038d075602f81c70d0e086c2198ea7083221b402e847508e210e471181d5165a0b2c902852c859724e421c808b11c619ac15583af20e2241c2e5926722d65124869866f126e2324300893283ab10e4711805f08663a9c20c886d00ba43242c5815b1146022c47182ab20e2491c0ea83871fea4b448098fa283ab006c007843b23a20754399948a8437003c21c841d2b1a04ec8d48d8b2191071e02f805d001e10e410d81c705960d6420e8f251c46524c71e42cb80be086c21c91a92071071e10d805f038e012c9ce82ca838f086c4a3805f00360d6443d804b017a019c03288d7112e071c04588ed05ea420449a41c7801e006404a88af037a071c45f89350772299c96547f18b163442311c00f27fd16a623f817927f643221acc05f1d4e10cc20c893484370d64349805f00ba10e410d90d50b520b243f8421b8436188c2d4c3590d32017c02e84391e4a3a9c21985a9083221b44948a7908c2073c03382cf11920bdc4714a7980be01741ac8f2508663a9c34c85a9083224a4164866711c618bc17b88c88b53532482a421b8b5229e4164847b0d26017c10d4a798b5211ec1ac869300be01743f8821ba0ae086c87a47f18432006c21d94970cce19a45a991948b5308641ac805f00ba10f42388623264a16a4a4b86690b924b8a311c69308e2012ca228fc08b5308641ac805f00ba10f42388f25264a3a9c219847108ea2cb4a46856d0a5214b4375808b064e21b443f83a510d10d66238942080bf10e402f85a906b202cc05b8fad1b863e8c6e28e6927ea3efc31187f10d26) (q (ReplayFast.packedGroup 6 0x87c46988c70446231217ec98b11ba26144be89190c960d3404fc221013d060606e894d01be0d9c0b28ccc81c7096412d88fc81bf038c06d8181120e1b6406f8935125229d48a4862b0bea187c46489311266088412d864b082d038e02f80db02ca24dc3d0892f01c6169212fc18f0181038e06d805f126e1e844978181120e0d3c18280dd1276153c2ab892d1172038c48d839905f9038e07180db126e1bcc02f8aa901ba24ec21e843b22c619cc33683a7155e0fec12f8807105e4ed4907893085fb036c02f89370f4224bc17e954f12550bf61b880db00be24dc3d08181078a079e1f181208303036c37c892a82cb060406d8165035e24aa0c0c165030207cc0d781f92682077e48588a68303059406e8475087611c421c8181067a0cd4203840508021ddc2118973124e230c2b386e309ae24644b38399214d06060b28367085e077c0c081650772037400d82a70e32129a0c0c1651222076c33580dd08ea006c15282bd0776060455a852d116a25cc47985091785077e0b28367085e11d400d81e7054a0eec296801b162e19a4488805f01ba077c0b2801907ce2ad42068b5b168e40b44a887a511da22bc4bb8b750ca230920f3c16506ce10bc1e88b4700be25443d2895483bf262c3d2897282cb017c0ef87a101ba036c0f3893b125e0594206854f125a13745bf888a82cb017c0ef87a101b6079c497816503ca21b20b2c0db03ce017c0ef87a1125e06ec0b281f110d9059600c84750272036c45c891b0e3e228c5348375022a20543f581650a0e21020f3c05f03be1e8406e84750036003c00a80190c4a04ec0f38b25152a50f4203819103c620ac47488bd0266224c1d9854112420c1c1fb8e6b10260bf4336867312d6097c47d41e780be1e84312813b0f3e11d400c81e703f607e4099887b10c2220442e86f50a8221aa37ac05f0f3e21ec183871f073e0fdc1ba881305fa19b4339887904be219a312c62503e607ec42f46258036003c00a8019115607bca1e454183024b6a15ec40106b615020efc0dd01b6006c49b898f080e077c1ad902b162e10ba0efc0db126e245437a81df1132033c45881ef10f9077e02f8a9512de036c49b80dd131e101c23a800f00320d940fa81df03d610bc4608133116214b404785090302248c08a87f68303006c1dc8aba81bb036c02f877303022c9415e878b126e037431286f583f621f2312c05f0f161bd42008915086610d41dd83650c4a22c237ac05f0f16245438e86f508ea006c00c892307f210cc4ed83d1116204dc3d388d906c63a7c15347a787320c1421c834d0fd2240412c87a7086a10144608375022a204c0608805037a038c44c89572326258a3f4ce9f0f4f0d94312c0cf113103760c080db00be0af43c589370ee62c9400d835b01ba3a7c15383ef86b610041db843081bb0d6c02f878b0376079c0fc81f31182226445880dd07de248c2008541876e10ba1f7c71d087610e41cf87ed0a6615042678962857b25643b9805f03020fbc5a9808901b624e415e86ef0eee2c941ad862508691dde23a833f080245ba37cc43b107518960fd887e857b060402f877307de2d4c15e86250c6a23da312c05f03021dcc31242bd8302017c3b982bd0c4b29d447b42bd91b606044c68917069e017c3b983ef16a610e4312897b044223dc30d898308be010c15e93ba8c4b060402f877307de2d4c31388f689730cec19781fb08690fbe3c9878d1319060602f8181035e25643c68954830306041a5c719061f06bc49e418181b6017c49c878d126a037e5b2892881b7017c06d87730f222bc45478b651295036e06d899100be037c20a8aad155210e433983a708ba18d40c040df81b6037c4a5862b14e9037e06d80df1312252c8a482fb11b50af615e87f2835f10ec5ac40df81b6037c318894a81bf036c4c8866d130645ac4a59149122e25ec00d800f11b6094c18740db80be0d2c06d8b010ce625b206dc34b01b6037c0d783ef16ca129e339894c87df017c3d389548697036c06f834b035e24f42388a7516ca187c340434b80be1ea4580896d28b2129c1f7896903b7076c1a544a780be25b4318894087df16d4468801b001e45ac3368253121e0c3c4b541af88761b840d788b309610d2e8c686251571076e32e8b70835f10ec2918b5c821f10f421c89452336232a06fc05f0f46105400a847111622aa45728af101be19cc057810f11de2b9c0d7887c821f006ca3b40df80be2bc4572841515521e8c21c81db165e129c33686731246258c5578d47074e43fc183839304be037c02f841515522b9457885570826039c0db8b61021e06061778ab081bf22641a980df100a204c8b040db81b64d0402f87a30302255c0f0c43b0dde12e20c0c13b08ea10ec5c340db8276017c3d1841508ea10f421d8439175214b42978b9315522bc448a83050696033c571919312c612dc37c86eb0ce625e41d383ef05de2ac48cd8369155e097c06d87e903021fec4188ad10b761dda06dc0db01c6042c0f088c09753017c3d38ba9096625545b2893c97531e8c25989569217242c067888e974b2dac49d879912692e661959548972711d421d8b590a5d25b64b689890f6225c24b6c7a70f5225b25b6cb6d25b12e3623a8019026e2cbc0994af195e21e8c3cb8990970f20ec2974b7f83ee21b25bec6fd0e4a02249354b798dce) (ReplayFast.packedGroup 6 0x18dc2ec86170c5e1bac35893d30cfa1f14294956b02fa1b5231bc87f0d5a1f0c0464551811a21fc35685510a3a1f0a2a8c63710fe037c356862d0fba19e404686490ca2154231bc62d0d5a21fc046829b01e321ec3278864811b1ab407886630cd218dc046835d2709023631686ad01e219a414d887f0d5a03c4331851d0e22023431680df0fba19e42a846378d5a39bc07846258536154643d887d10f217f40e444118aae31e2078c6ad011a03c443d886d05f22192078c0f107160234379887f01be1e2431686ad053621ec436886b0e3e0dcc40b884f28da1d0443b851d0ca103c6379862d04c603c4208829081e3337c04686f310fe18b4007835d0a9e0a6c04880f111c60e9446f441199be38c404686f310fe18b4312829b0aa21044a23854f8a9e22fa208c62d04c61bcc14786ad10fe037c04687e70fba10441a3877d003210ec00a8439099e03dc03493eb0a9e24a20e4c0df0f1207222a8c62d04c61bcc312828f0bea38c4356887f01be02343f3800f002a103c9e986370aa1189600780910aa703c443245518ca21fa20e4c1c910d9023631682630de60d8c14885f51c7621fc06f87890d5a003c00a808d0cc619a4576862f10fa01b451088690aa20e2c1dc957b0e3e21aa2a8c403001e005403686f508ea00642168889053604dc6f98b2a811b098c1b182911c76100c0078015011a023c1ac86f5027610b403686250c6e2a4a046c5f501be1e2404682d307160f2c1dc886910d61b6438f87412af6211c43e880f0f7e154c440408d9c6217d406f843d003610ec2388865054a03c41c083b710d2023443e94210aa103c666f8b0d01e1023606f8789075e2e5c66f883f085237641dd837f1046217c354815901191bce43f80df0f121ab421e843904321bcc28e823d048221ec43e886510d20ebc0da85f50bfa2a9a379c87f01be18b435686631c621bcc3f5871b030219e43ee47e78df61bf43ee471b8432037c3c4843d087621ec42e886d10ee21e41a986d72206209c40888250fce20fc4268ad12b5221a443e86e304721bec36688650e36516a3f5c62d10fe098c356843d08721fb43f585f28fdb037c00d800f002a11c400c867d0f7e1f1432646f38de61fae14585c08de71bcc43747e990da037c3c4829b03910c1e18389608f8721dc325887a8f4f25e444a84dd12bd180e301897f0bf225da301c6030bee17f44bc46d5970a217a316c6ad08e21b54341451d8c5a147236ac87f01be1e9c3e287bf0da91e9e356886d10ce0bcc43d47a586620d0414a4777911e253c26d89508eeb1f543e186f781e6134e26986f712ba137c4b144d39126226426c889081e711d421d84710872133c26980f30acd1c6621d843901e6135a38ac43b0872133a388c6d90da2245237bc4dd09b625ba356c6ad251d1bd6007808f06b22222379c43900d2118236ac01b001e005400c864c8d5b18d443743738e3e0fb41c98372839321f443583550e160fb41c981c88c9b2a4ca1e40db81b6037c49c40dd81be03744c8451d887a147436f823d0cd21742302c60511e223ac47646058c0a193c326897a8ca310f436786d70da217644bc45518e1a1b322a7c3a5072624122a0c8c7074a232228ec43d156d087610e83870c1225fa1bac33906e91426203877689c315b45d244b982ee1382253c1d713d510c637d8b80882f1bf458743fb8752324a0e3c79b038d0fde3ec84b887df1e3c3ba43e381ca35621e2c7d12b1d0e9e36e8710807f122401f40df8e66037a1c7c30b1ba9015602a93e4841b1bdc1064375866254da17ec7d90a39071e3438d62837b165c6fa41a982aa362a0c8c2ab1861060621e84392a15059643f80df8352017c0c08191152a037c0b28b29086506a606f805f030206445928a9502ca11d400c94310d5a10cc599852d15160ee409b8b848323071c06f816503520d940c8843908be019406e91b1110106a606f816501ba0bf444e843303520fbc1dd8919019e22d20d4c0dd02ca037c0d482fd113a276c219818728620ee41c788b5037a249a17ec1a9030e071c06f816508660bf4a1886ad07720e3c42e886b037a217a17ecabd038d06a60e380df02ca0bf40d48b8d086619cc1dd8c2883530bf40c080df02ca03744c7889d1186101421a81a906ea31f20d4c1a90b490bf60c080df02ca037417e898f113a230c2028a6703660dd62a884dd12cd0bf60e380df0a822ce20dec1bd022a03020e3c1910872117c02f81c70f3e0bf444b819100ca21ea17ec1c700be03740c082fd12061e7ca87430789ba225a0e3c05f0302071c1ba88fe843b10f421c85f5070e17cc4c041c78302261c06f805f01ba0bf420386fd02ca10cc21a832b043a010c0e380bf017a3c94025421d8302037c02f80dd05fa101c0b2843506b6245436c86791302036c1b18add04b60d9444c8387069210cc1c58b3f043a0c1a0c8c181032225221bac18101be017c06e82fd080e059421a835b122a0d9444c80db06c62b741748307967650c4182c0cf1161064602f81910f3e251a17ec98f0f3e262a0c8c18101be059402f81910daa23da0c8c0df05fa232c43781910ce6239417488f885fb060447b805e8303037c0b280dd06ce06045b291b11299060606f836702ca06045a184308303037c1b3816501ba0e2c0c08a752292187c31593410e2a1b3c66682fc843f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfce17988f886d701b402f87ad125207ec1b19170861f0c3c4a687bd01be027c4a5430f85fa0dac187894b0f924482187c10f05fa06044a389450ada1ccc06f878d0e3a14743eb89431252192c36b85f707e64eb442a8859104620cc3a0873f0d3a0eac8e542fd821e251c46584b112960bf44a480df0fae0c3a258c2fd1292043c4a3806d00361f2402f809f129a1e6c49481fb06ce3a7c6b282a685fb232c087894700da006c00787030c120bf432189430962252c293805f0f5a1e4c494894d03f6101c5a2890904a653e2293c7b701e112c6087894701be03c43e2830f85f624a217ec2fd021e251c036805f01be1eb43c9894b1252253437281fb080e2b4c195843485fb043c4a388cb0e061e2418789290fa21f144a5894d0da2428c38e883d107e214c41191b911f2100c036894b03f6043c4a384b10e8219243278dd311ca0bf416086408963252c03681fb021e006c007801500320e2c2ac8d6100e20d6c05e80bf1212012c1d8866901162292187c8cb021e0c3a1ccc35712790c3e17d894685fb1bac49e410f85fa232c087853d12920c3c3ec87cd0f8224a44a5894d0e3a0e6431484b10a4d0c3e17e88cb0a7a2524044805f01be252c18789290f2e253456986e7127914f63e994588963037c3c486d1087a10ec42a8823127a1bac258915f0a0e192439f452787e61c7406f878906ed0e661f9871d06aa037c3c489431fde159a187c7cd087a10e48cd806d03f62b0a17ec06d001e0c3c4a483990a4e252c3e6805f0a7a24a40fd84330b4e0f4c3b2804b05f914f63cb82ef129a19cc47c4527861e25244a1843b0872037c3c487d90f825194494894d107a0bbc414885311f2510c3378533128a133ca8f85e087330e644a580df0da21e243ec87c112522534177871d07e623e433789450c023fbca3143c588761bac4f0439980da02243e686e50cb6176402f8ad3129a1e5c49481fb078a374c9f8843280db21c41cc806c874722c41d18914843b17d421e84390d721b942a8821c813f1b74569832b2875023618586e90d9901b6046886d14d601b404f852710e1027e535806d08ea217c29586e70a7a017c3af874d0eb618dc43483a3013e337c044854f10f519361d088e08c6f01b4535874d0eae1d7c21e843b06161b34316c3331b61189639286dd2629187e0798b790eed180e1f582a48bb310f432d85d885ff0bfc49789370f5624d229ec53d10e913862708b6b125d17e61ee8a888b831b9c36e8a6c8acf1b4c2fc870a8aa71bec37e8b6c8a7b0234436806d0f621e7443d8b7d1101027e00d8019001e0054a1e806d08ea10f421d847115a61b3444091ef013e0c5a1ebc801114d02361eb806d10e21b9c007801b002a00645b98521287a023429e832d15bd023600d8019001e0054046806c8a7b0f5c03688710dce017c217832b06ce2b4c43e879511010f5e574806c87970ccc19f842c873f1b74569439980da0d5e21d89ce84db1b9c569421d887a10ec10e85a90dfe03c43729166813f0e64136408d8fa21f2c326406d80da003c00a85c100d601bc046809f0c6250dc438409f813e21f20b2c4390d4a117204fc09f00da170400d8019001e0054a1e806b287e1364439409f80da003c00a85c102ca01bc04684390fb2402c22e85f50c36027c43681650f1221fc368946310861fd41ab806d001e00542e0806b0086023417a887710f221941cf87452776217c434821907ae4faa1cfc3ab0f121b44385884522ea20fc41187c111021c749d381550e850e6629985370e3221ca1acc9590c96255204fc06d10c50236036886310fe0234036809f06b621ec52482f710ca0f2c9c286630f860a6c66f886b073e217c9d28870811b21fc06f8789011a1c44036809f0a7a17d423a801910c621ec43e886928c60bdc41f886510460e641ac842907a20ee442f813710d62e14283928a873301b4431808d10fa21fc434853d0bea037c3c4839910f60bdc4328a49053621ac38f957b0a9f1a4c053439980da218c43d82f710ca2924434887f07320a6c435454183f2445a29ec06d001e0054a688a7500dd0e1e2a088da843b0e1c46a897f0c1226020e4c54f1249023e10e838711a90236036808d011e1b7c007801500de01ac3158436811f0234a68862b10dd0236036801b001e094c331808d0716027c1b3914d01ba1f5c0e48c07011e470429e886310d2088443b453d8cc614f43e1887e8a7b11d42388567002a006c0078019210e2204a1e826d8a7a21820e4c06d0036003c1298663012218142a940f1801e00542388019087209b4801867c813f218c43d82fb10d90236036800f002a10e42e0804300de11742fa862b10fe187c046886310d221dc3e18879069a1b6404f408d91ae25dc489897f04421b5c12d907680db1ab443f808d00da07240784551a32e180a078c08d10fe1ab407841c9847a1f0a036c08d0c9221fc06f862d04c61ab4007806d1c760a3c1b586510fba19e40e4862501210726356887f0aa2023432481c880db1544046864910fe1ab403681c985a603c2036c08d0c9221fc31686ad001e0054048829b0c6e1474088862f0ca217d403681c908061bd21b9c3ed257e0dca2a8c08d0c9221fc356843d0aa21ae42ec87c28aa315443168e3b06b221fc06f842904c60d8c1488403011a19243568475087a003c00a84710032) (ReplayFast.packedGroup 6 0xeae21e911284db2af4133c0f1002a1bf4392808d019e11d400d8267011218d43da86270ce609b417f83ab07a61db41dc852a87a71bf4392808d05fe188a1e3c907118e0bbc47a43ab801e1bf4392808d16720f1c60342ff80da003c1ee808b180d099e1d580f104ce1c942ea82ff0f661edc53643ab84ce0bfc3d987b707561b9c53643a3874624da1d5c7b701e21c9423a843b0ede12dc295426785fe1ecc3db86fd019e01b421e843b08721d3c3af845f00ca099c447895709be254217fc0f10e4a11d417f86dd0f062b4c3b383dd17310bfe02f80f1002a1bf4392808d019e01b41cf806500ce0fb41e983dd05fe0eac3a3890a87db1bf4392808d00da006c00787690eda1b9c372863b180e19e404582a7169a2e3496d43b9971a4b72078c0cf00da10e4078806708bd0eae45788b10f5a228a078c0cf087203c41368339065646741cc943b04ce1484269439f9612033a1ccc06d03af10e409c40f1819e01b421c80f10273019422f40f1802a10f400d843b01e217243308af281e303c437e8725011a192421e8471043e075c113932302710dae555897683af1bf4392808d01e2087c32f843d08e2075c992875b0eca0cac19a805f014e10bc18a841b120d075e37e8725011a087c09cc36d0cbe1bf4036847500320f740458a41030606140eb81ef0c4a04e417f830d20da017a078c6fd0e4a023400a8af90c921ccc036843d08e203c4836901f2646017c1b59073014e058420d88a7234624aa1b5c43906a641a41aec47b1a7d0d4e2c48fc483ab552c78840f1844e37ba00ac01b002a1ed433982a1011f197c35340158dfa1c9404680cf00da10e42308065157e0d4c00a826d24d6075407885a9039e0dac047835c86d703c437e8725011a49ac0ea83530b52073c10f826d0eaa1d8480f805f06d60db648586da86d701b40458a41030a07bc17f435d843e0aa4036890b224e1b6c0458f4e811f315c4a94015801e005400c8439066e0224801808f1c5a089c32484412a02073a1a9c6dd0f662acc569434f80da0d368368dd286531b645688b950e810c3e49c89070762228a17eca9d014d0a460b6958c843b0ee453c41cb867e0cd483641c5866a14220e1c475087611c421c8eb0837f0d8c405823d203906068d6946682570bfc3f1805e822b0d34194408d887a10ec04641138cf20a82087c1f128a503ce0458dd281e31b9456940cf81e6022407880cf021e044c3dd839f01b5044e06781131281043e4948941129a043c089c949152e250421c893d23262a6a087c79d00be1f1c4a5810f07160ea41d2839311ca242448e8b3d11960bbc14d88f8821f1e7402f87c71296043c42d9175127a044c9d481bb038a072c45d836d1119044e1a88353119622343199436821f510c1f785330a6e22ec38c893e81e703c449480cf128211c44a387b100be03cc3f182fb1196060433e40f381e6043c07880cf128224a44a387b100be1f94a41843d08761de436686e11279043e07880cf128224a44a387b100be1f944a582fb119614744a186630c9638c2079c0f301e224a40678941128e1ec402f87b31292520c21e843b15a641b43a786e50dd208744a18909172e20fc3fe8d3911ca043c48e829b07e5043e1c68cdf014e11040da40f3819e25040788929128e1ec402f87b3129210f4185830d06560cdc35c8909123a0bec17982f9071a232c47c88e50a4e19e40da8219052256ac31c40f1819e2504036801b001e005400c80f1021e101c3dc805f0226251c079830d0656247421a842f0d36078c0f78a271b9a22ec08a88a4822702242e08ad2821f03c40678941129a043c3e7805f0f2a51544a4410f929a03c4067894100da251c3cc805f0f962524089810f066a156426f888c822701b400783d507a61d7421480951ba5043e078894d019e250408789470f32017c3e5843d087611c408994210e9d044e03685e9152d043e238868281e71ee4569805f0dba1eac4a440f181e6252c06f80f1087610e43be84ce81e7252c06f80f10f7e033c08740f19296037c067894101e603c455084711ba103c64a6894101e624fc29b847508e215844a580df00da043c3ea894701e2184c4a186630c96438426d8591111a07d4827410f95422502067c10f05fa0c3c4a480cf02260d3c48486f91279044e4a48947129a1e4c02f852700da006c00780150032044c49481fb0fa20d8c4a586d10e3a1c2c41e883f101e214c41191b911f2100c216838b0e861d0432788e507720f4448e88a507f205248d741139292251c4a6879300be10541cc87dc819f043c4a382fd061e2524293801b001e005400c836b0f121edc3e2894b12521b441aa870b107a21144079175037e04ac198832d06ba0da4484888d074a070c06788bb114a155c20881b3123a044c38f83ed235d06fe036801b001e005400c81f103ca229445d83ab037d149e21e84390bea17f48cb89448963098c340412b861e2524087894705fa0dac3e2892906aa1edc3c4893d025612c41878949021e251c17e836b0f6e252c36887c512520d543c485f50e1620fc411883d101e15b421e843b0dd6458c48e871f072651bc1f6913b235d04ae4a586d1128e10f421c9197128a17f4385883d108620a4412812b12861bac8af85d7047a19a2095c439087a465c4a2864b28a2440c47c8219025512c64a386390cf2)) (q (ReplayFast.packedGroup 6 0x253a00dc533001e005400c80db0bea29b43e0808f002a006406d878912b224ac4a9895712b61b5c1aa870b10a2510a007c4b3019e10e4036845f00860e6400a801901b61a9430d85f504da1a1c047843b00361f7c2b6859d0a46165c6e984cf0f4e04e400780950dde50ac04680150032036c3c4829b02420e1c1d1830f28ca0d4407188430fea09fc11083c6811b006400a80df03cd006e03680150032036c352826d08ea006c21d87c10a5a04ec58884b70d661bbc0468dd301e605e40b78dc8811b023c00c817702d605d496d808c811f03740478627019d023e06e80f1021e023c00a801901b6033c3f289870732240c18340f1821e037400a801901b6033c1cc862f0c561f94481811505f603c446c411580320b2a087c0dd002a006406d808f0fb9037e00c80150391037621c845d019d006600c811501be033c06e83990ee9006600a80dd003211d4087852d0965043e00a801902ca1bac33180dd021e045406f812b0fb6101c00d817b00da07bc840806d0872156404f919d09a505ee03681ef001e0f44045880b180d059600c8139887612da095c1af0031045600c801508e204544c683670696033c5f194030f7e19f208ac01501ba25c421d8439025625945de81148257037400a84d912e1045626f889a821f11d49d2852d03c103c644288ce81bb006437c8015003230cc067843900da117422f804300ce04541cc80dd01be1c443c487c501e224644898887118e245438e8fe509ba20f4486885321320ddc1ff88b681e3005400c8c33019e10e4036845d08be010c033811501ba043c1cc812b01e22262095c0df0f1210e4036845d0bea117c033839908762e5c0da883f104612dc25986eb0a0e165c38a87a706d6192c354410f802a006461980cf087201b422e845f0086019c08a80dd073207ec1c583b1075e027c8ce810f00da005445888ef078a022c3318dd2821f12cc291810f1105037621c8399186610ec4c6889b09ba259448184cf2b06037208ac5f500da07ec3ec83f70c36189c533843301be03744c1897b1ab60e2c46d825b022a245a078c43b096e12cc3778523060a245200cc0150032101c078812b0f8a150448180df026f25944c684dd113504ae0788a6c8227225c325889481e3006400a87bf01be256200cc439019e117400a80dd0032033c03680f103f636fc0338dd302261f64453808b12aa239c17b88cc822711d400a813b0a5e03c400c806d03f6003c6e980950b42044c3f7833d080a070a089c0cf0732242a078c01900da005406e80cf07321f640fd86630cd217240e287ef03be00542e481c500da11d421d83d10116099c1e5817b26ee465200cc0cf00da075c00a84750a520064536409f86624a9a00cc01501ba10e45848019013e1c3422e409f802a037458487d500da019c078800f06ce1bec23a801b038a10b404f81391ba6094c089873124d638c402e86051bde0f441b64113801e087204fcaff0c56198a00cc0dd00da11d400c80b7013d03c637d847506161b8c9358731076e27ba04fc42903de078c09983d6811f18ac067408d8036003c1298c07043e086c786405f80ce0a5200ac73308ea006c0078471019e005404681cb013e017c5b684e10aa6463c31881db02ca02248b5808f04a6087c10d86a7165a407c82e8353014d027e0468015019e01b45848065013e1d6c30f409f819e00540468113039604ac0368b0900ce04dc00786dd02725414078874d013d04e621e862b0ba104de04680150396044c0958165019e01b45848067027204dc00d9447054a0eac17f4165861a1ca4078413996c604da089c137003617e4067813700da006c0b2813902260c8404581672acd04e6067808d00da01943e38138839704dc1ea806d03de10cc1e5834d0396099c836434d80da04dc0f783d508661f2c0468015019e36fc03680650ded0c866df806c84cf0cac2164137811a10ec09b8b49169904e600a86f6826f033c03684390272023400a861e82271fe4036410f89ba22a204fc0650c3d023608982672a8a027c1ec86e9064e48ac23a80190226099caa2809f07b21ba41ab8323066602343948137021e1d341eb4113821e099caa2809f061601b40f8808b02260ccc1a7411380da099caa2809f011614941ec81f1021e1f34190830b08724e142d4834d08623c7c6f28e2f2926386a087c2672a8a027c1ec8db100be099caa28357002a0d6c089409f819e0054133809f07a60064007835723120254374847514fe017c087832306660234394874d026e0f5a087c267019e0d5c8c4801507720f4c53f805f0dd20c2c21e843b0eba1d3c37f810f0ba22a1c47343d386ae46243e68b650226017a136c26d00d90ee61338357231224aa136c635157d027e04f82670dd214941ed801b0c060c2c316906c84cf033c21c845f04ce149403681f1019e019c5bc85a70f9a1f4449588cd05f62552133c0cf073256b40ef411392b6255c3cb892a821f01b421c845d08be019c31d40f18df61b74935409f821e01b200ac26d04ce03c400a86fd0e4a0234067806d0036003c04f80670c5e0954089804b0ff202f4a74809502ce24444f185d512aa086c2a78cde8437086c48d864d1209044e067809f00da019c13380f100da003c02587f9017a05cc04a409f813e099c37e8725011a03c4a5283ab04da005400d81130c75) (q (ReplayFast.packedGroup 6 0x47ba1ccc18b17390e3e005937482cb3b549218164870f2ddc021438188324d6a122c49104890db62469421226208920b2d445091a3c5209bcf13224a393a021c137008605921b5c48d04fd09860c382d504c10916090870e801f003c12241dd801e07721acc00f091d0d5e007848a821b003c0864355801e4baa1a9c00f18210d4600789e481eb003c07a434f801e364a1a6c00f089d014e00780528697003c9844329801e152a192c00f071d0c86007958680ab003c02a430f801e4b1a185c00f26590c1e0079268860b003c7744303801e4762150c00f0e4d09fe007927e84db003c8954265801e46f2116c00f097508a60079108844b003c23b41e7801e08b200ec00f0039077e00782c71b0e124498482e306f20a8c1508381042e16c4366868509f6037a0edc00f005e124498482e325324a2415385b10d021a1435084130aba037a09bd39f026d075e857904a826f4c2c09b41c3a65e46a43438668826f070c0218f09008611ec58f8f070d3e354409b41c3a616070c0218f090086488c78181d727ea3c1a0ebcefd1b1a017499a85cb0d3e02ec5eb8f0b08661a6c20d8a288387010c9858f09001e070c8e693d51e09070e77e8efb062a0aac23d8185053a3c0c06b889f000a0004548911b045208942228f070b6a09cc2ee86a50c760c942598b348383003c8e6413788f6070a021c00f026e076c0f38043003e4bb40e08091018205e40eb8f6d2046077c81b82c1239a405481981b10b7e0c540c789d326ba27220efc1372b12010a0ebc00f03b604dc021801f0122077c13282c1239a11040eb426583be192409b8043003e02440f382c104c9077e00781db026e010c97680c1003e079c0ef802d223a4734979904e83bf007c88e8f768087003c0ed81e70086396473f91cd04d9076e0ef847f03b64f0c81841db83be42ac0f081da83bf079c7b6847b03bd09be3be8d2884db56bc74242659ed211047bb4137801e04dc13291cd27aa40ca132c265290e003c09b826504da47340eb844104dd09b600791cd059237048d4869b2b5e4142132c1e7026e09949cf8f7684cb003c6d7847b00ba2c7c7ba869f09321a6c7bc8dc10eb62f5c0458dad1bc614b20f0c47b2976387a09bc13703ce02f40f0827f206e09b4a08826484ff53841368265018209fc34386930d36415c1339029209d09fe136939d04c9078600f958d02da03040f391f103c209fc7b6903905ff11fc165c69b093509fe13f847b0932125c3438e1f215d09fea9a8f7883c340c41ae904a826f078409b426f9f22413a132c1e71eda3ddc23d869328310786132800f225609bc0f09033291e40c20f0c00f2256076c13f93f503c109fe16493110b92170c34f9445222a4f5c53b847305aa177425e9391054619fc00b867b22c509be0f38f71291e3dca132c265026f09b4911903703ce04da136c1e71ee2504482442698d4240a2133c18f271109960f380bd003e05fc2f5425baa4e0a920e4c5b904ee0722129c16127c1048e007931b2612048c0e041e784a6079c0254253808601740588d6d1cfe11ec025825302722c7c7434253808602c474182530182404c74191f11d1644ea129c00f2256523c742421f8d4a2f5a10ec4ad23a1086e162924c83cf0b8c88f93908273003c984869f0922473409c8dad0bca198c5eb95b320010786a47904c83bf4f0c7b841dbab5e41120ebcf912035072e3be824283874f0c78141af89e642720bdc41b0605010e9a580428273003c2488fdf2649010e0b28139202a010c0809036808704e4021817b0526070a0bdc139202a09d434f817b0d3640e48f8902305564e642da866317ae1ccc81885831f8905ee007869f0086117c09c901504ea377402e939d02f630247b6903129d2124498491cd1b5a13dc5eb93250f0e06ba0e4c65904560e9418141c58d6e14120e1d0350d3204e480a8275008616ec850846118123014350865b0c1e40e43d08c0c835f1794800417ba73a3db4164800f261212446ee805d262244bc393948f232a13ec8194139827205969858efe827304e40b28e27206905960078ddd0086017409c9157059e02f49848b1f08fa40cc8e69393206230e481c4139a06e012c09bc693273a3db2095d47f1c99048613286171005045618a94ef2af9044e3c8879714c1043e1d883ad140503ce00791cd081903c691080ba81c7003c134826f0039037e0078e4081bb349c401805a81b74b1472440cf828a01da047c59b0ac902361d2832880db0a846ae935680373f4c3f2401988521f9200ac2c10221003e007806d073e019c067400f819e01b40eb8019002a003c06d80df0fc2006c06e808d0e1a023c33187e7087610e4718926b0ef6133c071877681bf005400c80db011a1ef423880dd001e513c067401b81c6037c00d40e381ba005400c80db011a1c3409c40df802a003c1ac408d801e023c00a801901b6033c3f287dd0732240c3d3800f002a006406d87dd011e033c3f289030732023406f81130c96544206fc00f01ba023c31d85dd002a006406d87e50ada037ca46800f002a023c331804b27ae3eaa06fc00f002a006406d87e50ada023c3318439217e012c2508fa0811b003c00a801901b61f7406787e512060e6409b401b811e254a007c0dd001e18c4067400f8872033c22e843b0872003c00d84cf019e0e64447895709ba) (ReplayFast.packedGroup 6 0x87e9c0903e80a30aa4091921b087e3ea476d8fa51cc23eac028863f1eba087c09d8fd1014d087e76d8e611f5650b401191f105223dbc7d6922d1eb9070e4d98f00825312449f4834a82474d2c279812308f604a4a3c852882530d7410f81c30eb619241138123025211ec8d48b1f0d363b3c7348d8526690d76279835c8a570bdc8914521882e15921aec47b28f214841ae821f0a5604940b18cde8a57488c10f8129224e0ac49948f8e8a53012c733435da73e1484911835d0249149e34d90f286bb04a41ae821e8a471a647604123a73e048a290cb11043d14768e786bb239e12441a5936b0d7e484c28241238246087c28e8d7319bd1476094821f0a1334bc53e412382523ca409143c78562359a091c21f1506048c23d8509163e0f1a284d3f5043e070c3ad8227025211ec21f8b77008634fc7df8e45239d048e09184f39506087a091c43f0246010c9fa821f26ce55ca1aed1d70289048e09183c70252524c9948fb08247048ca498124824710fc22e81bb0252048c99480bb0d3216441ae43f7996606ba1aeca390d424d3210fcb77043d09a66838d0b0d42169a10dc2cd0435087e9cf821f04d210fc021812306ba3e44a408f4a86bb13cc10fd39f04d2048c23d83f7043e07047918b1f1e91087e1138129024617142e5821f0d3e198c3a887611fc20d7477244e18d362b32134d39f09c2048c7c885091e8a3d04134952b1e8d142685584e1a696048c21f8043025211ec9e184e089e7445416a9207025113866ce8d9b1dba473c72744b989de54821c3c7291fe10bb6163900e84f351d476f424584f21c24307416585520b8c0b28bb4825311ec58f812884371a8465641658b621a0209bc3a5142104a6091847b048a04a40e7813702ca392410d947b1da9086e6c7813927863c4a0b2c1cf087e0e1c091869f04363c4c0b2812326d6523c78a421b839e048c34f821b02cb3b540168164826f04a41228123273e3c62094c24502460bb409491251ca504a612291a90d360bb425c8123026e51ec094413789c2048c23d813689c3048c21f8508897311040918e5528f60fda176d1a90d361a1c220843f048a0e1c09184f305da3d449b38ee104d256bc7a442ed8d361a1c091847b0a3a0bb47c884b92052138225cd3c31e810bb634d851d0d361a1c09195af1c3e51147a6911508e62f5c17682f1097216d465783168a3b048c23d843f0a124d9c223450984363b943ad8b8327aa3b7a279c12307ee048cad78e1f1e9504de9e1813689c34f0c7a34447a7863b721fbc04b1dc50916541835d08f64f0c223913f08f651e41d5912705620aa40e7843f1f02420c1fb84910d4646a4171824505da0bdc340861517b9111e541913f08f651e489382b123521a6c1d581c30eca56d221ccbe91fb10fde8418f6b20b90fbe3a587dc86e70e4c1b943dd8bbe111a1b0d395028909869b3804284371924113813883c300b404d8261271104a672b82691f223942091c123043605bc9158123087e04a423583868253048c10d84f9069604a4091821b02de13e40f0826d024610fc1c38df323521a6c9ea8fba83c304a49cf83ee825304a410d8123005a11ec0b782c9238a4bda094c123025211ac1fb4129a73e048c0d281c1087104960258fb280a3008c148863f22ae0b3c2fa821124ce3fc416e8125025200741128051009e19d406e924106c24d52091c4e103c2048c21f838702ce0f72270d39f03c2488c091843f070e059c16c863f1f6651ec76144dd8352010a26dc16124a9094ea02809a8247086c21f838705b2488c12981231532398a091d125087e086c12992231f020b641c340b18162048a129c43f070e11eca3c825289b3059c2694253834a086c0b38a9929c209b42698ec319be094c76444d38bd6133e0068b4f2721069601681a4897755e41a5421b87ee4e7c10d81e108d612ec9a58e7a843707840ba922b03c2133c059821b132d133e25d81e108d6133c8928f8704ce070484344cf9cce07041338ec8897707840ba81e1059217ac006941b092f5104744448f891a122e12d822488ef05ccac6447585923a92238c3c91f8d113e1b5848d0cd608941ed876309f6570412a43a3803e0e8a0f0c43f03c20e1a1d1c0b11f2e4ada0f0d39f24460784802804b1f66099c8d490ed0d0e1a6c1d141e183c218fc0b982cf23521a1c21e4445816e455a21ec2111d1107869a581e088630b24744420588c2279a0f0c431003e02dc0f09223223a40120f0c0b7040a4dac91180c503c23ecc7c08da31c023e3c09d880c840b02dc00f8205087a4ef421d443da23a3e44876443ba7aa3eba102c0b7227629bc1028571238e10a418b4431896611ec21f845f0862078421e80b3146110c621d847b088a10f47c88430888b4e6c025443da786398a21dd2231ce910c67648ebf086244ec8f894ca88733e447644431862e29bc73b44118592447c74443f989ce08921fbc43f070d072e24681ca87e709a41b5876a87df399c8928f8687db1cf4a538b0287bb02dc96b43d983823d221e9c4f907a50f5e16390b487a705c448f43d189f208921e5c31501b10f1e0258fbc80bb01746df80bd02731a7c09c849128410f161628b90877316444cf43b7976e010a1d6d4e104da0c5a1d5c04b1f0d0db6246827f06d904561558114874740a487a411582a604521cfc48d2846)))) (q (q (ReplayFast.packedGroup 6 0x2e6a12fc18d04bd0696091843f034a01f4267852b05b215841ac84f902d649b46f984d51e524cdc26c8fa709861174689914b2682305c8a0872086b314ac1ac93370ac30b642958561224e048c156924520e9158609185c083870aa415881c28a5706949b384ce89b33ea43838fac899f470c98543598246497c58842d9838201f2134c2b7014d070ea2080a6834b44fc091934b034a048c9a5807d1cc207049228eb6834b4ca4748407d82460694058807d00561a7c0e182691d6a02e489281d505863fc465c912722460ac429582f5014e0ef45144269834a048c01580b11e5217120e1c0b100fa048c0d281c31d6a449499481d4838702c453e8123034a02c48869570834b4b14058c1230162069479b81230056389c83982d9024600ac712869f03863fdc89985c30b920db413390d68387048c54c826d2076555c86b41a5816200ac0e181a51c4e048c1348359224a39cc27781490ba90d661ac8123099e134c0b980a686b3048c2b091251ce648fc740426984da136413441a58246069472641c38056070c091801f06b217642efc13b2b1a29322ecc1230bb253042ea45d9891a089427385d5859216be34f86690a731ccc28843598246389c54c826d003e0a44053816106b21a7c0b082c9226619a42da87330a2213a41d1c11520790d6680b934720e9070e01580b10d3e048c1ac8eef1d2e070a1acc02b06b2048c1368f391b32365c1d18475814e058494a43f38a7229da1d1c2c707464c44280850323290e8e0b4891e86b3048c01580b10d3e3c040aa93470387387c79c40b18056048c0e18f371f4a389c83980b105b3449475a40b181624c7c1d141c383860b641f9847502465054015939b06b1133e5378fd686b3048c2b091250d3e1244a10834b1aee39cc74080c528e63adc1ac84ce8ac3048c80b92e11d2111d61f981c308e90fce16c802b02460fcc00f931d0d3e0e8c6dc8dbb1ede3d7406294731f4e12341b58225099f13ec24543f382460b6476d8eef07e64dac78b8f3887e7048c63942d98386048c1f9847504da133c16c84e59cc251fc7d344cf84da09a2245d195226509a609182691d02449480b426982464b84134447582463c448928e4c87e7048c17283f31ede09b49ed8fa687e7048c0588f011c0e4f6c79c42e5a21a2a6476d41c38056048c7138edb03864d2c72641c38056048c7138d991b2e473c0e1821902aa17d407e85871b06139406c8a9f036909a69ed8eb68443511424684f280a311dc05e8f9680571924091843f08ba00ac86c826920e644fc2dd856100a2029c15582c918ba55dc62c40518c92048c01590d904d241cc89f856104ee10fc22e91f107e612cc86e87071a1a51645ff402b80561924091805104d2073c922913f224a437c2b08eb9091a0884a224269a66e00aa028c02b04d20144091913f266e0752134c4cf087e1174015802d024609a405382c905ca0a4c29e8bd5055649ec74842e584d2007c88e80b70592276421f845d0056048c0bf826d05ca1a8456c91330eaa2d3c03642e58b42468c28b91c719b909a6267843f08ba00ac016848302460b448f8848b0966007ca1682e505221a1c13484750b0a3ffa267d48700550fce091907304ee10fc16891f10cce19a486e86e50d2e175c2d782a507922764230829318110b96168958d0cce19a41e482e48443048c35090e721b200ac00f84cf014e0aac39c841b059217ac88e91a3016e315481f9179189e555c86f8c4b00ce2f4c1108c3b0dd20fca267c477052240fc91f8ffa8917025c091853d087e118414989e7017a133c23b416582ce10f205ac675091500ae324802b024602d47d285c1162252a40a685d8816b10fc05a86490056048c99481652542171689f907282cb12440b240b58c9200ac09180b521b23ea4994907f039d02d6324802b0246177c2e085df0d4219240158123087e11748fb85d50b8a4dac05a91c70b3e28ca2efc6a10c9200ac09193291f4a3eb42c2812329523e342ecc0a723ae3d722ead13f1d21171689f907326c2405a2e0d13f1efd16a67d293611edd159e8b592608acb527c36385050d6e175a2b0c051005515662068ff08aa70ca406f45518e4a1edc3b545418f6e4dea279d2451e7101460918f3b00a2048c88a82d5240e3c442dd911b032208247af80a680a3048c79b82a90246445416a920705463c441b882ab2536029c8078eee8057014401581231f5500ae2a080510055071615081c50ed500ae09185511cc200ac2794551803e4c740918fa51ede161c2a78fad23e22a7c053454f81fa05546c1454b8b7609ec9cc454180a2048c76d405180a2012a0bdc69702f5145e28b80a68a7b4be429e8eb88a2f0e0453840518a2e014229ed2f904ee3a4228bc517202514de00e8529895a033228bc43f05a2077a028c05102463cec9948f11223616ec0c88209014e0b1c5da420b86960d6428b405180a2048c29492f92245077e1a5849105c6564c809820b176a077c80780130b621adc35985052532157434245298a520aa476d8fa51cc23dfc00f82ab0122029c05b94e11ede4f647ae4529887e14a402582a928660a4c7488eb908c235ec6bb82ab04ee16ec0538c0517fe1bac0ef45298552393479b8f11005e0aac94c80a705c6061c807930d1ddd0146028802b0246502c279d27b1f510d7619d88032161) (q (ReplayFast.packedGroup 6 0x5ee0e1802b02f60e648338f99205e09a400f8381083a070405390bb055606341648359284a06c21c0c4d3005642e400f90bb09d20e0405382d10bbe16ba1c0d0b9205e42ec2ba863484d300ac8178f991e560e040e090bb28023fac1e98268870300ac7958381205d0e660bd81c30056010c2f2801f076e3df43218f9d0afe0b242f5912f0276192c7cd841d284a14947c58f5b03620aac1cc464b859213a42d74643808607041368f9b243a3d6a2f2c02b076e3df489f8ed8876f070c1db42cb8b2a15fc867417b838600ac165817b20cd0b1e0c6835882f700ac81790bd1f320b1c00f82c902f650ac14890b9247e3faa0bdc02b04ee40bc05382ab083205ec0e08dc121761694219925082f700ac81780a7083238447078f992172161c0bd90c10bee42ec2d08642858f00ac8178f2b01760ab46b380a7058e17922c8c18d24750e069b090b88597070c02182cb292a073a165c1c3008600ac16594951f3d0b2e0e1802b08fe51a489f8f31003e0b2404885eb070250ac8f890c50596434a1c0c0430056164470d8649044e425c155841907021a1c34d866921a61d6c2fb85a12196190e626818d0a6a2e721c0c0430c8607046e084330b220e042d28c4c8c87010c32482270056190c32585f7086616441c085a71899192e3f88e148c8716848598c670d42468c1c08c4c8c6b063494e4291803e0a422f2c45d13f117568938f1c83874c7c2ea81c3104200d42f2935f0c9652643218635227e3dfc7eb935920e918d641086348c97070c2f2935f0baa208424480a70c6218d41348be11fad17962f285d5038620846c386350c6f44fc0ea46359e223cec79f85bb04ee1a5c8f1463389d215bc0af850c8bcb175405381c31042179489f94a920e5179678884bb1e7517560e18821006a175431b85e52932190c31986350d3244fc9068f888c673b8476f83911dc9179631b85e50c66449a2f2c6370baa070c41084891dc23b542dd86310bca3b92321c76502ee52649af83190d4216742148bbb0fc21f942eb84370efe2b2ca3082008c7349cc08e4637838612242ea8631104218dca34952b1ea118c601282248bab175431c86308c831a648df46398baa070c4108637a8d218d689f81ce85db0b541764633855a0ac47bd4631a58a182689f8f808bab070c41085d50c6218247708ee50b76179613b869923c517562ea81c30bca20843198ee11dbe3b7430bc47d0c2d18ce41086088bab070c41085d489371a6423f849a8c63073c76a8f130d3218b623f94188c531a6430646178d3250622eac5d50c1351a48558f428387185c304869f0c5235440158f2b0d3e070ca6b46298c12185c015861b0d3e3f340158625a24e0ab415890588c374f540e08f2e8c1300ac30d802b0c1200ac89f81cf0c4751a47be46178056185c83386198056186230bc02b0c2e187e015913f1db242ac796461ba0ce186689f8f2a8c2f3df485590688c273e7c85590c48c133b64a348f308c0b200c33f460388fa11fc7ce43fd906e21541fe46018ae64b4a2fcd5911b8117de2469393044917a629f80c900391796350875d1bad17567708ed51dae12ee13b82ab1951104616694a0868b1d4c28242e589f20d2a16cc4ef1d4102c6164841102ce024a03ec12304ce3ce2015c12300fa02c431f8e27059e008c015942502ea070418182d91b9e3fe406081a52aae3d7216cc07d01620c0c31f8e27005605d401182cf0a36370421981230a2e0704a1282e505b10c0e01191571bda021c027830285cb029c380834506660cfc35886bb0dfa378471581b30646331c0c58ba717360e545d942d980fa02c4713812b005506961a58ff3097504ae01182cf0a3650949338211087a372433a86b30d820c2a058c2d9034a048c79c80b102563bbc27c834b05c904ae09181a502563c049bf8f3882570694091812b1e7114be0a78eee89cb1de43ed412b834a048c09581a5024601f46cb8d99239e0b969228eda80fb0b9403e44d5a6c60b1c30c44d3891a089427d843f8d3e1234a10959905920de61b5919526210b960d2812309a60de427c834b1efe139427c834b1db605bc1368fa71efe10fc172801f1ede0a4405383150832054c2978b31013e13542618b368a5f0c9c37787610a5d1396091941286f3069426983790baa070409184e50bc30b8c70290128bab048c76d8e4d1b2e04e48fb8f3a8b8717742d5c49105c61a1434086a101e60c14209880886f3134c0d2812306f2133e00f841d014e07042358da505923dbc7bf8f5d03623e9c6e0818b0556133a1bcc123087e3b6c6cb82158272076e24881db05c60b1c6c383d706f2085418288030d09136616484d91d1205d405e911e89a7069409184d304da170c2ea8123025605bc16491c50b561dc22e1c26d024649142e144d3824617840e084d30bca3adc952903c8bab3adc981907489a706942ea817509a517860d285d508d617842f2c25f2711178609181a50baa007c20e80a70382025c23581b120ea3fe481e82ab03120d622ecc51708662e6c04589ca8ac3007c20e80a708d60b241ac8dc10ac117560918eef04ce17160e08f388b873ce400f95b68b830b242308bd48ac30aac7eb901720f60504a714359803e0d642f5452b85a2510226cc2c90bd6003424b44cf8a2e10cc4e58b9b059202ea1acc2c9003e44746e091a30a2e) (ReplayFast.packedGroup 6 0x179c2ab90008387001405f848905260a3c1b485e7200211642af8f050b42267a0bdd48f029a04fc002814f04f6122461c8f611e9a05643508ac4829f053409f8005029e3834729414f827e053400286171ec239420a6c13f0912001405c814d02f642ac77085e72002070c76f877d029d070e23e844682f717d413d82931a6e1a644f686a1029f382c772414d800a42ac723414b829e212209fd13f0c3e00140158f2d291e3cbc0158e4b09224bc401382e3243e02aa061c4630b3e300a002c0051b4a030c8e1814a8187030c0a68005029604fc1728eef03823ce40c591a109ce4bba061c0c3027e18da061c13f0c9200ac0a6814b1e22208479d8f3702aa4d1c061414b827e00140bd82e502963604780417b827e00140bd9367202d05ee09f800502f60ab49b392a1207505ee9b38f00829b04fc002802b1c1e085409f802b000a3cac85c936726c240ba09fc0051b4a04fc002814d1042073c0bd82e503824d9c0e181db04c22fa47ed426188fa2c441e385df1aad076e593901a83874d9c0e08f1528ea3bea0bdc13f029a00140bd81c326ce36849b08438838720840e786991e264d9c2b48efa82f720840e7910d02f636847039361164e41f20bdd10d1e2606a477d414d8056001409f8649044e3c3c0e181cf027241a40bd814d1fa905ee09f802b000a3c3c32482270386073c09c9069221a05ea0e1c5f50386076c83441c3a6c209820a6c14d05b104fe0028da5227e04fa0dfc5f1015105662dd8628827f0564410813f037e09a40e081c3292a3d0a0e1c1bb038509a60df800502b2208409f869504d216ec34c82770732170c30642698376208428381c38b160f243a491ca837f05644108005037e4dac0e08f070c823c0a0dfc159104200149b38f07164e3c120bdd5b90085056689f80050296010c09f802b1dda05640e0921d1e59056632482271e5e11f458f8f3102724f0c796414ba6ce001209fc0051c0e04fc00282e5029620840ac817b227e3d0a0bdd13f1042523c7a441598d3244fca3a85691e81052e09f802b227e51d4797413f800a0b94703910d261609a47814005838605ec0a5815926be0a4400281c1036204fc7eb8f7f20ea06242b0413f82f6052c0ac935f000a133c0e1817b029605649af8291000a070409f81b10312007c20e80a705560d6209fc1c10362007c20e80a71eba3fe415582c6800b0a440bd815926be052c0e18005027e07040df42ed9e761c1c79f41bfa6be02ec0d881be827f3f5c09f8f10837f44fc9af8edb1dde3ce40c491a10af6274428a89cc800b05640e0829102f605649af814b000a3f5c7888f7f280241d2002c29102f605649af814b104206fc76d8fa91eba3e9c8fe8005295906fe0bd815926be0a440a58821056e06fc5888eef1e720624a718d871e7d0ade79d8ffb2802437a0dfc1c302f6052c0ac8291014e4d7c0d888210b7602ec15b80a71dde062413b82ab0832274c4e189c5037e272a148c17b02b24d7c0a581c31ede405c0608291003e10740e080a7207a06c4155818f06b10a460e1814b202e44fc780419196223c020acc14b03220bb40ac93871fed05660ac819102960a44053815302960bb47d28159032209b414880a70b22435a176c159003e052c0e182ed070204ecac682fc870305ec8d084e720de0642176c1910296056414880a702b605ec8d084e720dd05660c8814b02b20bb479b8be91fed0bb60c8936102b206440a593d91ddd05660a5815920e644fc79b41598322052c0bd882102b24d8479d41598322052c0ac838105da2c44788438189fe052c09d815b123e029a176c1590a6606440158649018741bc27584ed0b0e144c07e83cb018505660a581c302b216a476d41598322052c1c0815902b63ce4053818d090a0bb404e4381962206440a583808187161c91b951b2b76030c26287070e0a4de440f4381a68e3ce20c8c14b02f6208401a81c31bc2377c81d8381003e4684273958903220f4c16485eb0bee04ecad1904287a7468481f90170b763dbc81e81b104f2159412f80a705fa2bd415583b781162e7a0c8c14b038605ec410903f202e16ec1488191014d0e060a581c31e024b1481d414b82f620840e1814b003e46841c083b726be10740e081b107a617940e78f631f263edc155857f03160b242f58519173917962698f831eae3dec2bf923c89a71a6413b94751b120c5a1e9cf75164e3dca1dbc38102f6052c8d084e71042070c1db83d31f62134c7b181431d41134e41091a109ce0a447c9815b1d410f4e0e1817b10420e04a4a83b68793162c85043b79ee219047ba438182f6052c410838126be07041db9469185651d40e0935f1042402400f841d25220c5a1dbc1c302f60e040a594691042007c9af80c103824134aca884884f30b44ac691a109121594333866b05420f2428284a908b219bc151414b82f6070c1db935f029609e48528be9227e3d5a13cc14b02f60edc24481c3060e09e4769414b876e07041e9847f02f60edc0e184d328d2052c2efd4bb1f99052e410935f029617e4a3a939d0d3643e2269c3d303864c2a1e9c3b7038205ec41081c307a651a4a3a8f4887a711fc58f8f06876f0e041db83d32b7218221e9c3b7070206a476e43b78702070cab78ed287032edc1c04399a8ea3d021c0c47f02f620840e190ab163e411a134d48f1e09))) (q (ReplayFast.packedGroup 6 0x47c400281c30a46483476241c3800a0124324822700f60b44097814f01b647c40e181e50d32126424f847f0b1239a20f2ce0b1d9d070e002804900f604bc324822701b60b440a7848d044a13ec1b591f1299e3f8c29881c30bda1b343b186690d0e127a0e1c58b1d15036e324822700f604bc02482d101b6053e246822509f61a7ca10837881b7012403d91f10386036c0f282611a6e053c24f4261809201ec16891f1025e070c0028d5503ca036c246822509f60dac3248227299e14c42ee85ed0d9a1d8c33585b50c19079606d920d21e5070e024807b23e2070c32081dba8f6382c7df41c3800a012403d812f091a089427d836b05a21924113803b299e14c42f686cd0ec619a4337924b0ab61194943412f800a00ac09781c31d56523c75641c3800a012403d91f1025e558c8d0817b0386428476041c3800a012403d812f23e246840bd956303ca1a6c8ad90a11d8d04be024807b23e200ac09781c32186138486441c59fc6010a0e1c12f009201ec01581c303b60712111d47b1f39076e16893110d3e47c4248834b1fc64fa42d190af0242185413a8c02838704bc024807b23e20014230829304ea070c2d190af180504be024807b23e246840bd812f01b6076c7f1939d1f5e2c9c7d841db81b62b3487790eb208a1654850412f809201ec8f8812f03873f8ca3d948f03861a6c7dd412f809201ec8f891a102f600142d1812e82f7122434f85e727d104be14991f123420e2c13a812f0aca523c1d6412f85a242bc5ec84e70cd63064111817b17ca04ec1e1941e80f7065403d8049000a00ac0ed8eab1cbe04bc246822509f611fc58f843f1d5d04be002802b1d5a15c4274812f1d35076e02481db091a089427d843f0092065403d800500560984149829188c20b2413a82ab17a909a6155939884c33e2ca34909683b7065403d802b03b651ec7cd41db80560716a3d948f1f390566849948f062d01ee0028049038a09b40ca81d5052601ec24481db08ca0b24247801308aa17741308d5502b23b02130c261055609dc5ea426194de39e20e2c04904c207140ead1a10912179c0ea900100264b6c9e641c584c207140244261809219241138215032a01ec00281db000a1194149804904c2059c15582c917aa2c640b092ba84c302f42d091d5146507168d085652342122416491330cd61a840e24215a342140428184890d3e508424541e5a91e3b2a0edce5d28d23a8a03dc0492342001403d84fb087e0a4c97c84b308ca2ffa03dc07b0092468424481db0d421a7c0e28565059219aa0edc07b009246840ed81d5002610c20edc07b009246842b2913283ab12242f3900108b21cac773407b80f61a7c35091a1032a1a1c27f81c3273a3ec47da83911f5d070e24f84990ae2162423f8fba832b404c024417ba15e1432097c1610a1901ee024819500f61b94896407b80f601248d085030912508432482270a0206548ca817b027613fc002932b0b5a42c433e80df225a19843dc8551012a024c00480bd15960c9c8808201025e016418b92b9008a523c7c7407ba342140c24494210c92089c2808195232a16d40e186e50cd20aa403d41c3800a46842818489284219241138501032a46547aa932a832b44cc024417b891250848d085010a06139c3248227000a05ec33386690b6a4654372932b0b5a1a0416a8f550a7201ec79382ab1f1d05ee164804881b71a64293407ba5f24e62024c0db00923c44015906702f64d7c0a2817b01b600ac02490671e224d7c03d8fd682f7012406d81d48093036c30c80db000a44fc726804926063b6a09fd32b234101b603689f280933834024406d93ea0e344fb404981b60014024813f0526393479d827b02f60aa41558dc1014e3cfc03680451db501b6a2083d70eca00ec2d582e309aa4a64336806d017e078c0f281c282f7152c726413f83b6012606d8005227e393479b8f3b0b7609ec0228edb00760b8c9b1910b25f602fc0c3819527320124a608eef0552000431c40db8056036c0bd813f1e1e085434f8fcd0c490856015817b000a04fc74781cf01b6118414992f90d32302435081c120e252e4835413f81b619241138489027e036c0bd8215039e07045938f14842b036c0edd35f14f905ee002802b02f6076c89f8e4a83b7036c3248227091204fc002913f02f6036c7298489060e2c9c7284099823a000404c41bf817e06fa0bdc0db227e05ec015861a82f7036c3248227091204fc0bd41c38dbe0c020bdc17b08fa44fc06d92f9163e076c1548dc10385076e9cc85b50632070e2708f5082f705ec89f80db09120f6413d8045060e3b7a0bdd13f01b607047a486990b8647aa09fc69f0bce4004858869f284208945f8830481b7001409f817b01b63a4a0bdc13f0386076c7c0802b20d251a40bd81ce83b704fc0e1802b20d2076c706847d163e073a0edc13f038600ac83480051ec241f20e1c13f258a070c99d8ed48387523c09f802b258a3c3c0028f611e2905eea519282827f44fc09f414f8b1e3ed20a6d1d30b3d04fe09f8005029a393c0a78edd005234dc7a185fb2505053e0a6813f02f62c9c0a7417b9c1a3d0a0a7c14d1e8200147b0813e829b523c2c1814f04ea04fc0a6817b029e00140e18e0d1e920a4c23291bf18061a6c2cd8f50838709d400280bf246214ec01d84890386279c4f484650b42) (q (ReplayFast.packedGroup 6 0x26a210acff10009079e24480050d42508410a83c3004200d41d08369050201a494380eb28e2079c97f91da83cf0f0c10a800500420e841b48069006a4a1ca38839b0d421994956872d03cd0f2e04f9438878708543508489074245741b48fcf066e070a1d0c005042a2f343aa91b7078508561bc8005179a077c0108035074201aa036c21500d90f2651c89b51469077e1bc84b303bd0f0e161824e852f071414b4049807e01221c8c649044e365c9628e2486f30e441bc8005064200841d0c287073736c40e342eb99ba0bac6454399801e049c8d04395857a3fc21bcc37909120c8400283910727019c17ec2fd260d0b261c98ce519c60b221c9c2eb05921e5c6464391864200141c6c02126650e060028021038d0de600282c30cc90d667a892c521e50c860028307a65202e2182d2a121b90c065af956516950bf63379206822729940898a2d14550b960ff93c9040d0b1e2448261011207f416382bd05221b32171c9af137a26fc64489b085b330846118c1e85a3104c06f42c9991e0bac67342c78912131c27d84590cda15aa152d3290009036e13480da8547029c753858f04d10a4627e9296851b28ec3c58a3e84f726fc5c789b684f3167c101426999ee3f746a7879119e5098638094c681b7036c7534223811212249d7853b0cde4c0210fca2514120bac4fe421787de4a043ee4215842a0e545404215941a0e8450b41e5945228ac3c98a2e83bf119451841dbab3e27ec1c983a51419075e3f287792501071e10882c304a9055e0ab80a683871e940e18294838b104c20786828387443c2584195858600120bdcf3f258a43720abd53f0a5e3cda099d32b0265053e1cd8b2316262c5209cc1ef03e2390c68d412f9c8635346a4879719e101760ae81611e8d00e602e803907f6329c1ca8cbe82372c447a6948f1e8d03ce68085d319f6071c3cf8d0281b7036c0798cb7074233d2079c3af0752328a06dcc3f18d60e94626405d882a33fc01c4049a93a3124943400d9fda075a002c02b000a012402e800d01b6046c16891f10a5605e43b290b521821a7c09782930a7a11840798c0d181e1e443c58bf707ea302a08dc02b00ba003483380050092029c08d869f059244cc2e48327062a0aac22f8c3c82370174015800d000a3aa483390bd04f6046c0228f988237085406dc05d0056003470780492172036c09c82d123e244bc0a790c10e66046c85d413981b6003402e802b2172383c02480a70592053c85d84e902c216ba06dc00d00ba00ac83380051d52012485e827b01b60b44a7081df03c9036e02e802b001a419c85e84bb014d003602491a1001a070406d817b0592369a06dc049001a122400281db01b504be1f383e506b6459206dc005009200349af91a1038601242f0800d809246842448005001a1a7c2f390012162036c16891f1262205ec0ab85530b92053c27d8bbf096a372c62040db80920034acc812e801b036c09c8195000a017402482d11d6a014400694e1054a4f74739419580ba029c00280db1d7212ec7484139800a017406d8eb5009206548f88fe31d7a153c74040db8092036c168805d000a14f409c81c503cb014400682a506e201147d2929b1eb9071609c803b0092036c8f882d100ba001429e829323422ed41719299001a085c15181872b1a09e42058471077615742a685d70dbe0c0486e930d1ffd04e602494e101b7017406d81cf032a4a147bf40db80ba065405380050a7a01147d485bb04d101ee10f90d880bb00140e2802b00f601740e093d51d59017603d804901b61a7c2958649044e04e400284d90056071403d804901b60014324822702720704111816f09f201746f9947b09c23e8a02ec16f00ba0a3206dc1c5005607940028e8f25f2036c0228f7c83cb0714024807b00560794295868703821784301849883cb0714024800500560a4c0f28e9b1d5e0aac13b85c0842b178402441e580560714024807b0382036c3018005163e0a4c1489096838b01ec0e08649044e12248d081c50d3e05eca10832106310716002804900f612240e281db85a2146c2958009001a4e440eac66f2a290716024807b01b600148d0935f038713dc164825b280e003405e81750bd5036e02485e100f719241138049005601ec06d82d1038641a40ea81cf029e07120ead1f1187241c20e1c04901b647c41688649044e46840e1814f02f5070e02480db23e201ec00281cf038607547498e5b09363a620eac1c300f6073c02480db23e2075434c8c39093211fc7c441c38092036c7f1807b23e2070c84191f32031070e024807b01b63f8c0e791f10d32070c24f40db80f6192411380490056036c83481db291e41ac164814e83b700ac03d80db0092073c8098622838b523c83540db81b609b403d8005038a3a4c7468a6f1cd907160ca807b038a0756a3d8f80838b01248d080db04da139c164848f001a025409d8ea0838716242c5902081b70124324822701b604be10a81d481b701ec0e7804901b651a48098f8081b701ec0e78195291e51a47c1407b80920014015807b23e204bc13680db03863aac75995351ce1070e06d80490c92089c03d82d1025e053c13691f1000a00ac1498461038643248628d3721423e6c2ca81c483874e040218fe302e6076c13d8699273a2c140a48f5a81b7036c324822700f604bc02482d1029e) (ReplayFast.packedGroup 6 0x1c20a6c005001e0b3400486690ea60534118821c829b003c00282cd23a600248e3942d029a05ec006414d859a50b40a641d5a2820416143831b084e04141b7419f899a310a0bdc6970d361ffa0a6c2cd001a05ec34c8358801b33c463382f518390026002800f059a42b4006814d0cce19ac04487630ea6067c2448008833f0014166866b0ea61d8c3338089215a0ccc0cf86cc83870f0414841bfa84219943b18d6e829b1194002800f001a05341c8848908a2046a004c19f0d9a0d0c13082950012477a0cfc4fb23410536002802306060144a67820a8237468403fc4fb095d01ee1b18410807b45ac8a5824e80730ef47f8400d801e001416691d30b3e01fc01e8005001e0b348e9800d0c7e008c23b8051234204ec1ea8a671826522c33482330d0e0fd4118803900ba088c0fc807b04fa30843c787a1186900e608d849f0071046e16c803b893e07e413e807a801b00f4002800f059a474c2448391001a19ac3a983cf1c72092c127400d800a003c1c8803d059a122400680470cb60f3c0e1400d800a003c1c8807f007a0b348e984890cd2003401d811b14ce06fa08dd4cf00761224213819f03c60754925400d800a003c16691d3007a173c61b807f0172046c0d8814d2342304c0e28b850019092e1b1814e801b09ec803800d21c507165c289b682fb295c50e81312565046e05c8005001e0b348e9803d0b9e30dc03f84890846053406f811b04f60714098414d807a003c002812787763fc201ec03d000a003c166814c807b0014007803d00464ca4028403d800a003c166807f007a474c08d407f800a34bc007403d800a003c16681270cce19ac04487532342141435f84a908ca4a1c00493b3007a4b2418d8fcf00fd049e002800f059a474c244817d0cb646849f49329024d08e62c085732075049e32d8005008e0b340288127046b45ac8c69260824f02e40f2937b0cf23f3c093417d800a003c994800502fa18f405c8465147a28cc3d48a2282fb02f48ab817d170a26fc4db87a91361088e2ca90af0afa41120fcceb70c023ad20f3d16b2356093a087c12f021e2c1c5bd82f7163907160e2814513e1071608785890afa45cc3fb419598ca33bc17a8c18830b27a451289fd14aa1aac529414f9f9e1e9414a910f04c61a12093c9df07120ba417b8a0a8237046c087ca1f0fee4b1477c400f801e00148ab810f016e18fc8d0817f024e48ba09fc67305d5043e002800f059e468431f810f02ce088c923410f800a043c2e7800f0c7e455c8568303017a533c09f817e821f003c0028023059e1224a45866705421a84086d177038d03360538ea70b1e0bac62d405d801a00e65469042801f001400785cf007200840ca810d019a00142e7803500ba2b1c1918021215a04b40c1865d0d42122411c8231021e01a417e410f85ca123c2cf405d800a42b42e78021025a060c32d865d0d421224219810f2a7608e403493070cda0172087c433006a008403582410b4e043c0a740cd8912003c00285cf0072065401a8261019a46045a081b9158e10bc0c2810303f2071411e959329ed071601085cf021a00d40378489006a098402a823523f10616002803500421224130806b047a08c4ac994f703ba060c4009254819b003c01c8195019a0612086c437006a2fec03540cd838a040c0028021006a079c1188069250e043425582790199079e00285cf006a2b1c19180210495071600280350042122413085cf215a01ac11e82312b26079c01081fd038a0d54a7b4185832a061414e925484f3122401a8261052d08d611a866109ca0876244803504c2008497f801d043a46820cac039001e09e40ca42a3861e14a48d04279800a00d42e783230662091c11b830f04f2122401a8261000a0a5e456831084f303343618dc8842f032c1888779042d065601c80050042003c0ca827909120e4a13cc65d24c200120cac039000a00840ca806304970b0c930419580720014010800f0b9e42b40ca81e7825a060a0cac005091200d413081952b2608e4143806704524c1c94381e709560a5c3968cb323a213fc1c2813484730014103c02124c1079e244803504c200840389287046203d4a7b41b9804210b492d94b0829f08b4151412d891200d413092ff027d00e6002800f0b9e42b409680890d42197432d81b9027e060c400803907ea454c8c083212342088c0a78ea7245226fc4de8673075106e6244833306860984191829524c500e6007812d0cb6197435080050b9e00e44f78323046e092ca9d8331065a08cc05c81e7040e07f48d0854d037108ce01d8537069500e6400800f025a196c32e86a1000a192419091a1044600e475389b11352107c17a82e3231a269a111c72f2965079e946839b137e26c450789bc83bf132c07b41c381ca498208dc11b02f5043e0e1810f142a0ecc4f941c3935a26a41d789be825b00141c88489284256c2072cfcf06c6070a054c489015237ac111400f83be00140f383790702003c01a83a11b6219aa007c005006a0e8401082390466003c8d0806b06a20f8c072812d073209b413c810a87531e2c4e0405d82260172116c035091219b4116845887430084143835f00d50e061c081de83cb07941d087ad0f36298a1d2d2d5014d0e8652d879714bd0176753805d074226c44df8239074a26b21d0cea700ba0e6e4d889bf0752))))) (q (q (q (ReplayFast.packedGroup 6 0x192409a86710ce6103402f82d10159017e05481bb00bd04d6190802b0012046c03581128267348468f878b1a3904a68e38d1f19820e7462d411ba1824324a4790ce8207384470a948f1c2d03c6015800900d6118404380eb89220d7406f824281cf42f4862948f2195021e05c8a3d147628e43cf90c10d32434a035c00522d6463492080870cba00142e78713069230dc8b5800908c200ac3249329017201ac51e8a231422017c1c583e10db206ec206881b147d021e0028087059e19a2043c0050b9e30dc8b5800922da11840158669059a04a4035c0b9147a288c09b800e80bf168c02e8a32809303d426b400f82b2029a004c0050012003c6c884890bce4004392869f216250842e590ad00920dd43be82570c764d0436e8bb91bf61b32024c69f0912179c85890012842172c94190ad26f6150468287b90c22075c144825709962282007c0090d3e00141618cb880130014007802125fe1224007803504c2001400490ad2646468427b84f523a245fa007c00903820024002800f00be01241958335011210b4166944080930014004806b000a0024007805f091201241998e9f047d012621980491aa5017e007800926be0014324805f06720cac19a8337010e089c6bb8e291b9a377c0d98295017e38b413e818b1385017e004800500be01ae35083190eb60b7a02fc0050012039c035800526be017c02440e7801e002400290ad1aa61d94a1385cf017e51f424486fb0dfa533c1308113004e37a471f8b551b89003e002800f00d70b0c03540a9817228645118a3d191228ea035c00500124d7c6a9805f215a1224333866b01124c8a02fc33f00bd003e00282c3000a173c00490ad001e0cfc19a947c801f003c00285cf00124d7c856805f0aaa468202fc6bb198e3fc2024c5cf215a51f2007c0050012147c2e790ad09121194228830a8013003c004810300be0124002821b0b4e008416694d3091200d413090ad00d61e140cb80a90d9a131ca0440a9859a1d8c335406b800a086c2d3806b050e008416694d315ae122401a8261215a0d1c33587630ea605ec366406b800a008416694d315ae122401a8261215a1044127933f063a02a4073806b0216519c2668521033d039e244803504c202ec0d681ab068e4b3c266924881530b34a69844f0c7d012602f8005001e040c10d804901522a9490340a9859a093c8c4866a80930014007804902060cb419e814d0436017c05484b303a902a619e881909a10126002800f0206086c02f805d0b46002401082cd29a6122401a8261215a039c14394f700922d5c229845900d203ac3b187530d9a03240ef867b0a02199c05481b081d71994337821e8093001401082cd29a6122401a826129ee0a1c8568067260e4a1c02484cb037e19bc078919f29160d148d040e7829a001400781030436017c02e85a30012008416694d315ae122401a8261215a1044127933f068e0c7408d91c900d6039c0758459026a0f6c09981c4826b05f40c281948237001400782cd0012040c56b8489006a098401094d308220d1c08d80eb2491046e00280090206003c01082cd29a612cc56b8489006a09842088347029a086c02f85a31072040c002800f059a00240108489006a09842658dbd0ea619aa02fc0050012008400782cd0206534c56b821b091200d413090ad023612cc01e81050326068c8888347026a067426692cf08a6005c99f80c900be09540df9189079a0b1a0d1c4890f0a068c0cb86cd098e557a0cbc75306fa0a4209ac021059a534c56b8489006a09848569111068e067426692cf08a6005c99f80c904aa019c36681fd0ea6070a08dc005001e00240818021059a534c56b821b091200d4130811b026a108c88894f70b3e081c01a8021045e0f3407a835508a6019c0ff4135800a003c081821b0b3e04d20c9c31d0ec61bc209ac005215a003c0048489006a0984081811b043a008416694d302d2064c18e822f26560c941bd81970269064e0b48021059a534c12a83e907be005c3b1837b0266064ca7b421d829a046c00280090042122401a8207045e0074659845300d212cc41c420b944a294c3d68a50840f001400480210206071a0bec6650cda09a20a6c009000a00840078103043604b68b581c6823700140048021001e477c081c00902060014244803504c21b1408d41038206001400485cf001e0b348e9838b0912168c0a68c3700ba04b41438231154a10d42008407080a2d0434294f30cb605f41408287006a455c1a6805f08a505f605d817c80bb017411182391a6240f20fcc25f1b6e3dba0a6c00f001204b40028231029a0014166820a825b001400782cd0012040c8e99141025907562d1810b107105ee064922e825b001485685cf004204b421082cd23a6168c01a817b046e0a8c07a84b3069e20e2081c009001e040c0028cbd091200d4130811a829b1d4c10e4103800a003c16691d30b9e00240ea87130206167c0028207059a474c0a6822d000a0b348e991c704620904103865b071607e41f381ef02f9081e16680390cd1053600282cd1582081a081c005001e0b348e9859f029a001400782cd0012196c081820b848208c41f081f9a3421cbc10e4103800a003c16691d30012173c0ea8713004200d485685cf025a05ec259830f05461cb4081883882f70b34930403f891200d4130803f2222) (ReplayFast.packedGroup 6 0x2ac20d8ce080bf0fc406e405b800a0024324802b0192004c33080470cb6159c0208765285a016c19d80e880b700ac00486490192004c32d8661008250b400280470ace04143a9876526f6039c08180dd00b6110c05693f701c607a402f8311021d0106004864900560324009865b01d60014023866101e245a47e787a5046204849bd867f04c60a5402083331fe208a439483111b92125c028811b01720792078c00500121184324802b0192004c32d80eb008e19842b38127017a110c0784127800a0024324802b0192004c33080470cb6159c075865b0ab2118409391570c7e43f40ba80a5023604e4721879d19c1049e05c84430227079486940f78b46017466e8d191a3634742fe80f38f5a434a078d0bd219651d481a407b947228ec2fe8a3680bf017c03d80f1258a42e2078c5890afa430a064c2271c1d030e86090c90c5a3e8a009c005002645fa03fcd7f00fe38549628d9480ff03243664013800a4ca400285cf0b8e004c2468009005608941b584fb018601fa064c287050253dca2e853f2222132406480f681d3037403540e1808640ba06fc2f513f1036e19d840708061812009c0050586004a066c0b91446279c17d8a3880272b6400940ad804201bc06e81f7065e4fda039c021050e08c42f494f680df008403780730a7d00de5888f2f1e56523c7964013800a004c01b9427059e02fc3344037800a0b0c01b40ab8d2e1a6c85e4037800a4ca4009802b001200ec01b80ab0cd619a41fa800908ba04d2055c0050cd619a405d81fb015900de015800900260014335803b0b9e171c33480ab017600dc2b680ad815a02fe7f8920705c219d49988224815b00142e785c7001200ac0bb884b0a5a129427b80cc815745040568112806f00ac0048013000a19ac01d85cf0b8e19a401b80bb015602fc0f8845d0ab200ac00480050cd600ec2e785c70cd2314c1648675044a13d428a8357019b2e8c061cdb51c2251a470d40bf84d202b637e8ba304c902ae00280ab0cd5004e01b8009000a00ac00991570c7e0b3c33480b70d0e02fc0568127086502fe02e849f218102b60098037000a455c05b805d29160b3c09b80090156117468f8cdd0f463472055c0210469004e0029329002600dc00280ab0ab2001401080ad072a071a057cf2d02923bb2056c02b00120014010805f015a044a055c0050ab200ac0028009006e004c05d805f004202bc0fd933300ce071c8b580aa815f00dc0028021002602b42cf91c704d102b609680048027004c00280370042002405680af0dfa117407440af806e02b40098005001200ac28e91410b46017409880a8815b00142ac802b0012004c8a0803b08ba02b2009c0050ab2004a038c02127ee01c41ad92c28027002422e8012810f1cbc25686cc80270024002802b2282021c15280128153432479a93612071021e166865d047a023406d80f312ea0372009c0bb000a00248a0802b0026090404381fb238e04cc02f4087810e003c0548c4501e207c4180408787d207c4078805e802700ac00480050176040c01b91410b9e171c0108013010e07bc0f181fb03ea0d6c15e838f00e24fdc98b803104d6108c58580a902ae3bcc2be813281533cd44ee80cc810f00248a0802b00be167c078405fa1924b1479a404989560122009c021049a004c03881f503d20fa40614037800a00dc0048461010e017c8bf408da182434c59390ce810f0024002802b22ae509c31f82cf02ea468c05e834b034a146437d86fd01e2388a02fc0050b9e171c004803708c208640158649265202e402f86fd081a2e8c11282650cd219dc0438a39059a4b941238a37186e08142ff81db212d017e05c805f22d630dc04640378012118401b407b9e5e15f47954037806e103410a4037806e037a02fc0ad0077430486994691f4500de02f8005015200eca458009005602e405f81e300f6101c01b82a9059a038492b80cd1a4e036a01bc4070dfa12443328673015e00dc1b192c880f7017c002803b291602fc0fd80a9001200ac03d82a9059a0334055d1c7026501ee02f80050076522c05f81e3017202a4332807b22a6093c964835b05ce10ba03dc0bf03c602e42488005001200ac03d814f2592442c3378d2300d73cc496290c480bf02a4002803b29160024015864900d604a4206805f01560aa41668a3d1476288c3d180cc815714ec24886650ce602ac9d99199259104a603580df800a02a401d948b001200ac06f82a9059a02b406640df807619aa06dcf31218a432c92c909681ab425c0538b27062d03368648f3529563a9a061c59f238e036a054c00908c645ac002803b29160024015806b0186103405482a9059a45340ed85d4818701ac002803b0012086432480c306ce30dc36786b5007a0b348a9897501aa17cc51a8205140e09642f18a36818701ac002916b04321924046ca3d142228fc511871d0f220232054d16b03ce093c3598fcf0f0d01ae002803b29160c1a01dc009000a00ac230806b023602a48ab863f026e00ec0f780bd00ba0d2c6098132807700140548137059e19a4343863f0276008c0158009023601ac23080f10ce219cc20680df1f9e04a48e380cd018611dc01d4137a1fa168a078c0a502663f749a840a98056002408d806b08c203c419080a9026b02b46098264815b0a3451e40a9864203c4035800908c2)) (q (ReplayFast.packedGroup 6 0x4c6401580090076117400686490192004c00783a70e961d743ad86a1000a198402381cb01b600e4020803701cd00ee0068649005600240648013001e1ee43ae86a1000a124487d9421048619f42d8803b0042473c912842c80770024006864900560324009800f0f721a84248800504864fe41d3875b08c200ec03540418c9203241b1805b085a111403940398cc200e4020400f800a003435093190c9200ac00480c9002600343ae875b0d421ccc00286610396003c8ab863f02760124090805100b2017c01c8445009e0174114405f8c7e455c350849101661a0402e80a3045101762e386a1042e05fa01cc63f0072455a028cbfb00930014004800d0d42192401580c90026011c330875d0092014422e803680b3384470b86cb1c290146002800f0056002432480c900260034350875b039618fc09d8733217a432c36590c48073059405e400f800a4ca4004803902420014120800d0d42072c324802b0192004c330874b0eba1d6c081800f17f6010402d877f0fc619fc204806d00b207c405d40418172010201cc00908ba00ac00486490192004c399800d0eb6001435081cb0eba003c01c80470cc200dc024c02b001219240648013001a00143ae80470cc227bc9304039a17a432c79890c509d215c40b1850e801b192401580090192004c002800d0072455c31f83d5234500e601c8049000a0024324802b019201440094049800a4c64324802b001203240098039001a1d940028661008e196c06d842f06b60d8c930403781ba0cbc01b4039854a00e201dc0e51a4d00e60068649005600240648013000a00e4246803b00420124037828100ba017c7c2918b24120432037c049071900ee01580090072123432480c9002600341d3800508c202e401d8a3b009228d403789e706c6454c3d28fcf01ca053c3b1910f04ca53ec20b406f8c0e42f47cf82ff218901262e385cf0cb60db201cc649005600240648013000a003401c8021009202bc0158005001219240648013001a00e4024802100bf0f3c0e3405d8cce0b347c29257080e017433f40498056001400486490192004c00680390cb6036c081804906c6016c3a9842e8093192401580090192004c32d800d01b6040c330800500721174037882b00e100e61d38461017228ec0208a350092081401c91528093181c30990bc8083118432d80e700f604842214037841e4d52006c041006e1234324802b00120324009827f03820014011800d0c7e2bf40e3403780820704002932900121174324802b001203240098005001a010401b802100924ccc8b4868700fe288c51d805f018501fe324802b00120324009800d008200dc0248005004202bc0028649005600240648021266602ec3b1808d067e1af403f408d891a089427d80050c9200ac00480c90042197c3a987630d9a084c57d825480930014161804880bb465c35a86c10ed501260068666806f01040068649005600240648013000a4ca423080b9144600ec01b865f0092017c8b48a3a806f118405c8a23006e45a402e405f8f5e1e5c5198329147d017651d8a39079203ca020c00500be00349fc8649005600240648013008201463b280be80830014006805f0c7e04ec8ab8649005600240648013008245a43998137011a02a42308fcf00a24dec059805d014902a6002805f088a01748ab804100ce00ac00486490192004c399863f027600349fc808d026e0b3c8b480ad027e316a028c02300a202ba046d0c1219e1b2c864405f800a4ca400680a90c9200ac00480c900261d94020808d0cbe017a046c02b0012003400280a90c9203240098765017e199a02fc08d01aa017c055841b1452019c67040a9800a4ca405440ad80ce0292054c6490056002406480130082003400280a9004202b4057cff115c2071a056c649005600240648013015a0014020822f15f502b6324802b001203240098005008202a4010800d038d029668e8cdd0f2e0292054d16908c23f3c05c937b1476288c51f879721823acca3d8fa280bf45a42308fcf01724dec1e481128083001400691dd000a4ca4002800d0c9200ac00480c90026010432f838d0093118405c89e701be288a020c0052652001400693f900120e3401bc46101990036324802b0012032400980050b8e173c32d836d0c9200ac00480c90026196c002804701d6010400691690462048401b805f01d2455c31f804f00ce018c11480f700921494564405f806e002400681210c9200ac064801322d2010432d80eb0eca168c02e80f700ce472407180a8806f00240068121000a192401580c90026010432d8445006e017c3a8807300b63fc420684090cfd01ce6fe8d731b2900de01580090c92032400980050082111400687650ea6040c02d807320ca00da039c103062200da02dc07323a10036004864900560324009865b01d6001402386610b9e159c02d800d015e02b419f812b001a196c074c55901d102b601580090c92032400980050b9e198432d80470ace016c075800d015e4dec05680e9817607947538d731e6902be3b585a300ba1c9409780ae801b196c33087650b46017405780ab0019038e05d820a815f43048698699001902b6a12843c80b7002422e805a80bf173c1c3876a806f00dc0a280ae80b7016c00280090c9200ac06480130cc2011c32d85670082173c02f90d3212e) (q (ReplayFast.packedGroup 6 0x3ad40809072808b012c01c804501aa017c0228039013601ac93382d52686499c16a84851d02063404e406b9b7e012c035802926de4bc480b406b9d223a041578083031a029c16294e103622712022c03901360114274804b0ade142c39e80f1014d0116022803900be026c0358071a80a4d0a035c309014e5384933934f1ce5011601c804b00be026c0228e611f5a3dfc13a82af0b7e01c403585e70912012c7bf85bf09d20c240538173085215bc115850b06261ccc06140719efe398413a829302223ea43468c2680d7012c730947f1f31011602f809b008a01ac053803900e253840528e9125ea3f5a052c039260612142748e730bce12242b7818f296a19f2038d4e100e23a5c7eb40718bea01e408080a51d5101ae1848038808b14f4149811118ae309c34680451d71017e025809b007201c402f8fa5090a02c481d818d00d6039405394e11fee4d3c93340e581ce3e94159809d058248bc10882d517424a7c14f406b81ce012c7d280b12076063483985bf01ca2084035907281cf1a3441090d881cb40ec0538419104204445e5853519f102c605b882121b2039c04080a7056602c202fc0710096026c01c80e500be03dc05380f301ee029c00f80eb01fe0a2c7e1821108420d3a075c0f7014e1a340758575031a53840d885a1179103fe07b80a7207e15d4a70913b1ff503de0418821207e03a634685b72a51017e07280f701e6208407280f70222315c074868d00be405ca70818d03622f2a02fc68d00bd03de053873d0566020c80b88210b7e40fc346865880e3012c01c80711f4a491485c40b18d1a02c2073c0e721b101c604d803900e2039407085750106029ca70913b1fd5039e346808c80e300e4025809b01ce01c2079cf6f0aea03c6a70913b1eb903ae93394e105aa4dcc060407189d249147b7906f02b6050c03840e98222315c0e7903f058a5384157818d03622e7a073c0390136039605b84e90ade1434285813b0e7a35f470e409b81be026c01c804b24a63b6c071d2451e55026e04d80df80721a4c56640dd8ade1a341f69295014e34bc4f8409b8136208404d80dd0222315c06f8f3b1e221a3404680bf00ce349206fc0dd00a2449a06ec09b1042012c9298f3b0d1a16dc79b9529014e34bc90182d517e503569ed8f6e8137035401c804b24a6393476d8029090a3f9c04d40d581aa1ffa06dd2531e75035602592531c9a4a1476d40cd85660722064c31520e500662ce875f0031030ea728680817f16e422540b9a84a07e40d88ba08167419c9228f7e815f42f49228fa8815b054c60040ab822a02a6a1580a6814b130c24084e90ade52142a185450c8e19143b983ff06ee20d442b8e61105a00b488a82d707b9028e2618f9880ff130c833407b85520acc5c880a680e3029ca708f5c80a30abc15a8f10807300e402880ad00e200e4028869300fe028c0528023009601ec054827d24f612648ac802708f217741088e7d003902a6a2b8e64814b02a4057407180a2029401c80ab08d601c405b8693011a020418b82b301630b0450040ab8072014403f80ac814b00e402880ab014902b687b804b28d23ee2055c03900a202ac05640af82220a4c2db8c26815b413402594571ee502aea7e8050815309f413b8e94814b43dc34c9227209d028e349804b273a3eda03fc051007201fa046cc572a5d01fe9298f4928ae0162039c0b700b7116c704403980a200e40258fb900b651ec764403980a201cc01c807f009601ec2208175091248ac3189088810f48ac7c1407f80a2012c3499253273a3b7a039c05100e2012c039805080f7048c349939d1f3901ce349952500dd01c6876804b21563ee2037d39d1f5d016e0918821219901660258ede8073012c01c80591f7220847648029209e4a8c76440598072012c028869300b2208405e8e85021203fc4d0405980a200e40258821017a1a4c08480fd134100e602580510086048c86680390d264e8a028d0e100a2016402d806f02ea2dbc23581011d6d01be0258fa721c23ce403d82b5104242ec88a82d51c2641d49018d69062d016e0258fa700f601bc0258fa7104242ec039805900de007c870942b062e16fc1d1405980963e9c87090d700b2016c038807ba6763ada038cfa7104242ec0388073a90e41d2038d0d7016e007c1579233062e1cf4a9e846d0a2204ec700405ba1ae016486b903d21c2161c9ec8ff929c2561418b4059a1c2421479c4051a1be01440258fa700de4a1475b846b00963e9c87090df0b6e1a3481e92851d6e007c02c83170566106402d9075022209dc67c8c2706c64074405405b8582499c915924700b6024202cd42700b101be87092531e71016ea1284a700b63fe2036c4890c6101ae088805f855e0b14638405d857e280202dc1891741014602890d680b3012c87090df0b6e1a3483a8111055e296463882c50175014687090df0b6e1a34a9480a700a24234697837125363fe2028d0e121be16dc346907502220abc89f8c71058a3ce2027c14115dd01261458bb9261d003e4ef80490946003a024ca2905de282a023c5872b7501061868086807b450401e403b9b4602c201cc47b0c0500260048df0806f008c376402b83f609c2009c25d04190036145802127ee14fc88880bb0341001600282c30019003e1788a04801b001400485cb26210026002800d0d42) (ReplayFast.packedGroup 6 0x4dbc75d400b801e0f14025800b1ffa3eac820818d0119002e007816f001648ac00b400b809636fc0054017a0f2012c007816f1f5641040c6801f012a0b140b780a70832054c18a801718fa14d418f8b30802f05bca6f8aeb15de0e0c3f7400f80963eac820818d090a3cf4a008ffd002e41e40078fab0506027200bd13f1e7900460258003008a00e400881751f56005c9159078802f11ac04d401180963eac79e80111ffa44fc83c91270562337c9a7920280233cf48938d7305524f1c66f400f9ae6029a001c04b008a00e400c80031b7e003c7308f6f00d603ec00581b103f23d744ca813d005205e44d2400ba9da002a007c019000636fc0228039001e455401c80190006005c00882b51c9a4bd477740178072011400c80030096005c6df803118fa013c0b8810701fa264c0a88024809f012c63e8dbf002e029c29a841901fa041c4cc4031802e063407e93ce8053029c95484191395005e99d8e80801f012c6df8017001606c40fc802927c6029c20c89cb255203f44ca400ba71a05bc005809320b61dc463e800f06820a3c9f1853501bd00a6a918e80802f014400b8011802200c4a0092f300523932018d1271ddd005e028804b1b7e005c0c6803123ce003c07693be801f06dc7e494e9001d00c605382d3083227dc29a89c4802f0144008d1271e01000e00c804b008a00e400190431f5a063400b801100f6509c05384330a2e53b40184011802e00e402580450032000c7d690431e7e50040088ffe802f00e402580450032000c7d69043031a41ec15792531e7e007ca1580a70866145c00b803183623ffc2ec804e802f007c01c8fad2086063402284f902de509405384330a2e054c0188aee8007000c025805d03f23d7400b801f015e3dba02ec04b00063dbc02e801f02de01fc9158f7e80ff16fc055405d8006005e0258edb23863dba001c04b002e007c03d8003284e029ca7681b103f2017491582c101721a3406184191736027c88280fd15090176a1380a7015201fc02e40a98182099c070408385163f0a001c01700f6007c025800303f202c405488210222315c04140a9802e007c001804b03f202c40d880a901661a3406188210222315c7fd814115e9030e410903e81672bdc061814101663f5a061d017016716fc5e58821022102c6052805d015f50ac046c0a700ff050491d405da48a3faa001c0170006007ca12804b09f205bc018d1ed03ba321a001c0311042005c0b787710e5a012c03d80a500ba063424280b316aa027400182f12a1901760c6877101962bdc5e2807f0b7e2f2c0a980a70ebe52bc84d40318096044462b935f08ba02bc3468d24802f12140258dd3011a00440d881f9019a275414589c305e20272008c04b1ba6005c09d802102e2029c1598031051606440c6841901c6084400881dd18fa07640db800f881e003a008c28b13aa270c4e582f1013e44144e3930f0536004484f4031814e04ec6e980d5006a06440c68419245e047c10889cb24de06e200bc017036207e406680c313aa0a2c4e182f7057e271200bc017056634bc0534017802e00c406380b100b9031e0538535018e029c4dd8a292a6210647804031a3ce029c01880c78d1a35a479d40319376036c4ea4017802e31f4a33930f002200c49be4017851600843b894dd0022005c063930f02160e841b2824d01bf0a6c00740d581aa11743468a38811b374c025808d01d6037c06640eb827601446e9804b02e2029c16980e31e020aec80b40e3831a10644e289f718fa0762052d24501c1023604680a501bf20849228f2b1fd6500407040a5811a208404680511ba6012c05285bf01be038c072c299277d038e1698a130a6a28044ff862f2115037e8f382d31352271406dd531031a3c02046cdd30222315c04689b90d1a40fc0a88f3a817305bc0fc81b123ea02e206ad03f2aae42f2066c1b103f2275434682b7207d030e0d881f914962692052d0172aae419a041c16f036207e41db89d280bf1a3406640198032012c02f8ebd26763eb202fc0190096011402f8e6102023dfca84806b8096020a02fc045003200e499d924500da3aa2012d33b1c990066022846b0032494c79f401980320114235804b0072494c76d882108d6038a00dc11105a631c200cc05f008a11ac052806b08d6494c79d801b17a2006437084210e2d006e23585b71b2e366401a859d014e0acc6ff8733245e08442448025249e1cb422c84930bba19e430582a70e064b6c00d816b24da476a052c46b00a20294058c68d224e3cea052cc57022211ac0288c7105a62f4400c91271e763c442ed80be80bf0114235804b00be020e9298eda80bf0114235805f00d71a3406d405f808a1674235803908ba346c9298f2b07e64e22022c0450072017c9ea90da80bf00e49ea804b008a00e47d5848500be41040c6808300d6501404e40838072012c0228fab00be41e4041809ba6063aea041c04b1f5641042ba9245217e1684410907921ca04442dd82771832293c0338d1680d74104a618f3c80bf00e402580451f56121402f806b01063aec0148252810713a405b856f25ae04ec28640718b7609dc115850b07621432035d07900d63aec02593031f5501ae0258fab016e007c91980a702963ff40b384da80bf00e402286331e79011606f804500be012c01c8eb5013601ac0388fa480d7)))) (q (q (ReplayFast.packedGroup 6 0x1b042e8803680370aac15990788027007401d8edb1e6e001c0098789007e20847958585248a3ce4136801a807f0014353403da5360dc484640138026001c01e86a31e7d00f6009803d007e0ad47949568807f00f40098f292542494c86d403d800e004c00286a300660c1200ec0050095004e00e803b1e763cfc00380211e6e36640448687000a3cf42db9529014e084406e92030842004c79c8673033a03d4047401d8076007402880051e79007601d8f3b1e2209dc2dd822b0626446410480070d0e183c38182450c1a177479b8d991e7e06ec0028f3d0222524401885b30e66029c21484b31a1233ac60a86f108ba0dcc03080572342332c020801c8077001492995688067014415690788063315ca944007800a001a016c47f08fa3b7a014cf7d1f36450c7c5402585520acc157942d1ef500569198f8e80272f9c9014007800e54ac00a4007800e007c05b9233000e11ac00990db002a1e24053876d0836058439c84b30b0a2da46a081f319d9004e00380b70026007c9194013800e02dc00a869108d61e24053876d2a25001e0038f3d1ae6029c89382ad0a1241e2003c0070052004c00a8691056a012c0128177005a00c469782bf24be2c82018c177009636ec6dc82b50d223dfc2df82bb29b60514234846d09f24e541bf91e7072e19649368fa7030e2f9c41085790a8e109c088879119f100b67cc8077028a4e548f38d2f1f4e061c7bf80a30af2567424094910f161522012cfa5006612cc0af816916cd004e00380310051001e00a800724a600940bb869100263c4401082bf04220884795922f1a5e32cc01680830516291c966824d08e607dc57d852c805b1e241768f3b007a1a241df8d448027086400988211e5649142e240258d221e2479b84b30b0a34f42cf93951e6e006e89d8eee80273c44348878905da3cec0888689229602fa003c0150d221e24053841b05661cdc00d80251bfe3cec01f8f39008a3bbc0628147007601e40168a772922130400386590caa0ed49eb85bd00250116410816b033253740d384f90b3242dc7ca87291a5a158a01fc6911bfe3cec922803b90423caa012c7890eda3cdc67e85851a9646941d28b8a8037029c15980cf014e0054348873708360acc00d878902d605740128b8b16a207d4a2a81fb14f62dec26f8b88803700543c4801a80673e947ae925f0e6a00fa014c04b1db5006e3b683a500362972012c15d1452280452e89bb02d644d200dc6c91715005600d846b002a00949b5802900663ed42c1913b15323d9a019c015003600a405b803b08d611fc855947921e900a600d80b7007600942cd801b016e007c02680292b2e00d4243845b259a115413080328053006c022846b096600949b5801b0b362a6423580150052018e0918f9a805300a42c1869322763d92026c045003611ac012859b016e00549b5804d009f1a643498fbc809b12cc0148fb31f6216dc6a1811101020b047c782b318c10116012859b003602dc00f80452b2e00d42438261009e018a019c04d0065018e00a801b08d612cc05b90ab148a1a6434990f0808b005400d846b004a02dc9b584b3024629143498063218d006e0028015004a4dac022812300d63ccc771801b273901ae8938b11056205149ca8cde808b0054012936b0d260114929939d1dc901160128015008a494c349936b00920174a0884411daa1d646f381ae80bb048c9ce8ed880934e7476e4045802a00940228049258a3d4a024c50709664dac2cd805d0092006c014405d8b3601742148583254246fc17c8ce880c7048c8558fa080bb52a466f4045802a00949b58045210a42ac7724049824642ac76c4045804a166c00a86930a0e12cc014c5831a79006e34c94fe802b006c05b803b0036005405b801f246611ac86e90e9014e1db40148a6f1ffd00a623590dd02ce12ccadf4015803602dc00f9233004a166c00d846b016e007c05384b30052436c1598015008a039c03992cd019248e465a404588d64dac7d280b7153242e47fb8483005a03140a38a771d3a034c06b84bd1a0e03e418980c9107218ac0244015a1b6436434685b718c200546a140298b3602dc00f80292b2e00d424382610eb20114027c45b259a00cc983804d8f02109431087e2808b029c01cc03905661cf45378ffb0d1a37fa01cca6f1ff900a623584b31532293405380290e6600e42cd8a9926d629bc7ae8a7721221442014c0a7005200e65378fea8053029c2cd936b005229bc7fe95bf03d64ab2014c0a714de3ff47ae873d1a8256f456d401b800a00940148f3f003600e47ac8759281e3bba01cc75913e1006e3ac8eef003610a495687330ebe00fc79b401b9e7a00e44108f3b0d1a1d6405382b3008a06bc65985b7245e006a022c0a71e7a3cdc0c1873d16ce451c5c5403f89de144201cd36b1db63cac241859b0efa0782014c025005205741b080a6805300a412490e8805300942cd848d073e1df401480391c62436c40e81af0336011489f803f20f1011640e818726d63eac9c490be807300e4012403f833a0084a7b803f089219f201cc2b50eb2033a018c2b529ad00a60128759210a4f047fe4025800a000a00cd4f7007d005e07291e68023080c1008437009a44440319218801f048c58f90d08017048c2208f7c8007000c9ea80388007011401c80030022002c820804b1f56) (q (ReplayFast.packedGroup 6 0xdc7db80330246006c8654037809600340169457006e06a47d740378246006c7ce402d8032001c7b99457209900360088acd00220064003801f009600b40e7904d1f6e048c15790cb001a00ce3f890ea801b3edc826942b26be0c5c0d8900918560504006402d8022012c019806f005a11047c1402d8fe200b2019c019005a007ca2b942b0096134c7c1402d8032001c220901a80170ae40b0800a802700cc0258029005a00dc345801309423b8201bc577092900ce0258029005a330c7a4402fa84e0b041089267284a02d2014c033005e00640038028806700cc0e0802f009600644108123176e3e6a019c02f006300640038821008500be0e0804b29fa549400c8007208e515c7b8402b97b6019c62e402990421372013c7352a3100960b7852c804305cc9f8401ba84e1224112821105824d7c12d4019804e006c010847f0032001458f8ecc80370084a088019000a0094764801b00123b44010847f00e900960e080250041009e349939d00410096a088021003200148558ec280430064002804b1cce1a4c0108acd1cc900860028019009600840e08e628043001402580192a4a399a00cd47b000a00846df804b004e009400484650212336c00c4025800a012c0108dbf004e169408483b900310086002804b00420094013802902ea1104349849908fa021a014d25327aa0162013c1c1004b0094002804b004e10ea012c0050096048c24680210d26009c7cd80250bce48349008fb4804b00947d84027aa4a0082012c46524f616dc13e8027264e1832010c005001f012c00793d51f71006e343869b0005003e002800f03820492007c04b0246003c00d948f1f71006e8df804b0d0e1a6c0278fc10bce425200cd3d51ee5004e2bb8f4880231a1c3478002801f00147d0400d98ae04440068af50116274a006c11118ae2e7a005c73d0b7e1444236865680131e243518002800f007400680130012002c410800708d60102005c00b0026001c01f801100260024006800b001e11ac0038029245e00fc34380190eb20fda00ccacd1dbd003e006801308d6001c0048687000a0464091800f19863cc200ac4f1031e0262004c009001a004c2358edb001a004c235882100290026009800d0016001c01f801b08d6001c01f8011000a3cf405382b31e7616dc34386531bfe11a43998007007e00642358f3b1db600840d7881d0892061caa68008804300442ce8019091248bc01a846b014e08446cc802101121a1c79c80390e5a11642ee866d0c1a182c13987030fbe109421591db00aa4b7c0ee92c10055004610880210112480c21082bf0ce6004200dc46b1e563b6c2358a77097a06bc279400d803a002c108800d02460084009800701120014012802f2406108415f8673002200fc410801a805f001489382b1056a337a008c2dd05c205dc2ce875f08521f7c1f486fb0dc60d4c00840258052003200cd22f006a022494380ef0032066c3964019806a12241308021003100360058013004a11ac00391271e520a2c108802101120aa415882b51aba094493080a71c660b8416e862706360032012c007007e022489380050b3a084401082a905620ad46ae80a71c660b8416e8177084210a488883530401002e9b3800a802b3cac92294811e71002e003801308d60014343801500162084012802f224e0ab41d59469039d00be77194691e9d00969298441273a3b52005c01502460014003868700164e747d0400b800e1a1c9ce800a802b004c00a8007104201b401f4015802611ac0028015005e11ac0128edb1e563bbca40807c804b11ac0028025224d00be0bb84f9272a0dfc1cb82d5005e3eac88a90be805f494c76d84f31e55009602880331e790056003801308d6001434380a705a608ec01280150d46449c79f8a1b1e21009600291271e79005622e8111224e2b3c62e4013802600bc01d80b726c5004e01d80b7003e4474022803b004a00d405b801f0026001c00a845b00b64b34a0b82730c3a12cc9838457090e1cb4700809100a607b41548209089a0494a868f80802b001c01d8013008a02dc00f8687246600dc00a80311f7a337c7c382ab0b0650642338070806300c47bd94db08d25062022c0290025009601d80b7003e4474009802500c600a69f68006804b001c343803b016e009404081192832004a012c03b016e007c00980070d0e00940918fa1246600a2012c013008a001a00ac03b016e007c09285ef1f623e04012827704560c5400a403ba6ce013400980070d0e0124003804d002600149f6803a809b004c0038687237d0116343862c80831a1c02e403ba4a6049200dd2531f41004e00980b7003e447400980b7003e006c01d80412466001c86d80130d0e029c39b82b3292241cc14580448083004c05b801f246600ec3c48013016e029c3b6873924f900ee00980b700820204053803b21ba43a43b684b314de56fc0b38ffe808b12cc8ee9247058217341f58c628083004c05b801f000e1a1c01d90dd21d241ec15792331b3e029a01dc01b0d46001a01cc4930e5a4ad200dc013016e007c919801b006f491c93392d70812059c01b8cc68037004c00f80b72466029c00d803921b641cc86c8c5704ee032411540398026007c05b9233014e001c01f803b0eb200e201dc0070d0e029c00d803b006241e201dc0a71b3e11d487040378d66) (ReplayFast.packedGroup 6 0x40194019800200c200bc00100590056000801880270004009401180020042007c001001d0036000800d00260054962802c802b00040038039001a004c00a83c7013d00560008007001a004c01c801517d201ba00ac001000e003405d8013000205c401c80fd02a2264c90b810b28720d7c1b489b1134e107c177800f13561d7ca72400d8002007c006802d28560004003800d005a005400b806f0072000401880fd0155005e000800d005a007c0538001000e00e400a8141006203f418a80c501a100560008017051600340169427013e001c01c8005104200440148015270e5474007806f00aa00da00bc001001a00b4a13809f000e00e407e84190066001400882b30d1a509c01182c115460f2c628400d8002001c01c8017013e538400640178002001c01c8005016a004200ac73705661a448ee85b50cb100369ec806e8017000400e801880030014000801726760252000d33b0002001c00680150082006c0e0809f0016013200dc001000e0054020800d003605cc15780070a660b1405681c1009a12cc0a48b1a802b0004006801b002a001c0e0804d013e12cc0108a6f00c100860b387590eda56fa00ac01b00420002001c6870d22000a006d33b0056009403c801700ee0114006804d00c21214274856f031e11bc32286470a8a151c14282db097212fc959873b07fa0052015c001003600940038077009a0c240594025803600042358077004a49140294025800211ac03b935f00c200040ba84f1031e031408b811d028e0dc404f82c5283d006e99d80010036001c92980948037026c00bc0070003005c000801b00e200140458025007e16fc15786af00e600bc90085dd0bce4f5c07040258002028c012926705aa000400b8821222a038200bc001000a022c02c868d004a006c03885b7250a012400f9529013e0b14048802b007e044400b402ba9c203049ee92468037070499d801b0002012403d80591042029200dd33b004a0004024807b014a007ca15809f003612ec01f4025804a00049854025813200060028000802f0abc13b802a8003025c00080170966031a00bc0010212025c05e80fd270e266c00b848908bd005e95283d100c1000600b8025000217d401a808701864e1c047803b00d900d625988210bea03f49c380350076019c02e858702aa41bc023911503a611b417994da807713fc01d8a9f016500ee246856d0b0e34ec0274035805e16840408ad51a0e01945214001804a005c01a80fd010e161c0aa80c320de153c91b84e3011e119c273808d000212f4246933d010900d62598035091a03f49c3803b00ce161c0aa8d83015e41bc0e68063097a139c99e403b891a03f427f803b0106161c0aa8d83015e07341378056807716dc34694e1013e54a402f9265280a00ea01ac5a100b61a342db938700d2122401a804300a201aa034c45d0172161c6834043891200d4021405b8106030c02d40438b6e1a34028807f29c2161cac08316804b010c4108017003e070401240558b2e06f46234025802e00bc2d2802501524e1c9c4805c804b05bca128025188e1b9c8dd8eeb096d010e00b8043270e0704047806d248a13e48d080928087070400f938700d20154922805b00d605bc1d6922b0976010a02ac05500ba15eca128a9f017d01a69c38489006a01a41e8807480d312249c385b70d1a01449af806a80a303f42bd818d090a138c0e8809d097a0bbc9d04017a386005c028848d0112161c0aa83f90a19014604493db00f9005e0e0801700a24a943918151013501468e1933b1ca1005e04b80bb00a2005c05480970362208401a80fd132a27345fe9437077e4a1c05b89d300d24e1c4e1860700e9014606492452386014200bc0170193470c03e4017812e1c8c0a98017013d013e0418821009d031e05e81091339030e0aa87228153062405440bf858a027a040c5930b0e020205cc04f2aae01fa05bc9a30302275a05ac5872b09011e0aa80fd0b0e546406c87350e7a06d402340b3a9c2027a058c16d013d02be2c3951a805f00140044015890a0052011c023005d02b603b939500c102ae0b781bb013e02bc0568153062a10640558b30815b05bc04f80ad015f0c9c37486ef29cd02aea7594388153063403540a7a856027a051d33b009100360068d74813f0034053409b801a393204cc00d1e0102560068eba8127003485f408f801a4382046c00d21d1022e00690408113003479b4087801a436a041c00d21b1020600690dc80ff003486b407d801a3ce203dc00d207901de0068eb680eb00347fd4073801a410a038c00d207501be0068f5c80db00347fe406b801a3fe2033c00d1fed018e0068ffe80c30034739405d801a3faa02dc00d21bd0166006903e80af00348734055801a42ea029c00d1d5101460068f2a809f003485c404d801a3ad2024c00d1d0101160068d788087003483a4041801a3a4201fc00d202d00ee0069072807300347b74037801a3e9a019c00d1f5100c60068f7e805b00347d24029801a3e6200cc00d1cc1004e0068eda802300347d5400f9f5a0036002800d001e2edc00c8007001a010c0258f7728d22084829400da4a6004c014801100320034018812300961274ab6402589f20092009c00d00322084014800d08fe006400380430246002416593e6801b00a40098011159a0034008804b005a))) (q (ReplayFast.packedGroup 3 0x440068019052604441578c6e8017002c01280008017002c01040258142005200fc0050022027c00f80b50041007e003809f003a003c0028011001203a400d401d803a0084003801f000a0b6c008401d8b1a00140138010802b003400a4007800e007400a802500560284000402b803a00943ac800f0b0a0074012800500224e54ac0809e804b00740124029800a494c00840258382005a011c0210046470c00940238046054c09e809f29c20002011c00d27060052005c005009600140aa8507001a004400580fb096604248e1858714e6004c9ef80b0800719240014001800201ba010c0010071007e00080368037) (q (ReplayFast.packedGroup 1 0x64002801102020052000c0010052004a000c00b000e007c00e800f000a004400a80090006006c13e94e1058a00042db91590bba183c381803d0036) (ReplayFast.packedGroup 0 0xa012c01180290026000400b81752456)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38087 : (runProg 6 (evenMask 217) (s38087,get4 s38087 0) p38087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h34 h36 h38 h44 h74 h85 h88 h98 h102 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s38087 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,Z7383,(R u1 Z9 1)⟩,⟨Z826,(R Z4809 u8 8),Z826,Z826⟩,⟨(R u91 Z1580 91),(R Z5374 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2656,(R Z6502 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R Z4048 u8 8),Z7554,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1018,Z4920,Z1018,Z1018⟩,⟨(R u37 Z1969 37),Z5516,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u119 (R Z2855 u117 117) 119),(R Z6785 u104 104),(R u119 (R Z2855 u117 117) 119),(R u119 (R Z2855 u117 117) 119)⟩⟩,⟨⟨(R u44 Z583 44),Z4412,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u152 152),Z5076,(R (R u24 (R Z1225 u8 8) 24) u152 152),(R (R u24 (R Z1225 u8 8) 24) u152 152)⟩,⟨(R u101 Z2320 101),Z5750,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6938 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z721,Z4700,Z721,Z721⟩,⟨(R u85 Z1482 85),Z5177,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2445,Z6016,Z2445,Z2445⟩,⟨Z3247,Z7089,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,Z7410,(R u65 Z64 65)⟩,⟨Z898,(R Z4847 u8 8),Z898,Z898⟩,⟨Z1629,Z5401,Z1629,Z1629⟩,⟨Z2682,Z6598,Z2682,Z2682⟩⟩,⟨⟨Z331,Z4140,(R Z7708 u104 104),Z331⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z4960,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z5600,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨(R u119 Z2887 119),Z6834,(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨Z647,Z4488,Z647,Z647⟩,⟨Z1355,Z5098,Z1355,Z1355⟩,⟨Z2367,(R Z5773 u36 36),Z2367,Z2367⟩,⟨(R u57 Z3118 57),Z6986,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z759,(R Z4747 u8 8),Z759,Z759⟩,⟨Z1511,Z5218,Z1511,Z1511⟩,⟨(R (R Z2483 u104 104) u108 108),Z6086,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3276,Z7142,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R Z7465 u104 104),Z139⟩,⟨Z924,(R (R Z4868 u8 8) u42 42),Z924,Z924⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z5437,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2698,Z6692,Z2698,Z2698⟩⟩,⟨⟨Z406,Z4244,(R Z7775 u104 104),Z406⟩,⟨(R u85 Z1127 85),Z4999,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2172 44),(R Z5665 u36 36),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2939 121),Z6870,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z674,(R Z4564 u36 36),Z674,Z674⟩,⟨(R u91 Z1390 91),(R Z5129 u42 42),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,(R Z5800 u42 42),Z2401,Z2401⟩,⟨Z3180,Z7022,Z3180,Z3180⟩⟩,⟨⟨Z781,(R Z4767 u8 8),Z781,Z781⟩,⟨Z1532,(R Z5276 u36 36),Z1532,Z1532⟩,⟨Z2563,Z6158,Z2563,Z2563⟩,⟨Z3298,Z7171,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z183,(R Z3984 u8 8),Z7518,Z183⟩,⟨(R u91 Z964 91),(R Z4901 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5477 u42 42),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2797,(R Z6740 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z529 27),Z4324,(R Z7809 u104 104),(R u27 Z529 27)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5034,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R Z5713 u36 36),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2975 121),Z6897,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4636,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1424 91),(R Z5156 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,Z5871,Z2429,Z2429⟩,⟨Z3201,Z7063,Z3201,Z3201⟩⟩,⟨⟨Z810,(R Z4786 u8 8),Z810,Z810⟩,⟨Z1548,Z5341,Z1548,Z1548⟩,⟨Z2618,(R Z6320 u104 104),Z2618,Z2618⟩,⟨Z3314,Z7319,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,Z7388,(R u65 Z19 65)⟩,⟨Z830,(R Z4819 u8 8),Z830,Z830⟩,⟨(R u91 Z1590 91),(R Z5378 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2665,Z6516,Z2665,Z2665⟩⟩,⟨⟨Z285,Z4076,Z7560,Z285⟩,⟨Z1030,Z4925,Z1030,Z1030⟩,⟨(R u119 (R u101 Z1996 101) 119),(R Z5543 u36 36),(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨Z2870,Z6790,Z2870,Z2870⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4432 u36 36),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5082,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2345,(R (R Z5755 u36 36) u42 42),Z2345,Z2345⟩,⟨(R u44 Z3072 44),Z6943,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z726,Z4716,Z726,Z726⟩,⟨Z1496,Z5187,Z1496,Z1496⟩,⟨Z2449,Z6038,Z2449,Z2449⟩,⟨Z3264,Z7094,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3784,Z7439,(R u1 Z89 1)⟩,⟨(R (R Z908 u2 2) u146 146),(R Z4855 u8 8),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨Z1648,Z5405,Z1648,Z1648⟩,⟨Z2686,(R Z6610 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R Z348 u69 69),Z4160,Z7719,(R Z348 u69 69)⟩,⟨Z1095,Z4979,Z1095,Z1095⟩,⟨(R u121 Z2102 121),Z5607,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2915 57),(R Z6848 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z654,(R Z4516 u36 36),Z654,Z654⟩,⟨(R u27 Z1377 27),Z5107,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2376 u102 102),(R Z5777 u36 36),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3138 121),Z6991,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z765,(R Z4753 u8 8),Z765,Z765⟩,⟨Z1515,Z5239,Z1515,Z1515⟩,⟨(R u57 Z2490 57),Z6098,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3280,(R Z7148 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z3874,Z7476,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z928,(R (R Z4874 u8 8) u42 42),Z928,Z928⟩,⟨Z1799,Z5452,Z1799,Z1799⟩,⟨Z2753,Z6717,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),Z4272,Z7786,(R u65 Z447 65)⟩,⟨(R u85 Z1131 85),(R Z5013 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2209,(R Z5671 u36 36),Z2209,Z2209⟩,⟨(R u121 Z2943 121),Z6875,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4580 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨(R Z2407 u175 175),Z5847,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨Z3184,Z7027,Z3184,Z3184⟩⟩,⟨⟨Z793,(R Z4771 u8 8),Z793,Z793⟩,⟨Z1536,Z5294,Z1536,Z1536⟩,⟨Z2578,Z6250,Z2578,Z2578⟩,⟨Z3302,(R Z7299 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z187,(R Z4000 u8 8),Z7533,Z187⟩,⟨(R u91 Z977 91),Z4905,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z5491,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2803 u102 102) u117 117),Z6747,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z546 91),Z4344,(R Z7816 u104 104),(R u91 Z546 91)⟩,⟨(R u24 Z1202 24),Z5048,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u37 Z2278 37),(R Z5718 u42 42),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),Z6918,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z700,Z4652,Z700,Z700⟩,⟨(R u91 Z1428 91),(R Z5163 u42 42),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,Z5966,Z2433,Z2433⟩,⟨Z3206,Z7068,Z3206,Z3206⟩⟩,⟨⟨Z814,(R Z4792 u8 8),Z814,Z814⟩,⟨Z1552,Z5349,Z1552,Z1552⟩,⟨(R u119 Z2627 119),Z6348,(R u119 Z2627 119),(R u119 Z2627 119)⟩,⟨Z3341,Z7349,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7396,(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z4828 u8 8) u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1597 91),(R Z5382 u42 42),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2674,(R Z6572 u104 104),Z2674,Z2674⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4092,(R Z7697 u104 104),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1037 u88 88),Z4932,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u119 (R u101 Z2000 101) 119),Z5567,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨(R u24 Z2874 24),(R Z6798 u104 104),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4448,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5086,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),(R Z5761 u36 36),(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R Z3099 u108 108),(R Z6951 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z747,Z4732,Z747,Z747⟩,⟨Z1503,(R Z5199 u42 42),Z1503,Z1503⟩,⟨(R u44 Z2453 44),Z6058,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3268,Z7123,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,Z7455,(R u65 Z116 65)⟩,⟨Z913,(R (R (R Z4859 u8 8) u36 36) u42 42),Z913,Z913⟩,⟨Z1655,Z5413,Z1655,Z1655⟩,⟨Z2690,(R Z6618 u104 104),Z2690,Z2690⟩⟩,⟨⟨Z380,Z4180,Z7726,Z380⟩,⟨(R u24 Z1109 24),Z4986,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5616 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),Z6853,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4532,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1381 91),Z5116,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2381 u102 102),(R Z5783 u36 36),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3155 u117 117),Z7005,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z772,(R Z4757 u8 8),Z772,Z772⟩,⟨Z1519,Z5245,Z1519,Z1519⟩,⟨(R u121 Z2529 121),Z6114,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3284,Z7159,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z174,Z3880,Z7482,Z174⟩,⟨Z932,(R Z4885 u8 8),Z932,Z932⟩,⟨Z1812,Z5460,Z1812,Z1812⟩,⟨Z2771,Z6726,Z2771,Z2771⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),Z4288,Z7791,(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨Z1141,(R Z5020 u36 36),Z1141,Z1141⟩,⟨(R Z2219 u108 108),Z5687,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),Z6882,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4596 u42 42),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1399 27),Z5144,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,Z5851,Z2415,Z2415⟩,⟨Z3192,Z7033,Z3192,Z3192⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R Z4777 u8 8),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨Z1540,Z5307,Z1540,Z1540⟩,⟨(R Z2588 u98 98),Z6274,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3306,Z7304,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z191,(R (R Z4016 u8 8) u42 42),Z7538,Z191⟩,⟨Z985,Z4910,Z985,Z985⟩,⟨(R u101 Z1894 101),Z5495,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u119 Z2840 119),Z6770,(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨(R u91 Z555 91),Z4364,Z7837,(R u91 Z555 91)⟩,⟨(R u24 Z1208 24),Z5065,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u37 Z2291 37),Z5734,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2998,Z6926,Z2998,Z2998⟩⟩,⟨⟨Z707,Z4668,Z707,Z707⟩,⟨Z1447,Z5169,Z1447,Z1447⟩,⟨Z2437,Z5986,Z2437,Z2437⟩,⟨Z3210,Z7076,Z3210,Z3210⟩⟩,⟨⟨Z818,(R Z4799 u8 8),Z818,Z818⟩,⟨(R u27 Z1559 27),Z5358,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u119 Z2639 119),Z6386,(R u119 Z2639 119),(R u119 Z2639 119)⟩,⟨Z3483,Z7366,Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,Z7405,(R u65 Z32 65)⟩,⟨Z883,(R (R Z4839 u8 8) u36 36),Z883,Z883⟩,⟨(R u24 Z1620 24),Z5397,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2678,Z6586,Z2678,Z2678⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),Z4112,Z7702,(R (R Z322 u8 8) u135 135)⟩,⟨(R u85 Z1069 85),Z4946,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z5591,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u24 Z2878 24),Z6805,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z642 u141 141),Z4468,(R Z642 u141 141),(R Z642 u141 141)⟩,⟨Z1329,(R Z5092 u36 36),Z1329,Z1329⟩,⟨Z2359,(R Z5769 u36 36),Z2359,Z2359⟩,⟨(R Z3103 u108 108),Z6956,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z754,(R Z4740 u8 8),Z754,Z754⟩,⟨Z1507,Z5205,Z1507,Z1507⟩,⟨Z2465,(R Z6072 u104 104),Z2465,Z2465⟩,⟨Z3272,(R Z7137 u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,Z7460,(R u65 Z126 65)⟩,⟨Z920,(R (R Z4864 u8 8) u36 36),Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5431,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2694,Z6660,Z2694,Z2694⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4212,(R Z7770 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1113,Z4994,Z1113,Z1113⟩,⟨(R (R Z2168 u74 74) u98 98),Z5640,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2934 121),(R Z6859 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4548,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1385 91),Z5120,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,(R Z5790 u42 42),Z2389,Z2389⟩,⟨Z3174,(R Z7011 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z776,(R Z4762 u8 8),Z776,Z776⟩,⟨Z1528,(R Z5270 u36 36),Z1528,Z1528⟩,⟨Z2554,(R Z6138 u104 104),Z2554,Z2554⟩,⟨Z3294,Z7164,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z179,Z3884,Z7513,Z179⟩,⟨(R u27 Z941 27),(R Z4890 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1817,(R (R Z5464 u36 36) u42 42),Z1817,Z1817⟩,⟨(R (R Z2779 u38 38) u182 182),Z6733,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z4304,(R Z7804 u104 104),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R (R Z1174 u21 21) u55 55),(R Z5026 u42 42),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u44 Z2229 44),(R (R Z5708 u36 36) u42 42),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2953 57),Z6892,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z686,(R Z4616 u42 42),Z686,Z686⟩,⟨(R u27 Z1404 27),(R Z5151 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2420,Z5857,Z2420,Z2420⟩,⟨Z3197,Z7057,Z3197,Z3197⟩⟩,⟨⟨Z806,(R Z4782 u8 8),Z806,Z806⟩,⟨Z1544,Z5320,Z1544,Z1544⟩,⟨(R Z2592 u98 98),Z6306,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3310,Z7314,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4032 u8 8),(R Z7543 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1004,Z4916,Z1004,Z1004⟩,⟨Z1958,Z5506,Z1958,Z1958⟩,⟨(R u119 Z2850 119),Z6775,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z565,(R Z4384 u36 36),Z7845,Z565⟩,⟨(R u24 Z1216 24),Z5070,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u101 Z2311 101),Z5739,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6931,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z717,Z4684,Z717,Z717⟩,⟨(R u85 Z1475 85),Z5173,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u44 Z2441 44),(R Z5999 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u119 Z3239 119),Z7081,(R u119 Z3239 119),(R u119 Z3239 119)⟩⟩,⟨⟨Z822,(R (R Z4803 u8 8) u36 36),Z822,Z822⟩,⟨(R u27 Z1566 27),Z5366,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2649,Z6400,Z2649,Z2649⟩,⟨Z3543,(R Z7372 u104 104),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3572,Z7384,(R u1 Z10 1)⟩,⟨Z827,(R Z4811 u8 8),Z827,Z827⟩,⟨(R u91 Z1584 91),(R Z5375 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2658,(R Z6503 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R (R (R Z271 u8 8) u38 38) u134 134),Z4052,Z7556,(R (R (R Z271 u8 8) u38 38) u134 134)⟩,⟨Z1019,Z4921,Z1019,Z1019⟩,⟨(R u37 Z1971 37),Z5525,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u119 (R Z2856 u117 117) 119),Z6787,(R u119 (R Z2856 u117 117) 119),(R u119 (R Z2856 u117 117) 119)⟩⟩,⟨⟨Z596,Z4416,Z596,Z596⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u152 152),Z5077,(R (R u24 (R Z1227 u8 8) 24) u152 152),(R (R u24 (R Z1227 u8 8) 24) u152 152)⟩,⟨(R u101 Z2322 101),Z5751,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,Z6940,Z3052,Z3052⟩⟩,⟨⟨(R Z722 u74 74),Z4704,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u85 Z1487 85),Z5178,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u44 Z2446 44),Z6018,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u119 Z3251 119),Z7090,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,Z7435,(R u65 Z67 65)⟩,⟨Z901,(R (R Z4849 u8 8) u36 36),Z901,Z901⟩,⟨Z1635,Z5402,Z1635,Z1635⟩,⟨Z2683,Z6600,Z2683,Z2683⟩⟩,⟨⟨Z332,Z4148,(R Z7709 u104 104),Z332⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z4962,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u121 Z2093 121),Z5601,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u119 Z2890 119),Z6835,(R u119 Z2890 119),(R u119 Z2890 119)⟩⟩,⟨⟨Z648,Z4504,Z648,Z648⟩,⟨(R Z1356 u74 74),Z5100,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2368,(R Z5774 u36 36),Z2368,Z2368⟩,⟨(R u57 Z3123 57),Z6987,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z760,(R Z4748 u8 8),Z760,Z760⟩,⟨Z1512,Z5221,Z1512,Z1512⟩,⟨(R Z2485 u104 104),Z6088,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3277,Z7144,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R Z7467 u104 104),Z141⟩,⟨Z925,(R (R Z4869 u8 8) u42 42),Z925,Z925⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z5439,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2699,Z6698,Z2699,Z2699⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4252,Z7782,(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 Z1128 85),Z5000,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2175 44),(R Z5666 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2940 121),Z6871,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z675,(R Z4568 u36 36),Z675,Z675⟩,⟨(R u91 Z1391 91),Z5131,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2403 u175 175),(R Z5803 u42 42),(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨Z3181,Z7023,Z3181,Z3181⟩⟩,⟨⟨Z783,(R Z4768 u8 8),Z783,Z783⟩,⟨Z1533,(R Z5282 u42 42),Z1533,Z1533⟩,⟨Z2568,Z6166,Z2568,Z2568⟩,⟨Z3299,Z7293,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z184,(R Z3988 u8 8),Z7519,Z184⟩,⟨(R u91 Z967 91),(R Z4902 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5479 u42 42),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2800 u102 102) u117 117),Z6742,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨(R u27 Z531 27),Z4328,(R Z7811 u104 104),(R u27 Z531 27)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5037,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R Z5714 u36 36),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2976 121),Z6898,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z691,Z4640,Z691,Z691⟩,⟨(R u91 Z1425 91),(R Z5157 u42 42),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,Z5872,Z2430,Z2430⟩,⟨Z3202,Z7064,Z3202,Z3202⟩⟩,⟨⟨Z811,(R Z4787 u8 8),Z811,Z811⟩,⟨Z1549,(R Z5342 u36 36),Z1549,Z1549⟩,⟨(R Z2620 u55 55),Z6326,(R Z2620 u55 55),(R Z2620 u55 55)⟩,⟨Z3315,(R Z7345 u104 104),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,Z7389,(R u65 Z21 65)⟩,⟨(R u1 Z833 1),(R Z4822 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1591 91),(R Z5379 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2668 u36 36) u180 180),Z6518,(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩⟩,⟨⟨Z287,Z4080,Z7561,Z287⟩,⟨Z1031,(R Z4928 u42 42),Z1031,Z1031⟩,⟨(R u101 Z1997 101),(R Z5544 u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2871,Z6792,Z2871,Z2871⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4436 u42 42),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5083,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R Z5757 u36 36) u42 42),(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨Z3074,Z6945,Z3074,Z3074⟩⟩,⟨⟨Z728,Z4720,Z728,Z728⟩,⟨Z1500,Z5188,Z1500,Z1500⟩,⟨Z2450,Z6042,Z2450,Z2450⟩,⟨Z3265,Z7119,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3786,Z7440,(R u1 Z92 1)⟩,⟨(R (R Z909 u2 2) u146 146),(R Z4856 u8 8),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨Z1651,Z5408,Z1651,Z1651⟩,⟨Z2687,(R Z6612 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R Z349 u69 69),Z4164,Z7722,(R Z349 u69 69)⟩,⟨(R u24 Z1106 24),Z4983,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u121 Z2106 121),(R (R Z5608 u36 36) u42 42),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2923 57),Z6850,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z656,(R Z4520 u42 42),Z656,Z656⟩,⟨(R u91 Z1378 91),Z5108,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2377 u102 102),(R Z5778 u36 36),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3143 121),(R Z7001 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z768,(R Z4754 u8 8),Z768,Z768⟩,⟨Z1516,Z5240,Z1516,Z1516⟩,⟨(R u57 Z2499 57),Z6100,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3281,(R Z7149 u104 104),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z3875,Z7478,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z929,(R Z4876 u8 8),Z929,Z929⟩,⟨Z1800,(R Z5454 u36 36),Z1800,Z1800⟩,⟨Z2764,Z6722,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z450 65),(R Z4276 u36 36),Z7787,(R u65 Z450 65)⟩,⟨Z1138,(R Z5014 u36 36),Z1138,Z1138⟩,⟨Z2211,(R Z5674 u42 42),Z2211,Z2211⟩,⟨(R u121 Z2944 121),Z6877,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z679,(R Z4584 u36 36),Z679,Z679⟩,⟨(R u27 Z1395 27),(R Z5138 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2411,Z5848,Z2411,Z2411⟩,⟨Z3186,Z7028,Z3186,Z3186⟩⟩,⟨⟨Z796,(R Z4773 u8 8),Z796,Z796⟩,⟨Z1537,Z5299,Z1537,Z1537⟩,⟨Z2580,Z6258,Z2580,Z2580⟩,⟨Z3303,Z7301,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z188,(R Z4004 u8 8),Z7534,Z188⟩,⟨(R u91 Z979 91),Z4907,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1881 37),Z5492,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2804 u102 102) u117 117),Z6764,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z548 91),Z4348,Z7833,(R u91 Z548 91)⟩,⟨(R u24 Z1203 24),Z5060,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u37 Z2281 37),(R Z5719 u42 42),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2980 121),Z6921,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z701,Z4656,Z701,Z701⟩,⟨(R u91 Z1429 91),Z5165,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,Z5970,Z2434,Z2434⟩,⟨Z3207,Z7071,Z3207,Z3207⟩⟩,⟨⟨Z815,(R Z4793 u8 8),Z815,Z815⟩,⟨Z1553,Z5352,Z1553,Z1553⟩,⟨Z2630,Z6358,Z2630,Z2630⟩,⟨Z3456,(R Z7362 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,Z7400,(R u65 Z26 65)⟩,⟨(R u65 Z866 65),(R Z4834 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),(R Z5383 u42 42),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2675,Z6578,Z2675,Z2675⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z4096,Z7699,(R (R Z297 u69 69) u102 102)⟩,⟨(R Z1038 u88 88),Z4934,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2019,Z5587,Z2019,Z2019⟩,⟨(R u24 Z2875 24),Z6800,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z618,Z4456,Z618,Z618⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),(R Z5765 u36 36),(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨Z3100,Z6953,Z3100,Z3100⟩⟩,⟨⟨Z751,(R Z4733 u8 8),Z751,Z751⟩,⟨Z1504,Z5201,Z1504,Z1504⟩,⟨(R u44 Z2454 44),Z6066,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3269,Z7124,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,Z7456,(R u65 Z117 65)⟩,⟨Z914,(R (R Z4861 u8 8) u36 36),Z914,Z914⟩,⟨(R Z1656 u88 88),Z5415,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2691,(R Z6620 u104 104),Z2691,Z2691⟩⟩,⟨⟨Z381,Z4184,Z7727,Z381⟩,⟨(R u24 Z1110 24),Z4988,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5619 u42 42),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2931 121),Z6855,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4536,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1382 91),(R Z5117 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,(R Z5787 u36 36),Z2382,Z2382⟩,⟨Z3158,Z7006,Z3158,Z3158⟩⟩,⟨⟨Z773,(R (R Z4758 u8 8) u36 36),Z773,Z773⟩,⟨Z1520,Z5247,Z1520,Z1520⟩,⟨(R Z2537 u117 117),Z6126,(R Z2537 u117 117),(R Z2537 u117 117)⟩,⟨Z3291,Z7160,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z175,Z3881,Z7483,Z175⟩,⟨Z933,(R Z4886 u8 8),Z933,Z933⟩,⟨Z1813,Z5461,Z1813,Z1813⟩,⟨(R (R Z2776 u38 38) u182 182),Z6727,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z4292,Z7793,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1147 u88 88),(R Z5021 u42 42),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2220 u108 108),Z5688,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),Z6886,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4600 u42 42),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1400 27),Z5146,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2416,Z5852,Z2416,Z2416⟩,⟨Z3193,Z7035,Z3193,Z3193⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R Z4778 u8 8),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1541,Z5316,Z1541,Z1541⟩,⟨Z2589,Z6276,Z2589,Z2589⟩,⟨Z3307,Z7309,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z192,(R Z4020 u8 8),(R Z7540 u104 104),Z192⟩,⟨Z989,(R Z4912 u42 42),Z989,Z989⟩,⟨(R u101 Z1895 101),Z5496,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u119 Z2841 119),(R Z6771 u104 104),(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨(R u91 Z557 91),Z4368,Z7839,(R u91 Z557 91)⟩,⟨(R u24 Z1210 24),Z5066,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u101 Z2304 101),Z5735,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6927,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z711,Z4672,Z711,Z711⟩,⟨(R Z1469 u21 21),Z5170,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2438,Z5996,Z2438,Z2438⟩,⟨Z3211,Z7077,Z3211,Z3211⟩⟩,⟨⟨Z819,(R Z4800 u8 8),Z819,Z819⟩,⟨(R u27 Z1560 27),Z5359,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2644,Z6388,Z2644,Z2644⟩,⟨Z3508,Z7367,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3619,Z7406,(R u65 Z33 65)⟩,⟨Z888,(R (R Z4840 u8 8) u42 42),Z888,Z888⟩,⟨(R u24 Z1621 24),Z5398,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2679,Z6588,Z2679,Z2679⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),Z4116,Z7704,(R (R Z323 u8 8) u135 135)⟩,⟨(R u85 Z1070 85),Z4947,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z5593,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨(R u24 Z2879 24),Z6830,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R Z643 u141 141),Z4472,(R Z643 u141 141),(R Z643 u141 141)⟩,⟨Z1344,(R Z5093 u42 42),Z1344,Z1344⟩,⟨Z2361,(R Z5770 u36 36),Z2361,Z2361⟩,⟨Z3105,Z6958,Z3105,Z3105⟩⟩,⟨⟨Z755,(R (R Z4741 u8 8) u36 36),Z755,Z755⟩,⟨Z1508,Z5211,Z1508,Z1508⟩,⟨Z2471,Z6078,Z2471,Z2471⟩,⟨Z3273,Z7139,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3839,(R Z7462 u104 104),(R u65 Z127 65)⟩,⟨Z921,(R (R Z4865 u8 8) u36 36),Z921,Z921⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5432,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2695,Z6670,Z2695,Z2695⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4216 u36 36),(R Z7771 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1114,Z4995,Z1114,Z1114⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5644,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2935 121),(R Z6860 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,Z4552,Z671,Z671⟩,⟨(R u91 Z1387 91),Z5122,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2390,(R Z5793 u42 42),Z2390,Z2390⟩,⟨Z3175,(R Z7012 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z777,(R Z4764 u8 8),Z777,Z777⟩,⟨Z1529,(R Z5271 u36 36),Z1529,Z1529⟩,⟨(R u34 Z2557 34),(R Z6140 u104 104),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3295,Z7166,Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z180,Z3886,(R Z7514 u104 104),Z180⟩,⟨(R u27 Z945 27),(R Z4898 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1854,(R Z5466 u36 36),Z1854,Z1854⟩,⟨Z2790,Z6734,Z2790,Z2790⟩⟩,⟨⟨Z512,Z4308,(R Z7805 u104 104),Z512⟩,⟨(R u85 Z1186 85),(R Z5027 u42 42),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2230 44),(R Z5709 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2955 57),(R Z6893 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z687,(R Z4620 u42 42),Z687,Z687⟩,⟨(R u91 Z1421 91),(R Z5153 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2421,Z5863,Z2421,Z2421⟩,⟨Z3198,Z7059,Z3198,Z3198⟩⟩,⟨⟨Z807,(R Z4783 u8 8),Z807,Z807⟩,⟨Z1545,Z5321,Z1545,Z1545⟩,⟨(R Z2593 u98 98),Z6308,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3311,Z7315,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4036 u8 8),(R Z7545 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1005,Z4917,Z1005,Z1005⟩,⟨(R u37 Z1959 37),Z5507,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u119 Z2852 119),Z6776,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u10 Z576 10),Z4396,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u24 Z1219 24),Z5071,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u101 Z2313 101),Z5747,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6932,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4688,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1476,Z5174,Z1476,Z1476⟩,⟨(R u44 Z2442 44),(R Z6000 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3240,Z7084,Z3240,Z3240⟩⟩,⟨⟨Z823,(R (R Z4804 u8 8) u42 42),Z823,Z823⟩,⟨(R u27 Z1570 27),Z5370,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2651,Z6498,Z2651,Z2651⟩,⟨Z3563,(R Z7373 u104 104),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3574,Z7385,(R u1 Z15 1)⟩,⟨Z828,(R Z4815 u8 8),Z828,Z828⟩,⟨(R u91 Z1585 91),(R Z5376 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2660,(R Z6504 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z4060,Z7557,(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨Z1025,Z4922,Z1025,Z1025⟩,⟨(R u37 Z1973 37),Z5529,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u119 (R Z2858 u117 117) 119),Z6788,(R u119 (R Z2858 u117 117) 119),(R u119 (R Z2858 u117 117) 119)⟩⟩,⟨⟨Z608,Z4424,Z608,Z608⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5078 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2325,Z5752,Z2325,Z2325⟩,⟨(R u44 Z3066 44),Z6941,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z723 u74 74),Z4708,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1489,Z5180,Z1489,Z1489⟩,⟨(R u44 Z2447 44),Z6028,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u119 Z3257 119),Z7091,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3780,(R Z7436 u104 104),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z904 u2 2) u146 146),(R Z4852 u8 8),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨Z1642,Z5403,Z1642,Z1642⟩,⟨Z2684,(R Z6606 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z334,(R Z4152 u36 36),(R Z7711 u104 104),Z334⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z4964,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u121 Z2096 121),Z5602,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2896,Z6836,Z2896,Z2896⟩⟩,⟨⟨Z650,Z4508,Z650,Z650⟩,⟨(R Z1357 u74 74),Z5103,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2371,(R Z5775 u36 36),Z2371,Z2371⟩,⟨(R u121 Z3132 121),Z6988,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z761,(R Z4751 u8 8),Z761,Z761⟩,⟨Z1513,Z5235,Z1513,Z1513⟩,⟨(R (R Z2486 u104 104) u108 108),Z6090,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3278,(R Z7146 u104 104),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3864,Z7474,(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z926,(R (R Z4872 u8 8) u42 42),Z926,Z926⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z5441,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R u37 Z2706 37),Z6700,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4256,Z7783,(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1129 85),Z5005,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2196,(R Z5669 u36 36),Z2196,Z2196⟩,⟨(R u121 Z2941 121),Z6873,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4572 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1392 91),Z5133,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2404 u175 175),(R Z5811 u42 42),(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3182,Z7024,Z3182,Z3182⟩⟩,⟨⟨Z787,(R Z4769 u8 8),Z787,Z787⟩,⟨Z1534,Z5288,Z1534,Z1534⟩,⟨Z2571,Z6168,Z2571,Z2571⟩,⟨Z3300,Z7296,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z185,(R Z3992 u8 8),Z7521,Z185⟩,⟨(R u91 Z971 91),(R Z4903 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5488,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R Z2801 u117 117),Z6743,(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4332 u36 36),(R Z7812 u104 104),(R u91 Z541 91)⟩,⟨(R u119 Z1193 119),Z5040,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R Z5715 u36 36),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2977 121),Z6900,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z695,Z4644,Z695,Z695⟩,⟨(R u91 Z1426 91),(R Z5158 u42 42),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,Z5954,Z2431,Z2431⟩,⟨Z3204,Z7065,Z3204,Z3204⟩⟩,⟨⟨Z812,(R Z4788 u8 8),Z812,Z812⟩,⟨Z1550,Z5345,Z1550,Z1550⟩,⟨(R u119 Z2621 119),Z6336,(R u119 Z2621 119),(R u119 Z2621 119)⟩,⟨Z3316,Z7347,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,Z7391,(R u65 Z22 65)⟩,⟨(R Z852 u21 21),(R Z4826 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1592 91),(R Z5380 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2670 u36 36) u180 180),Z6522,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4084 u36 36),Z7563,(R Z294 u69 69)⟩,⟨Z1035,Z4930,Z1035,Z1035⟩,⟨(R u119 (R u101 Z1998 101) 119),(R Z5548 u36 36),(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u24 Z2872 24),Z6795,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4440,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5084,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R Z5758 u36 36) u42 42),(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨Z3089,Z6948,Z3089,Z3089⟩⟩,⟨⟨Z733,Z4724,Z733,Z733⟩,⟨Z1501,Z5190,Z1501,Z1501⟩,⟨Z2451,Z6044,Z2451,Z2451⟩,⟨Z3266,(R Z7120 u104 104),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3787,Z7443,(R u1 Z101 1)⟩,⟨Z910,(R Z4857 u8 8),Z910,Z910⟩,⟨(R Z1653 u88 88),Z5409,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2688,(R Z6614 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R Z350 u69 69),Z4168,Z7723,(R Z350 u69 69)⟩,⟨(R u24 Z1107 24),Z4984,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u121 Z2109 121),(R Z5609 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2925 57),Z6851,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z657,Z4524,Z657,Z657⟩,⟨(R u91 Z1379 91),Z5113,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2379 u102 102),(R Z5779 u36 36),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3144 121),Z7003,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z770,(R Z4755 u8 8),Z770,Z770⟩,⟨Z1517,Z5241,Z1517,Z1517⟩,⟨(R u121 Z2516 121),Z6110,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3282,(R Z7151 u104 104),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z172,Z3877,Z7479,Z172⟩,⟨Z930,(R Z4882 u8 8),Z930,Z930⟩,⟨Z1808,Z5457,Z1808,Z1808⟩,⟨Z2766,(R Z6723 u104 104),Z2766,Z2766⟩⟩,⟨⟨(R Z455 u74 74),(R Z4280 u42 42),Z7788,(R Z455 u74 74)⟩,⟨Z1139,(R Z5017 u36 36),Z1139,Z1139⟩,⟨Z2214,(R Z5677 u42 42),Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z6878,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z680,(R Z4588 u36 36),Z680,Z680⟩,⟨(R u27 Z1396 27),(R Z5139 u42 42),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2412,Z5849,Z2412,Z2412⟩,⟨Z3187,Z7030,Z3187,Z3187⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R Z4775 u8 8) u42 42),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1538,Z5303,Z1538,Z1538⟩,⟨Z2582,(R Z6262 u104 104),Z2582,Z2582⟩,⟨Z3304,Z7302,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z189,(R Z4008 u8 8),Z7535,Z189⟩,⟨(R u91 Z980 91),Z4908,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z5493,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u119 Z2837 119),Z6765,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R u91 Z550 91),Z4356,Z7834,(R u91 Z550 91)⟩,⟨(R u24 Z1205 24),Z5061,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u37 Z2284 37),(R Z5723 u42 42),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2981 121),Z6923,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z705,Z4660,Z705,Z705⟩,⟨(R u91 Z1430 91),Z5167,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,Z5972,Z2435,Z2435⟩,⟨Z3208,Z7073,Z3208,Z3208⟩⟩,⟨⟨Z816,(R Z4795 u8 8),Z816,Z816⟩,⟨(R u27 Z1554 27),(R Z5354 u42 42),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u119 Z2632 119),Z6366,(R u119 Z2632 119),(R u119 Z2632 119)⟩,⟨Z3463,Z7364,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z7402,(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4836 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1606,(R Z5384 u42 42),Z1606,Z1606⟩,⟨Z2676,Z6580,Z2676,Z2676⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4100,Z7700,(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1040 u88 88),Z4935,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),(R Z5588 u36 36),(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨Z2876,Z6801,Z2876,Z2876⟩⟩,⟨⟨Z621,Z4460,Z621,Z621⟩,⟨(R u10 Z1324 10),Z5090,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2356,(R Z5767 u36 36),Z2356,Z2356⟩,⟨(R Z3101 u108 108),Z6954,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z752,(R Z4734 u8 8),Z752,Z752⟩,⟨Z1505,Z5203,Z1505,Z1505⟩,⟨Z2455,Z6068,Z2455,Z2455⟩,⟨Z3270,Z7125,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7457,(R u65 Z118 65)⟩,⟨Z916,(R (R Z4862 u8 8) u36 36),Z916,Z916⟩,⟨(R Z1657 u88 88),Z5416,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2692,(R Z6626 u104 104),Z2692,Z2692⟩⟩,⟨⟨Z384,Z4188,Z7729,Z384⟩,⟨(R u24 Z1111 24),(R Z4992 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5621 u42 42),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2932 121),(R Z6857 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4540,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1383 91),(R Z5118 u42 42),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2387,(R Z5788 u36 36),Z2387,Z2387⟩,⟨Z3172,Z7008,Z3172,Z3172⟩⟩,⟨⟨Z774,(R (R Z4759 u8 8) u42 42),Z774,Z774⟩,⟨(R Z1524 u158 158),Z5264,(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨Z2541,Z6134,Z2541,Z2541⟩,⟨Z3292,Z7162,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z176,Z3882,Z7485,Z176⟩,⟨Z934,(R Z4887 u8 8),Z934,Z934⟩,⟨Z1814,Z5462,Z1814,Z1814⟩,⟨(R (R Z2777 u38 38) u182 182),Z6728,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z4296,Z7795,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1148,(R Z5022 u42 42),Z1148,Z1148⟩,⟨(R Z2221 u108 108),Z5695,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2950 57),Z6887,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4608 u42 42),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1401 27),(R (R Z5148 u36 36) u42 42),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2417,Z5853,Z2417,Z2417⟩,⟨Z3195,Z7053,Z3195,Z3195⟩⟩,⟨⟨Z804,(R Z4780 u8 8),Z804,Z804⟩,⟨Z1542,(R Z5317 u36 36),Z1542,Z1542⟩,⟨(R Z2590 u98 98),Z6294,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3308,Z7311,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z193,(R Z4024 u8 8),(R Z7541 u104 104),Z193⟩,⟨(R u24 Z1001 24),Z4913,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1898 101),Z5503,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u119 Z2842 119),Z6773,(R u119 Z2842 119),(R u119 Z2842 119)⟩⟩,⟨⟨(R u91 Z558 91),Z4372,Z7841,(R u91 Z558 91)⟩,⟨(R u24 Z1212 24),Z5067,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u101 Z2307 101),Z5736,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6928,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z712,Z4676,Z712,Z712⟩,⟨Z1470,Z5171,Z1470,Z1470⟩,⟨Z2439,(R Z5997 u104 104),Z2439,Z2439⟩,⟨(R Z3233 u55 55),Z7078,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z820,(R Z4801 u8 8),Z820,Z820⟩,⟨(R u27 Z1564 27),Z5360,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2647,Z6390,Z2647,Z2647⟩,⟨Z3512,Z7369,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,Z7407,(R (R u65 Z34 65) u69 69)⟩,⟨Z894,(R Z4842 u8 8),Z894,Z894⟩,⟨Z1622,Z5399,Z1622,Z1622⟩,⟨Z2680,Z6590,Z2680,Z2680⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),Z4120,(R Z7706 u104 104),(R (R Z324 u8 8) u135 135)⟩,⟨(R u85 Z1073 85),Z4955,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z5595,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨(R Z2880 u55 55),(R Z6831 u104 104),(R Z2880 u55 55),(R Z2880 u55 55)⟩⟩,⟨⟨(R Z644 u141 141),(R Z4476 u36 36),(R Z644 u141 141),(R Z644 u141 141)⟩,⟨Z1351,Z5095,Z1351,Z1351⟩,⟨Z2362,(R Z5771 u36 36),Z2362,Z2362⟩,⟨(R u57 Z3106 57),Z6983,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z757,(R (R Z4742 u8 8) u42 42),Z757,Z757⟩,⟨Z1509,Z5215,Z1509,Z1509⟩,⟨Z2477,Z6080,Z2477,Z2477⟩,⟨Z3274,Z7140,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R Z7463 u104 104),(R u65 Z129 65)⟩,⟨Z922,(R (R Z4866 u8 8) u36 36),Z922,Z922⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5433 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2696,Z6672,Z2696,Z2696⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4228,(R Z7772 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1115,Z4996,Z1115,Z1115⟩,⟨Z2170,Z5657,Z2170,Z2170⟩,⟨(R u121 Z2936 121),(R Z6862 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4556 u36 36) u42 42),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1388 91),Z5125,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,(R Z5798 u42 42),Z2392,Z2392⟩,⟨Z3178,(R Z7013 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z778,(R Z4765 u8 8),Z778,Z778⟩,⟨Z1530,(R Z5274 u36 36),Z1530,Z1530⟩,⟨(R u34 Z2558 34),Z6150,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3296,Z7167,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z181,(R Z3976 u8 8),Z7516,Z181⟩,⟨(R u27 Z951 27),(R Z4899 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5467 u36 36),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2792,Z6737,Z2792,Z2792⟩⟩,⟨⟨(R u27 Z518 27),Z4312,(R Z7807 u104 104),(R u27 Z518 27)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5029,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u44 Z2233 44),(R Z5710 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2973 121),Z6895,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4624,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1422 91),(R Z5154 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2424,Z5869,Z2424,Z2424⟩,⟨Z3199,(R Z7060 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z808,(R Z4784 u8 8),Z808,Z808⟩,⟨Z1546,(R Z5330 u36 36),Z1546,Z1546⟩,⟨Z2594,Z6316,Z2594,Z2594⟩,⟨Z3312,Z7316,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z247,(R Z4040 u8 8),Z7552,Z247⟩,⟨(R u24 Z1008 24),Z4918,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1960 37),Z5508,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 (R Z2853 u117 117) 119),Z6779,(R u119 (R Z2853 u117 117) 119),(R u119 (R Z2853 u117 117) 119)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4404,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R (R u24 (R Z1222 u8 8) 24) u152 152),Z5072,(R (R u24 (R Z1222 u8 8) 24) u152 152),(R (R u24 (R Z1222 u8 8) 24) u152 152)⟩,⟨(R u101 Z2316 101),Z5748,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6935,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4692,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1477,Z5175,Z1477,Z1477⟩,⟨Z2443,Z6010,Z2443,Z2443⟩,⟨(R u119 Z3245 119),Z7086,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨Z824,(R Z4806 u8 8),Z824,Z824⟩,⟨(R u27 Z1571 27),Z5372,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2652,Z6500,Z2652,Z2652⟩,⟨Z3564,(R Z7374 u104 104),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),Z3575,Z7387,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z829,(R (R Z4816 u8 8) u36 36),Z829,Z829⟩,⟨(R u91 Z1586 91),(R Z5377 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2662,Z6514,Z2662,Z2662⟩⟩,⟨⟨Z284,Z4072,Z7558,Z284⟩,⟨Z1029,Z4924,Z1029,Z1029⟩,⟨(R u101 Z1995 101),(R (R Z5542 u36 36) u42 42),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2859,Z6789,Z2859,Z2859⟩⟩,⟨⟨(R Z612 u74 74),Z4428,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5081,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2329,(R (R Z5754 u36 36) u42 42),Z2329,Z2329⟩,⟨(R u44 Z3069 44),Z6942,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z724,Z4712,Z724,Z724⟩,⟨(R u85 Z1493 85),Z5184,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2448 44),Z6030,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3260,Z7092,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z88,Z3783,Z7438,Z88⟩,⟨(R (R Z906 u2 2) u146 146),(R Z4853 u8 8),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1644,Z5404,Z1644,Z1644⟩,⟨Z2685,(R Z6608 u104 104),Z2685,Z2685⟩⟩,⟨⟨(R Z347 u69 69),(R Z4156 u42 42),Z7718,(R Z347 u69 69)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z4967,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u121 Z2100 121),Z5606,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6838,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z651,Z4512,Z651,Z651⟩,⟨(R Z1358 u74 74),(R Z5105 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2374,(R Z5776 u36 36),Z2374,Z2374⟩,⟨(R u121 Z3137 121),Z6989,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z764,(R Z4752 u8 8),Z764,Z764⟩,⟨Z1514,Z5236,Z1514,Z1514⟩,⟨(R (R Z2487 u104 104) u108 108),Z6092,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3279,(R Z7147 u104 104),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z3873,Z7475,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z927,(R (R Z4873 u8 8) u42 42),Z927,Z927⟩,⟨(R (R Z1791 u33 33) u163 163),Z5443,(R (R Z1791 u33 33) u163 163),(R (R Z1791 u33 33) u163 163)⟩,⟨(R u37 Z2708 37),Z6713,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z443 65),Z4264,Z7784,(R u65 Z443 65)⟩,⟨(R u85 Z1130 85),(R (R Z5012 u36 36) u42 42),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2207,(R Z5670 u36 36),Z2207,Z2207⟩,⟨(R u121 Z2942 121),Z6874,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4576 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1393 91),Z5135,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2406 u175 175),Z5829,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3183,Z7026,Z3183,Z3183⟩⟩,⟨⟨Z789,(R Z4770 u8 8),Z789,Z789⟩,⟨Z1535,Z5293,Z1535,Z1535⟩,⟨Z2574,Z6234,Z2574,Z2574⟩,⟨Z3301,Z7298,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z186,(R Z3996 u8 8),(R Z7531 u104 104),Z186⟩,⟨(R u91 Z973 91),Z4904,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),Z5490,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2802 u102 102) u117 117),Z6745,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4336 u42 42),(R Z7814 u104 104),(R u91 Z544 91)⟩,⟨(R u119 Z1194 119),Z5044,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2276,(R Z5716 u36 36),Z2276,Z2276⟩,⟨(R u121 Z2978 121),Z6917,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z699,Z4648,Z699,Z699⟩,⟨(R u91 Z1427 91),(R Z5161 u42 42),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,Z5958,Z2432,Z2432⟩,⟨Z3205,Z7067,Z3205,Z3205⟩⟩,⟨⟨Z813,(R (R Z4789 u8 8) u36 36),Z813,Z813⟩,⟨Z1551,Z5348,Z1551,Z1551⟩,⟨(R u119 Z2626 119),Z6338,(R u119 Z2626 119),(R u119 Z2626 119)⟩,⟨Z3339,Z7348,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7392,(R u65 Z23 65)⟩,⟨(R u65 Z859 65),(R Z4827 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),(R Z5381 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2673 u36 36) u180 180),(R Z6570 u104 104),(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4088 u42 42),Z7565,(R (R Z295 u69 69) u102 102)⟩,⟨(R Z1036 u88 88),Z4931,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1999 101),(R Z5550 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2873,Z6797,Z2873,Z2873⟩⟩,⟨⟨(R Z616 u108 108),Z4444,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5085,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2353 u38 38) u174 174),(R (R Z5760 u36 36) u42 42),(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨Z3096,Z6950,Z3096,Z3096⟩⟩,⟨⟨Z739,Z4728,Z739,Z739⟩,⟨Z1502,Z5191,Z1502,Z1502⟩,⟨(R u44 Z2452 44),Z6046,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3267,Z7122,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R Z7453 u104 104),(R u65 Z115 65)⟩,⟨Z911,(R Z4858 u8 8),Z911,Z911⟩,⟨(R Z1654 u88 88),Z5412,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2689,(R Z6616 u104 104),Z2689,Z2689⟩⟩,⟨⟨(R Z352 u69 69),Z4176,Z7724,(R Z352 u69 69)⟩,⟨(R u24 Z1108 24),Z4985,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2112,(R Z5613 u36 36),Z2112,Z2112⟩,⟨(R u57 Z2929 57),Z6852,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z660,Z4528,Z660,Z660⟩,⟨(R u91 Z1380 91),Z5115,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2380 u102 102),(R Z5780 u36 36),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3150 121),Z7004,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z771,(R Z4756 u8 8),Z771,Z771⟩,⟨Z1518,Z5244,Z1518,Z1518⟩,⟨(R u121 Z2523 121),Z6112,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3283,Z7158,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z173,Z3879,Z7480,Z173⟩,⟨Z931,(R Z4883 u8 8),Z931,Z931⟩,⟨Z1811,Z5458,Z1811,Z1811⟩,⟨Z2768,Z6725,Z2768,Z2768⟩⟩,⟨⟨(R u10 Z471 10),Z4284,Z7790,(R u10 Z471 10)⟩,⟨Z1140,(R Z5018 u36 36),Z1140,Z1140⟩,⟨(R Z2217 u108 108),Z5680,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,Z6880,Z2946,Z2946⟩⟩,⟨⟨Z681,(R Z4592 u42 42),Z681,Z681⟩,⟨(R u27 Z1398 27),Z5142,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,Z5850,Z2414,Z2414⟩,⟨Z3188,Z7031,Z3188,Z3188⟩⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R Z4776 u8 8),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨Z1539,Z5304,Z1539,Z1539⟩,⟨Z2585,(R Z6264 u104 104),Z2585,Z2585⟩,⟨Z3305,Z7303,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z190,(R (R Z4012 u8 8) u36 36),Z7536,Z190⟩,⟨(R u91 Z982 91),Z4909,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z5494,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨(R u119 Z2839 119),Z6768,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u91 Z554 91),Z4360,Z7836,(R u91 Z554 91)⟩,⟨(R u24 Z1206 24),Z5062,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u37 Z2285 37),Z5732,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),(R Z6924 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z706,Z4664,Z706,Z706⟩,⟨Z1446,Z5168,Z1446,Z1446⟩,⟨(R u44 Z2436 44),Z5974,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3209,(R Z7074 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z817,(R Z4797 u8 8),Z817,Z817⟩,⟨(R u27 Z1558 27),Z5356,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u119 Z2633 119),(R Z6370 u104 104),(R u119 Z2633 119),(R u119 Z2633 119)⟩,⟨Z3465,Z7365,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7403 u104 104),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4838 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u24 Z1614 24),(R Z5387 u42 42),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2677,Z6584,Z2677,Z2677⟩⟩,⟨⟨Z300,Z4108,Z7701,Z300⟩,⟨(R Z1041 u88 88),Z4940,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R Z5589 u42 42),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u24 Z2877 24),Z6802,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z640 u141 141),Z4464,(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u10 Z1327 10),Z5091,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2358,(R Z5768 u36 36),Z2358,Z2358⟩,⟨(R Z3102 u108 108),Z6955,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z753,(R Z4736 u8 8),Z753,Z753⟩,⟨Z1506,Z5204,Z1506,Z1506⟩,⟨Z2464,(R Z6070 u104 104),Z2464,Z2464⟩,⟨Z3271,Z7127,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,Z7458,(R u65 Z125 65)⟩,⟨Z918,(R (R Z4863 u8 8) u36 36),Z918,Z918⟩,⟨(R Z1658 u88 88),Z5417,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2693,(R Z6628 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z390,Z4204,Z7731,Z390⟩,⟨Z1112,(R Z4993 u42 42),Z1112,Z1112⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5636,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2933 121),(R Z6858 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4544,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1384 91),Z5119,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2388,(R Z5789 u42 42),Z2388,Z2388⟩,⟨Z3173,(R Z7010 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z775,(R Z4761 u8 8),Z775,Z775⟩,⟨Z1527,(R Z5269 u36 36),Z1527,Z1527⟩,⟨(R u34 Z2553 34),Z6136,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3293,Z7163,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z177,Z3883,Z7487,Z177⟩,⟨Z935,(R Z4888 u8 8),Z935,Z935⟩,⟨Z1815,Z5463,Z1815,Z1815⟩,⟨(R (R Z2778 u38 38) u182 182),Z6730,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),Z4300,(R Z7803 u104 104),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u24 Z1154 24),(R Z5023 u42 42),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2222,Z5699,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z6890,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z685,(R Z4612 u42 42),Z685,Z685⟩,⟨(R u27 Z1403 27),(R Z5150 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,Z5854,Z2418,Z2418⟩,⟨Z3196,Z7054,Z3196,Z3196⟩⟩,⟨⟨Z805,(R Z4781 u8 8),Z805,Z805⟩,⟨Z1543,(R Z5318 u42 42),Z1543,Z1543⟩,⟨(R Z2591 u98 98),Z6296,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3309,(R Z7312 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4028 u8 8),(R Z7542 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u24 Z1002 24),Z4915,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z5505,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117)⟩,⟨(R u119 Z2849 119),Z6774,(R u119 Z2849 119),(R u119 Z2849 119)⟩⟩,⟨⟨Z560,Z4380,Z7843,Z560⟩,⟨(R u24 Z1214 24),Z5069,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u101 Z2310 101),Z5737,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6929,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z713,Z4680,Z713,Z713⟩,⟨(R Z1472 u21 21),Z5172,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u44 Z2440 44),(R Z5998 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3234,Z7079,Z3234,Z3234⟩⟩,⟨⟨Z821,(R Z4802 u8 8),Z821,Z821⟩,⟨(R u27 Z1565 27),(R Z5363 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2648,Z6398,Z2648,Z2648⟩,⟨Z3515,(R Z7371 u104 104),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3718,Z7408,(R u65 Z62 65)⟩,⟨Z896,(R Z4846 u8 8),Z896,Z896⟩,⟨(R u24 Z1626 24),Z5400,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2681,Z6592,Z2681,Z2681⟩⟩,⟨⟨(R Z326 u135 135),Z4128,(R Z7707 u104 104),(R Z326 u135 135)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4957 u42 42),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z5596,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u119 Z2886 119),Z6833,(R u119 Z2886 119),(R u119 Z2886 119)⟩⟩,⟨⟨Z645,Z4484,Z645,Z645⟩,⟨(R Z1354 u74 74),Z5096,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2365,(R Z5772 u36 36),Z2365,Z2365⟩,⟨(R u57 Z3112 57),(R Z6984 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z758,(R Z4744 u8 8),Z758,Z758⟩,⟨Z1510,Z5216,Z1510,Z1510⟩,⟨(R (R Z2482 u104 104) u108 108),Z6082,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3275,Z7141,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R Z7464 u104 104),(R u65 Z130 65)⟩,⟨Z923,(R (R Z4867 u8 8) u36 36),Z923,Z923⟩,⟨Z1765,Z5436,Z1765,Z1765⟩,⟨Z2697,Z6688,Z2697,Z2697⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4240,(R Z7773 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u85 Z1126 85),Z4997,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2171 44),Z5661,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2937 121),Z6869,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z673,(R Z4560 u36 36),Z673,Z673⟩,⟨(R u91 Z1389 91),Z5127,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2399,(R Z5799 u42 42),Z2399,Z2399⟩,⟨Z3179,(R Z7015 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z780,(R Z4766 u8 8),Z780,Z780⟩,⟨Z1531,(R Z5275 u36 36),Z1531,Z1531⟩,⟨(R u34 Z2560 34),Z6154,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3297,Z7169,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z182,(R Z3980 u8 8),Z7517,Z182⟩,⟨(R u27 Z954 27),(R Z4900 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5472 u36 36),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2794,Z6739,Z2794,Z2794⟩⟩,⟨⟨(R u27 Z522 27),Z4320,(R Z7808 u104 104),(R u27 Z522 27)⟩,⟨(R u85 Z1188 85),Z5030,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2242 44),(R Z5711 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2974 121),Z6896,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4628,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1423 91),(R Z5155 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,Z5870,Z2427,Z2427⟩,⟨Z3200,Z7062,Z3200,Z3200⟩⟩,⟨⟨Z809,(R Z4785 u8 8),Z809,Z809⟩,⟨Z1547,Z5340,Z1547,Z1547⟩,⟨(R Z2616 u55 55),(R Z6318 u104 104),(R Z2616 u55 55),(R Z2616 u55 55)⟩,⟨Z3313,Z7317,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R Z4044 u8 8),Z7553,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1013,Z4919,Z1013,Z1013⟩,⟨(R u37 Z1962 37),Z5509,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u119 (R Z2854 u117 117) 119),Z6784,(R u119 (R Z2854 u117 117) 119),(R u119 (R Z2854 u117 117) 119)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4408,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u152 152),Z5074,(R (R u24 (R Z1224 u8 8) 24) u152 152),(R (R u24 (R Z1224 u8 8) 24) u152 152)⟩,⟨(R u101 Z2317 101),Z5749,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6937,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4696,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u85 Z1481 85),Z5176,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2444,Z6014,Z2444,Z2444⟩,⟨(R u119 Z3246 119),(R Z7087 u104 104),(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨Z825,(R Z4807 u8 8),Z825,Z825⟩,⟨(R u27 Z1572 27),(R (R Z5373 u36 36) u42 42),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2654,(R Z6501 u104 104),Z2654,Z2654⟩,⟨Z3568,(R Z7376 u104 104),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38087 ok38087)
