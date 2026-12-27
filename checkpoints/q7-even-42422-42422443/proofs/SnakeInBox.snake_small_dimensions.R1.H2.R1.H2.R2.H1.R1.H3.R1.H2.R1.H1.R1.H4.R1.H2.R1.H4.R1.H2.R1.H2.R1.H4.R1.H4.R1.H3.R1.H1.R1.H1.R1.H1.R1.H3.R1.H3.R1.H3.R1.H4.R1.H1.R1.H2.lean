import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s34924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 8707908158857985982556) (lf 57349)) (node (lf 26941055082509) (lf 136352864862328) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1117019164847833190) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 8191093037137563779086) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1206988890263601156) (lf 878297596123529256) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 434227) (lf 9371810766343270563868) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 882783596854009870) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 107762474844186) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957988797898440714) (lf 1008911878976176192) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026805) (lf 7822284270745919422504) (lf 35738222026805) (lf 35738222026805)) (node (lf 1056865) (lf 1062957276212330564) (lf 1056865) (lf 1056865)) (node (lf 70927023808625) (lf 8781496945983028166692) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1017911383462019235) (lf 138547794247792) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 70922862567473) (lf 1144008871808729132) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129454243941) (lf 120955675049996) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375413) (lf 8781532981377116962864) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 1117019161626607718) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843407) (lf 9298276029010826690656) (lf 1843407) (lf 1843407)) (node (lf 70926084202545) (lf 7305703364793423233038) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7600842271574514024582) (lf 878300894926897196) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702859460773) (lf 6346436652957855711262) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709890977949) (lf 135799216537614) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114833147) (lf 7305757414586021543962) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241624093) (lf 125357748478052) (lf 6241624093) (lf 6241624093)) (node (lf 33538661785629) (lf 8265105207707556298792) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930430971941) (lf 1071977669606621276) (lf 59930430971941) (lf 59930430971941)) (node (lf 116061638510497148122693696) (lf 103365904662576) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 125905692598437) (lf 1008892088639291420) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 8264979113515059462196) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 8560136003903971360780) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 8781713125362212110384) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 126454038880358) (lf 1155205) (lf 1155205)) (node (lf 855780697969049742) (lf 6420223628153316507676) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916741) (lf 806234502648332300) (lf 14295916741) (lf 14295916741)) (node (lf 2023635) (lf 8560172033800502018062) (lf 2023635) (lf 2023635))) (node (node (lf 14295474323) (lf 1135014320024813612) (lf 14295474323) (lf 14295474323)) (node (lf 1368215) (lf 900815593589293086) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 98417297588260) (lf 69825498701855) (lf 69825498701855)) (node (lf 68726792364093) (lf 8191345245313766752282) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375596059) (lf 1135023667417153620) (lf 6375596059) (lf 6375596059)) (node (lf 139101174472877) (lf 9372062974519473537064) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132933) (lf 7305550241306580729868) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260685) (lf 12617515068) (lf 3260685) (lf 3260685))) (node (node (lf 11745435815) (lf 1008898685709058088) (lf 11745435815) (lf 11745435815)) (node (lf 12027664488512300269574) (lf 109964048597056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 8560280119092047478796) (lf 16846266603) (lf 16846266603)) (node (lf 3211609) (lf 891820486949388356) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13356032135) (lf 107212853608476) (lf 13356032135) (lf 13356032135)) (node (lf 11215908654132681343016) (lf 7084333436405832597532) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9076798001593970114710) (lf 1044933529236733964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8707863079980758712334) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087519273092) (lf 1026927929504596020) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12953526425) (lf 6641602578033813061672) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194702) (lf 1112496871911751728) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089087) (lf 107763145932836) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552459918) (lf 1035953267949748324) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228341791) (lf 7896071249239915102252) (lf 4228341791) (lf 4228341791)) (node (lf 61029942616135) (lf 693631317019148300) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244321) (lf 130856648556636) (lf 3244321) (lf 3244321))) (node (node (lf 7046897705) (lf 1144008873553674284) (lf 7046897705) (lf 7046897705)) (node (lf 745539) (lf 1135012667536048192) (lf 745539) (lf 745539)) (node (lf 139104127639725) (lf 6493947546356924235790) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375461) (lf 8191345269503022563398) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286727) (lf 3391859) (lf 1062970466929311836) (lf 286727)) (node (lf 59926672416781) (lf 1008922874964869204) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 139651399532656) (lf 7449731087) (lf 7449731087)) (node (lf 140203773255855) (lf 738668412804562958) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 11610988677) (lf 1008898684836642856) (lf 11610988677) (lf 11610988677)) (node (lf 1532083) (lf 9371909845535072895004) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 891790799531458574) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 127553684439066) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 1035935129564659776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504365) (lf 9150449844055423057960) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504023779) (lf 135802840416324) (lf 15504023779) (lf 15504023779)) (node (lf 70927023743041) (lf 8707745998485074772004) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 55528357437477) (lf 1135043454868357240) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241712) (lf 7896071250339426730030) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129454243881) (lf 130851279847436) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522869) (lf 8560181059691454447664) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 1135043455740772472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 9150621013826612281444) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153393) (lf 8707655914397899292686) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11812323468) (lf 109964250415148) (lf 11812323468) (lf 11812323468)) (node (lf 93696104730989123072213014) (lf 900812295054360606) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 999897533902471194) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816747) (lf 8781496940485470027802) (lf 17114816747) (lf 17114816747))) (node (node (lf 12684861595) (lf 13422690371) (lf 12684861595) (lf 12684861595)) (node (lf 95509714830349899919622172) (lf 9150593959243499175976) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 107598678076773038304280644) (lf 1044957171353976926) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 122057602613296) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 837756402310529054) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221260487139394) (lf 9298023803242437673012) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835899561) (lf 8191237151226128269324) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 8781532987974186729532) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1613957) (lf 138551552573564) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715618958) (lf 8412471988117571960860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443416773) (lf 792710503654096908) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 8117459183229922230286) (lf 2056371) (lf 2056371))) (node (node (lf 14295474329) (lf 1026916381881040942) (lf 14295474329) (lf 14295474329)) (node (lf 1515577) (lf 9371729702649489375262) (lf 1515577) (lf 1515577)) (node (lf 123710025195735) (lf 12617932860) (lf 123710025195735) (lf 123710025195735)) (node (lf 139105067180221) (lf 990876589007536154) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6375858207) (lf 1117010368419266646) (lf 6375858207) (lf 6375858207)) (node (lf 139100905971869) (lf 8264925065921484406828) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108474179749) (lf 639588121490604044) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211535) (lf 127556503011396) (lf 3211535) (lf 3211535))) (node (node (lf 15503581351) (lf 1116985076766146600) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 8265096213702441074752) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 8560289126291302236172) (lf 1941613) (lf 1941613)) (node (lf 3178845) (lf 8781641078763290329156) (lf 3178845) (lf 3178845)))) (node (node (node (lf 145138219270148) (lf 774706006654812190) (lf 145138219270148) (lf 145138219270148)) (node (lf 11216124835161333661736) (lf 900818891990007836) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120967253) (lf 1071955127001006092) (lf 8120967253) (lf 8120967253)) (node (lf 16712114389) (lf 1044913187466313742) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 1144021519816441908) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 8264916056523206393896) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918370892693662) (lf 1112510066051481648) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578824415) (lf 127554355527716) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6510092319) (lf 1117018061242564708) (lf 6510092319) (lf 6510092319)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643271) (lf 7231862344203410636812) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457315) (lf 130856782774366) (lf 3457315) (lf 3457315))) (node (node (lf 101716705222821) (lf 1144013271600185396) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695939) (lf 9372081002112122585152) (lf 1695939) (lf 1695939)) (node (lf 138554371817644) (lf 8117261024846317568014) (lf 138554371817644) (lf 138554371817644)) (node (lf 3359079) (lf 990900778263347270) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 1071978765695696990) (lf 77978150488493595035746308)) (node (lf 59927477723149) (lf 1035951069798908000) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695887) (lf 1008923971792142422) (lf 1695887) (lf 1695887)) (node (lf 1144045712696787118) (lf 108861181181966) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 9961448981879698046982) (lf 1035935127954047016) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568025198314593337380) (lf 1026906484464451612) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 1112511163281424398) (lf 1810525) (lf 1810525)) (node (lf 136905708437736) (lf 7231916395095520575514) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1946378253) (lf 1116999922857476160) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860077) (lf 1026930677478359080) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504007331) (lf 1112518863621029958) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590849) (lf 8191246171619522560036) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88255274378863047984037892) (lf 1144052856904466556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304824) (lf 1144024268192858158) (lf 106115624304824) (lf 106115624304824)) (node (lf 66527500738601) (lf 8117360102938608271372) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359035) (lf 8560280138883256778800) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 105563317952576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 7084261378811794538524) (lf 61026184060967) (lf 61026184060967)) (node (lf 8043744303020015894674) (lf 1135033558256975974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 8117414147233648443406) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1728659) (lf 1026915282369413164) (lf 1728659) (lf 1728659)) (node (lf 1515671) (lf 9150341752166807830558) (lf 1515671) (lf 1515671)) (node (lf 1135030266232520916) (lf 12013830180) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846119099) (lf 8560172040397571784730) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 138551888470140) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399665325) (lf 1026913081534218280) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304034852) (lf 122057804218462) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211529) (lf 11812208688) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 963857191877132318) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 1135006070466281524) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129425576) (lf 882782501369053196) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211591) (lf 8191345264005464424508) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 878300893853155356) (lf 188423) (lf 188423)) (node (lf 35737416622125) (lf 6641602571436743295004) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 882803942651101196) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 8781541969884674048014) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147990661) (lf 1116999921649516590) (lf 12147990661) (lf 12147990661)) (node (lf 4362543145) (lf 1008916278297755678) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 16577691740) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664395965) (lf 999883788262293530) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014032031887) (lf 123154631360608) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697948) (lf 900818893063749676) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134705543946405) (lf 6936669403027247153164) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326223) (lf 120959567364166) (lf 3326223) (lf 3326223))) (node (node (lf 3288670247) (lf 864785696656195628) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 8412724209487914467392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792429613) (lf 8707908114877520871436) (lf 68726792429613) (lf 68726792429613)) (node (lf 3293533) (lf 8781650085962545086532) (lf 3293533) (lf 3293533)))) (node (node (node (lf 106507) (lf 954849991749959710) (lf 106507) (lf 106507)) (node (lf 106114751783081) (lf 900822190524940316) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794139) (lf 806229005224329230) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 7231862351899992031258) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 107214866874426) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559963) (lf 9150359772062875484200) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329693) (lf 882808893070671932) (lf 70925010329693) (lf 70925010329693)) (node (lf 1148555360443678910) (lf 7231916400593078714404) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1297089473536049180) (lf 1144039659006836836) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12819325087) (lf 1144024268058640428) (lf 12819325087) (lf 12819325087)) (node (lf 127008828350631) (lf 8560027917512914272268) (lf 127008828350631) (lf 127008828350631)) (node (lf 3326245) (lf 130857722298476) (lf 3326245) (lf 3326245))) (node (node (lf 828759099802173604) (lf 1008911879848591424) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794243) (lf 1117015866312949856) (lf 1794243) (lf 1794243)) (node (lf 69826572574823) (lf 8781343811501069385742) (lf 69826572574823) (lf 69826572574823)) (node (lf 3178861) (lf 8781695123058330501190) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 130304812916909) (lf 1035953268822163556) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040845519) (lf 9150621011627589025888) (lf 16040845519) (lf 16040845519)) (node (lf 70926084202605) (lf 129751902421006) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671480967) (lf 1135014319756378152) (lf 10671480967) (lf 10671480967)) (node (lf 12685090997) (lf 1144000075715706908) (lf 12685090997) (lf 12685090997)) (node (lf 12839492372788973043740) (lf 1112519959374577678) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 136905708339384) (lf 8560081968405024210970) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 51129237069837) (lf 116561655455828) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311925) (lf 1144024267790204968) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430972003) (lf 1044956071842349148) (lf 59930430972003) (lf 59930430972003)) (node (lf 70926621089889) (lf 8781641061171104284708) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 125905692565667) (lf 783712107270357020) (lf 125905692565667) (lf 125905692565667)) (node (lf 565315) (lf 9371954891426951331886) (lf 565315) (lf 565315)) (node (lf 13282196226605860028456) (lf 8781442889593360089100) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375425) (lf 8707863098672456384560) (lf 3375425) (lf 3375425)))) (node (node (node (lf 565253) (lf 117657945858134) (lf 565253) (lf 565253)) (node (lf 131403519221927) (lf 711654510547943452) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241820741) (lf 9372081032898448162936) (lf 6241820741) (lf 6241820741)) (node (lf 2007251) (lf 8781496933888400261134) (lf 2007251) (lf 2007251))) (node (node (lf 10537345171) (lf 107213927350316) (lf 10537345171) (lf 10537345171)) (node (lf 1466519) (lf 8264916051025648255006) (lf 1466519) (lf 1466519)) (node (lf 1135030266232471708) (lf 891811143516471332) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889492573) (lf 8191246166121964421146) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730829) (lf 1008922877850550356) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138605) (lf 1116985074618597416) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307497681093) (lf 5682236762817187397644) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326217) (lf 122058407919676) (lf 3326217) (lf 3326217))) (node (node (lf 3154452519) (lf 774711505085366312) (lf 3154452519) (lf 3154452519)) (node (lf 954873085387358340) (lf 1135017069743407162) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925227) (lf 8707754992490189996044) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 8707863105269526151228) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 109964250284060) (lf 10134610055) (lf 10134610055)) (node (lf 35737416605737) (lf 8264916049926136627228) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553951430) (lf 990890333708189708) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131093) (lf 8707854072781503954958) (lf 8121131093) (lf 8121131093))) (node (node (lf 954848893111255172) (lf 109963243511860) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416622761) (lf 8412724190796216795166) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 15570722920) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548161054572732) (lf 8781713113267584204826) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 122608365592719) (lf 1117015865977405536) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592315) (lf 8264979109117012951084) (lf 4362592315) (lf 4362592315)) (node (lf 9003056068993060733092) (lf 8191048000041778364428) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440925) (lf 13288603718) (lf 3440925) (lf 3440925))) (node (node (lf 3825541157) (lf 1008900884732313644) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 9371954901322555981888) (lf 15638012103) (lf 15638012103)) (node (lf 13429788191944845590572) (lf 1062926486464200716) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244383) (lf 1044942874280263748) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1171595) (lf 1116979578335592478) (lf 1171595) (lf 1171595)) (node (lf 11879686313) (lf 8265006121918684200988) (lf 11879686313) (lf 11879686313)) (node (lf 6241869851) (lf 12013649934) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 8707601877799440515098) (lf 991351) (lf 991351))) (node (node (lf 12349284502) (lf 109964048818240) (lf 12349284502) (lf 12349284502)) (node (lf 9224227824150620029082) (lf 783718701655769128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838175) (lf 990899682174271556) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841401) (lf 8707655926492527198244) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6644080675) (lf 1135033563021803622) (lf 6644080675) (lf 6644080675)) (node (lf 17114325151) (lf 9150593961442522431532) (lf 17114325151) (lf 17114325151)) (node (lf 9076843046387410583718) (lf 96766418878476) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178801) (lf 7305793455477668479024) (lf 3178801) (lf 3178801))) (node (node (lf 1044936280432255142) (lf 1144019868669952064) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1925259) (lf 125357748256868) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567834702) (lf 6936714440123032567822) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3309933) (lf 8560289170271767347292) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 8781695135152958406748) (lf 155653)) (node (lf 59926672416805) (lf 138551888117884) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302181903) (lf 1144040762612105318) (lf 5302181903) (lf 5302181903)) (node (lf 131407411994799) (lf 8560027918612425900046) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1206988891270258698) (lf 878307491728326696) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 483379) (lf 1135017067730141212) (lf 483379) (lf 483379)) (node (lf 14832853147) (lf 882803942785318926) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 108861986488346) (lf 2089207) (lf 2089207))) (node (node (lf 102815008792731) (lf 1008913531800387648) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026797) (lf 7896071247040891846696) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101321437) (lf 1112518863486812228) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808609) (lf 7305793448880598712356) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1351717) (lf 138551552344176) (lf 1351717) (lf 1351717)) (node (lf 8657575997) (lf 9372062976718496792620) (lf 8657575997) (lf 8657575997)) (node (lf 66527500755045) (lf 122055186694156) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391797) (lf 882802292578353200) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 130304812884109) (lf 136349643374704) (lf 130304812884109) (lf 130304812884109)) (node (lf 1843401) (lf 9372063005305799114848) (lf 1843401) (lf 1843401)) (node (lf 70926084186217) (lf 8117360104038119899150) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171597) (lf 837764098019508268) (lf 1171597) (lf 1171597)) (node (lf 9002857885867424759972) (lf 6420223629252828135454) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053766869) (lf 846775146571595802) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599019) (lf 8117414153830718210074) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 125357748936804) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 9150548923247225389096) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731139018789) (lf 1112519964609069148) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162371) (lf 107763951239216) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063557) (lf 85772108431388) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 9297996781644673400884) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 8781496932788888633356) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 7305793462074738245692) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 10201686128) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731410598) (lf 7084306414808068325404) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134705007206597) (lf 1112479277309526028) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023603) (lf 8707745986390446866446) (lf 2023603) (lf 2023603))) (node (node (lf 14295670931) (lf 1144021519279570988) (lf 14295670931) (lf 14295670931)) (node (lf 2023591) (lf 8264925058224903012382) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 135800692932644) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419804) (lf 8560280126788628873242) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2080563215) (lf 1008923977362178134) (lf 2080563215) (lf 2080563215)) (node (lf 139101174472861) (lf 9372080988917983051816) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307766132901) (lf 8190993956846249820172) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293453) (lf 108864805060676) (lf 3293453) (lf 3293453))) (node (node (lf 11342766215) (lf 1026913084218572840) (lf 11342766215) (lf 11342766215)) (node (lf 12027736546106338197510) (lf 1117002671636545600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943843) (lf 8707854071681992327180) (lf 16040943843) (lf 16040943843)) (node (lf 3227993) (lf 8191345268403510935620) (lf 3227993) (lf 3227993)))) (node (node (node (lf 891803995751956615) (lf 1116999920441557020) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11216124826914795126824) (lf 783712104586002460) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510272597) (lf 1112516660705427468) (lf 6510272597) (lf 6510272597)) (node (lf 7852433461) (lf 999877191192526862) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 107214464221236) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 7084324435803647606824) (lf 16711688377) (lf 16711688377)) (node (lf 8265145767599913156766) (lf 891809487940640816) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023726687) (lf 108862657576996) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 999903581552427150) (lf 1035953271707844708) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341883) (lf 8265006130714777223212) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 90169349013516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 14764998748) (lf 3277089) (lf 3277089))) (node (node (lf 89464347826477860678582308) (lf 1008901984243941422) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 876611) (lf 1144019866925006912) (lf 876611) (lf 876611)) (node (lf 139104127590573) (lf 6936669404126758780942) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391845) (lf 8560280150977884684358) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548871) (lf 3424627) (lf 8707908159957497610334) (lf 548871)) (node (lf 33538124849165) (lf 1117009266021957716) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695943) (lf 1135043458961997944) (lf 1695943) (lf 1695943)) (node (lf 1144045712696983758) (lf 96766553096206) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11611119757) (lf 1008913530189774888) (lf 11611119757) (lf 11611119757)) (node (lf 1466531) (lf 1008892085954936860) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 1112497969141694478) (lf 14698569883) (lf 14698569883)) (node (lf 8658034793) (lf 129752707727386) (lf 8658034793) (lf 8658034793))) (node (node (lf 8043618171440365453450) (lf 105562445316160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 9298023796645367906344) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772459235) (lf 1112510067527876678) (lf 15772459235) (lf 15772459235)) (node (lf 70927023611969) (lf 8781532974780047196196) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528894308389) (lf 1135043458626453624) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421873) (lf 8265006131814288850990) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500754985) (lf 9396289548) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359031) (lf 8707755012281399296048) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3309953) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025420) (lf 6198817663272125448220) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698586323) (lf 1117018059967430756) (lf 14698586323) (lf 14698586323)) (node (lf 13577312605488510992432) (lf 8781442890692871716878) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 954857688331354156) (lf 1204243) (lf 1204243)) (node (lf 1515699) (lf 8264898036627138740254) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 1044933530176258074) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816731) (lf 7305793443383040573466) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832345243) (lf 13423370352) (lf 14832345243) (lf 14832345243)) (node (lf 106115557187757) (lf 9298167911833444024360) (lf 106115557187757) (lf 106115557187757)) (node (lf 107598678076773038304280612) (lf 1112516666208354398) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 127555160834096) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436549) (lf 864778000074801182) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459212463387459588) (lf 1135017069340753972) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108474212521) (lf 8560172032700990390284) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293509) (lf 882808889648119868) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 878288799225069596) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 756690506821730332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364932) (lf 792710508217499660) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859795) (lf 8191246159524894654478) (lf 1859795) (lf 1859795))) (node (node (lf 12147957893) (lf 1026927929101942830) (lf 12147957893) (lf 12147957893)) (node (lf 4362543157) (lf 900825489194090526) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862875) (lf 13154803780) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067049149) (lf 8560289133987883630618) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52228882915343) (lf 1135024766928781398) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905906333) (lf 783720900679024684) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079493) (lf 6051225687487578062860) (lf 134706081079493) (lf 134706081079493)) (node (lf 3244303) (lf 129755526299716) (lf 3244303) (lf 3244303))) (node (node (lf 15503515783) (lf 1144006674530418728) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489772093634) (lf 954868681635692608) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930661) (lf 8707863078881247084556) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195229) (lf 990899678751719492) (lf 3195229) (lf 3195229)))) (node (node (node (lf 145138219270148) (lf 810734803673841694) (lf 145138219270148) (lf 145138219270148)) (node (lf 97318524526761) (lf 8264952078723155656732) (lf 97318524526761) (lf 97318524526761)) (node (lf 189122443133012) (lf 1112519959240359948) (lf 189122443133012) (lf 189122443133012)) (node (lf 16712114357) (lf 1062927585975828494) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893319) (lf 878307492936286266) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 8412490009113151242280) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 1112511165563125808) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824383) (lf 129753378816036) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6510092317) (lf 1117018065000661092) (lf 6510092317) (lf 6510092317)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777095) (lf 7305649320498383061004) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 14899216478) (lf 3195173) (lf 3195173))) (node (node (lf 128104984289445) (lf 864793393237590074) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794255) (lf 1144030867007455316) (lf 1794255) (lf 1794255)) (node (lf 1135037413930598572) (lf 8191048001141289992206) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3408231) (lf 8707863110767084290118) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1062977063999078504) (lf 1106053)) (node (lf 103915728511141) (lf 123155503775840) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 1026943867859796064) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712428351662) (lf 120955809267726) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9961593097067773902854) (lf 107213658914856) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11363716799950966136882) (lf 9150611967044938924060) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839492374438441861204) (lf 1044933529370951694) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1121531563521933496) (lf 7305703371390492999706) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093878299) (lf 1135012668542779456) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860061) (lf 1035937876733116456) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772442787) (lf 108863664685126) (lf 15772442787) (lf 15772442787)) (node (lf 70926889525345) (lf 891802894763343908) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 95119098552483) (lf 711654513232298012) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115624304816) (lf 1008901981559586862) (lf 106115624304816) (lf 106115624304816)) (node (lf 66528037642281) (lf 8191147079233580695564) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 8707854091473201627184) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 107215269855296) (lf 1089541) (lf 1089541)) (node (lf 61027123601455) (lf 900806797361922076) (lf 61027123601455) (lf 61027123601455)) (node (lf 1744981) (lf 1135043453861691504) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 8191201123528620867598) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 1026927928967725100) (lf 10403111059) (lf 10403111059)) (node (lf 2023609) (lf 6420241643651337650206) (lf 2023609) (lf 2023609)) (node (lf 1008927827197329564) (lf 16577232932) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9372081034554964132026) (lf 8707745992987516633114) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12684861581) (lf 139651399639166) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021045) (lf 9150611973642008690728) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132963) (lf 127555362357352) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227913) (lf 107764756545596) (lf 3227913) (lf 3227913))) (node (node (lf 8412526037914533249156) (lf 1008893188150919198) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111478853765) (lf 900825491073138746) (lf 117111478853765) (lf 117111478853765)) (node (lf 1049465172316979368) (lf 8117459182130410602508) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227975) (lf 8560280145480326545468) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 837755301926486044) (lf 319495) (lf 319495)) (node (lf 35737416622121) (lf 6862963500321660567580) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631447) (lf 1112496869495832588) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 891790800135438350) (lf 2007157) (lf 2007157))) (node (node (lf 14295474309) (lf 1135014320159031342) (lf 14295474309) (lf 14295474309)) (node (lf 8120705081) (lf 1026930676807270430) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862863) (lf 14898937907) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104127525053) (lf 8707908122574102265882) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122606218076303) (lf 123152819290179) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401632412) (lf 9297969755648862617644) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9003074085041039229124) (lf 7231817308207136849932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162395) (lf 122059079008326) (lf 3162395) (lf 3162395))) (node (node (lf 7046766631) (lf 109962706747436) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 1008911877164236864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 8781695091172493295628) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342685) (lf 999906878006476868) (lf 3342685) (lf 3342685)))) (node (node (node (lf 122891) (lf 1008893187278503966) (lf 122891) (lf 122891)) (node (lf 11879702697) (lf 8264979100320919928860) (lf 11879702697) (lf 11879702697)) (node (lf 6376104027) (lf 806234502782550030) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 7305649328194964455450) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 1116999922454822970) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393243) (lf 9297933724652820332584) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338141) (lf 990895284127760444) (lf 6510338141) (lf 6510338141)) (node (lf 1148555360443547838) (lf 7305703376888051138596) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 158336117375006) (lf 1144039662764933220) (lf 158336117375006) (lf 158336117375006)) (node (lf 17114325179) (lf 8265105209906579554348) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 8707601870102859120652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375401) (lf 15838740588) (lf 3375401) (lf 3375401))) (node (node (lf 8560118009301034123428) (lf 105563317731392) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925315) (lf 1135030264822464608) (lf 1925315) (lf 1925315)) (node (lf 62129856897071) (lf 693632416530776078) (lf 62129856897071) (lf 62129856897071)) (node (lf 3195245) (lf 1044943973791891526) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 125354527031396) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972559) (lf 1117015860944175200) (lf 14966972559) (lf 14966972559)) (node (lf 62129856946225) (lf 130851414065166) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222791) (lf 1144021519011135528) (lf 11745222791) (lf 11745222791)) (node (lf 12416622757) (lf 9298275991627431346204) (lf 12416622757) (lf 12416622757)) (node (lf 12839492374438441811996) (lf 78073915924494) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523849851) (lf 8707655920994969059354) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384569883) (lf 117661167083606) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221912093) (lf 7896161319033439420456) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930162520133) (lf 1112516666074136668) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926621089857) (lf 8781713118765142343716) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 125906229436579) (lf 837755302798901276) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 1135002771931398190) (lf 581699) (lf 581699)) (node (lf 136904835916005) (lf 7231970430594467725324) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408193) (lf 8781650074967428808752) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 123155503997024) (lf 2483134469) (lf 2483134469)) (node (lf 131404458762415) (lf 9150296715071022415900) (lf 131404458762415) (lf 131404458762415)) (node (lf 7852499029) (lf 806222408020246540) (lf 7852499029) (lf 7852499029)) (node (lf 2007219) (lf 7305793436785970806798) (lf 2007219) (lf 2007219))) (node (node (lf 12147957907) (lf 1116987274916986924) (lf 12147957907) (lf 12147957907)) (node (lf 1564839) (lf 774706004842872862) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 990890335318802468) (lf 1826911) (lf 1826911)) (node (lf 70926889492541) (lf 8707755000186771390490) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 990895282651873420) (lf 1026937272601968724) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138589) (lf 1134999473396514856) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681061) (lf 78074720927756) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178765) (lf 127555966140476) (lf 3178765) (lf 3178765))) (node (node (lf 6912548903) (lf 109962438311976) (lf 6912548903) (lf 6912548903)) (node (lf 1026930679425286276) (lf 1144024268998164538) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 8781541968785162420236) (lf 7449976939) (lf 7449976939)) (node (lf 3162443) (lf 8191246189211708604484) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208351879) (lf 1026906486276390940) (lf 11208351879) (lf 11208351879)) (node (lf 62125695672361) (lf 774704905331245084) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553951382) (lf 1112510063635562508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 8781641049076476379150) (lf 8121131061) (lf 8121131061))) (node (node (lf 954862087519273106) (lf 109964250480692) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622745) (lf 1008893185466564638) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099679) (lf 16577822828) (lf 122610245099679) (lf 122610245099679)) (node (lf 1139548160517701820) (lf 1071941382300352538) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 855771350710796430) (lf 1135030260728823904) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 9150422824656682041388) (lf 4362592303) (lf 4362592303)) (node (lf 9003074083391570215076) (lf 8559982881516640485388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440927) (lf 122060555403356) (lf 3440927) (lf 3440927))) (node (node (lf 7046766629) (lf 1026915283241828396) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1026926275673751616) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314358828) (lf 1071933685718958092) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3277151) (lf 8781713136357328388164) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1269899) (lf 1116999920575774750) (lf 1269899) (lf 1269899)) (node (lf 12953460909) (lf 864776897878818844) (lf 12953460909) (lf 12953460909)) (node (lf 6376087579) (lf 9530433550) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 738675009874329626) (lf 1040503) (lf 1040503))) (node (node (lf 1269787) (lf 109964250579008) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450842) (lf 7084360464600666636328) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838173) (lf 999906881429028932) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841393) (lf 8781442902787499622436) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10699552943005363372067) (lf 1144040762276560998) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1581121) (lf 9371954890327439704108) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 103363488743436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211569) (lf 8191237171017337569328) (lf 3211569) (lf 3211569))) (node (node (lf 1044936280432255140) (lf 116561655562324) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1053962173398139018) (lf 1117018065336205412) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 110621361578709332567834670) (lf 7231862345302922264590) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3342701) (lf 8707863122861712195676) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 1044956068419797084) (lf 548869)) (node (lf 33538393350157) (lf 139651399745662) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449862223) (lf 136352864600176) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 8707601871202370748430) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887652997285959254020) (lf 109964250382376) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 417827) (lf 1144024266984898588) (lf 417827) (lf 417827)) (node (lf 14967070931) (lf 882783600276701198) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 120956614574106) (lf 2023655) (lf 2023655))) (node (node (lf 6862900449933387776138) (lf 1026926277485690944) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026781) (lf 8265006128515753967656) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101313244) (lf 1112519962998456388) (lf 15101313244) (lf 15101313244)) (node (lf 70927023808577) (lf 8117450188125295378468) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528088969251) (lf 139647305891952) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362543153) (lf 900825490267832366) (lf 4362543153) (lf 4362543153)) (node (lf 57731273498665) (lf 127552744914956) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424565) (lf 8117459201921619902512) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 846773498580074636) (lf 138548666663024) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15034073288) (lf 9372081019704308629600) (lf 15034073288) (lf 15034073288)) (node (lf 62129722695729) (lf 8191147080333092323342) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1450127) (lf 878304193461829676) (lf 1450127) (lf 1450127)) (node (lf 466983) (lf 6641584558137745408030) (lf 466983) (lf 466983)) (node (lf 121510733455517) (lf 882803943590625306) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599003) (lf 8560136011600552755226) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164998020038606860) (lf 126457260105830) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723570810909) (lf 8412724196293774934056) (lf 68723570810909) (lf 68723570810909)) (node (lf 64328745918501) (lf 120958292590684) (lf 64328745918501) (lf 64328745918501)) (node (lf 3252619) (lf 108863462883376) (lf 3252619) (lf 3252619))) (node (node (lf 125906229469349) (lf 774706007527227422) (lf 125906229469349) (lf 125906229469349)) (node (lf 1859779) (lf 8265006135112823734324) (lf 1859779) (lf 1859779)) (node (lf 128108608430249) (lf 7305793435686459179020) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195205) (lf 8117450201319434911804) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 136349643530360) (lf 13221601413) (lf 13221601413)) (node (lf 1071953480082833550) (lf 900812294920142876) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832804037) (lf 12013633548) (lf 14832804037) (lf 14832804037)) (node (lf 2056419) (lf 8781532962685419290638) (lf 2056419) (lf 2056419))) (node (node (lf 10537345157) (lf 878307492130979886) (lf 10537345157) (lf 10537345157)) (node (lf 2023575) (lf 783713204097630238) (lf 2023575) (lf 2023575)) (node (lf 105784551419033653416149022) (lf 12013928496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658288700) (lf 8707854079378573721626) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4228112399) (lf 1026938372113596502) (lf 4228112399) (lf 4228112399)) (node (lf 103915996946589) (lf 7084333445201925619756) (lf 103915996946589) (lf 103915996946589)) (node (lf 134705812644037) (lf 8559928838321111941132) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326221) (lf 120959433146436) (lf 3326221) (lf 3326221))) (node (node (lf 15503532199) (lf 1035920283473330216) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 1135017070146060352) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846282987) (lf 8781641047976964751372) (lf 16846282987) (lf 16846282987)) (node (lf 3277145) (lf 8560280149878373056580) (lf 3277145) (lf 3277145)))) (node (node (node (lf 145138219270148) (lf 1134992877333479452) (lf 145138219270148) (lf 145138219270148)) (node (lf 11216124835161333678124) (lf 6862999529118679597084) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120885333) (lf 1062947927746248716) (lf 8120885333) (lf 8120885333)) (node (lf 16980582645) (lf 8707908115977032499214) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080563219) (lf 1116999922052169780) (lf 2080563219) (lf 2080563219)) (node (lf 12416524441) (lf 900814494748737576) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194654) (lf 891809491229130800) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747966) (lf 120957285662756) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4362330141) (lf 125353654616164) (lf 4362330141) (lf 4362330141)) (node (lf 8523341871) (lf 864785693971841068) (lf 8523341871) (lf 8523341871)) (node (lf 108203214755541699262988326) (lf 6493992581253686394892) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293473) (lf 127558247841886) (lf 3293473) (lf 3293473))) (node (node (lf 128104447402149) (lf 864790094702706740) (lf 128104447402149) (lf 128104447402149)) (node (lf 876635) (lf 9298276011418640646208) (lf 876635) (lf 876635)) (node (lf 138554371817700) (lf 7231817309306648477710) (lf 138554371817700) (lf 138554371817700)) (node (lf 3457381) (lf 8707854103567829532742) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3473779) (lf 1044957167931424862) (lf 548883)) (node (lf 59927477723173) (lf 1008923974476496982) (lf 59927477723173) (lf 59927477723173)) (node (lf 1827023) (lf 1144050658216755320) (lf 1827023) (lf 1827023)) (node (lf 1144045712696983726) (lf 103363622961166) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 774704907278172292) (lf 1026913083346157608) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466515) (lf 9150593952646429409308) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 990890333842407438) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950943288) (lf 130852219371546) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618172539877081226) (lf 107215269527616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 9371810772940340330536) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789603) (lf 1044943977214443590) (lf 15369789603) (lf 15369789603)) (node (lf 70926889590897) (lf 882795695508586532) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 55528894341157) (lf 1144050654123114616) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305118384) (lf 109962840637486) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66528037642341) (lf 7231916387398939181068) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408183) (lf 8781541988576371720240) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 13422911555) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 6346391615862070296604) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698602707) (lf 1135032458745348196) (lf 14698602707) (lf 14698602707)) (node (lf 1007733) (lf 7231970431693979353102) (lf 1007733) (lf 1007733))) (node (node (lf 1237139) (lf 1008900883859898412) (lf 1237139) (lf 1237139)) (node (lf 1564857) (lf 8412471989217083588638) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 1062947928685772826) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816699) (lf 8117450182627737239578) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914386186381) (lf 136352864755832) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 9371954888128416448552) (lf 106115557187741) (lf 106115557187741)) (node (lf 107598382910851810972958756) (lf 1062971569863491678) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3383707) (lf 129754184122416) (lf 3383707) (lf 3383707))) (node (node (lf 6641602578041397330052) (lf 109961767223326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1459221259480481796) (lf 1144024268595511348) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835670185) (lf 8707745985290935238668) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342661) (lf 8560181066288524214332) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 878294296783290396) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 9150341751067296202780) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1112485874379390988) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 8560181040999756775438) (lf 1859763) (lf 1859763))) (node (node (lf 14295441541) (lf 1035935128356700206) (lf 14295441541) (lf 14295441541)) (node (lf 3825639465) (lf 8265006123018195828766) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195679) (lf 16577495108) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664527069) (lf 8707863086577828479002) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572064459407374) (lf 1026943869671735392) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7084401006900703232156) (lf 6862999537914772619308) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079461) (lf 84671790792716) (lf 134706081079461) (lf 134706081079461)) (node (lf 3260687) (lf 130855037943876) (lf 3260687) (lf 3260687))) (node (node (lf 1384489) (lf 810742501127651372) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 8265105220901695832128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722662957) (lf 8781650055176219508748) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244381) (lf 8560289157077627813956) (lf 3244381) (lf 3244381)))) (node (node (node (lf 17717067782) (lf 837756401438113822) (lf 17717067782) (lf 17717067782)) (node (lf 106114751783085) (lf 9297969746852769595420) (lf 106114751783085) (lf 106114751783085)) (node (lf 189124053827670) (lf 98415686975500) (lf 189124053827670) (lf 189124053827670)) (node (lf 16980549861) (lf 90170288537626) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 1008913531397734458) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751533025091634) (lf 8486276985408123666472) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1843297) (lf 1112516663121346608) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 130852890460196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 158333969612828) (lf 1135032459752079460) (lf 158333969612828) (lf 158333969612828)) (node (lf 17114341567) (lf 109962706419756) (lf 17114341567) (lf 17114341567)) (node (lf 128108608413863) (lf 8117306059743079727116) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 129757942218856) (lf 3227941) (lf 3227941))) (node (node (lf 128105521160357) (lf 1008908581313708090) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925327) (lf 117661166862422) (lf 1925327) (lf 1925327)) (node (lf 138554371768492) (lf 8559982882616152113166) (lf 138554371768492) (lf 138554371768492)) (node (lf 3457383) (lf 8781650087062056714310) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1071986462277091436) (lf 1138821)) (node (lf 97318390243469) (lf 1117015863091724384) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 9150612004428334268512) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 122055320911886) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9961593105863866925062) (lf 1116985075893731368) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11363716797751741530148) (lf 1116978477548830748) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12839366271999406669852) (lf 1112516660839645198) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905708437688) (lf 8117360110635189665818) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6241361947) (lf 1135014321366990912) (lf 6241361947) (lf 6241361947)) (node (lf 35738221977645) (lf 109962437984296) (lf 35738221977645) (lf 35738221977645)) (node (lf 8634112179769926238370) (lf 135802974634054) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889525313) (lf 8191345250811324891172) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 125905424130211) (lf 756690509506084892) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115624272048) (lf 9150593962542034059310) (lf 106115624272048) (lf 106115624272048)) (node (lf 13282196226605860044900) (lf 8560081960708442816524) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309885) (lf 8781641067768174051376) (lf 3309885) (lf 3309885)))) (node (node (node (lf 106501) (lf 13423018123) (lf 106501) (lf 106501)) (node (lf 61026184060943) (lf 7895918118056491204636) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820755) (lf 1144050653250650224) (lf 6241820755) (lf 6241820755)) (node (lf 2056437) (lf 8560136005003482988558) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 1035935128222482476) (lf 14161207443) (lf 14161207443)) (node (lf 1564851) (lf 7084324430306089467934) (lf 1564851) (lf 1564851)) (node (lf 1135030266232520860) (lf 882803944261713956) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 8781532969282489057306) (lf 2072701) (lf 2072701))) (node (node (lf 14832345229) (lf 139651400097918) (lf 14832345229) (lf 14832345229)) (node (lf 103916399599773) (lf 1035920280788975656) (lf 103916399599773) (lf 103916399599773)) (node (lf 128108474425541) (lf 135805256335464) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260681) (lf 108864268189756) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113556504708) (lf 1116979579208007710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571875973) (lf 8265006138411358617658) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117020816129196200) (lf 8191246158425383026700) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3260743) (lf 8707854098070271393852) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 878307490923020316) (lf 581639) (lf 581639)) (node (lf 62125695688745) (lf 7084324429206577840156) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211661586583) (lf 891811141905858572) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 8191345238716696985614) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295670941) (lf 1144021519413788718) (lf 14295670941) (lf 14295670941)) (node (lf 8120639529) (lf 1035937876062027806) (lf 8120639529) (lf 8120639529)) (node (lf 123710025097375) (lf 14899142750) (lf 123710025097375) (lf 123710025097375)) (node (lf 1139548161054703836) (lf 8781695098869074690074) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 122608365592731) (lf 123158389456992) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298010295745849426076) (lf 7084387488397454164012) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9003074085041039229092) (lf 7305604284502109274124) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195163) (lf 127556637229126) (lf 3195163) (lf 3195163))) (node (node (lf 3288670245) (lf 954857689203769388) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 9150593972437638709312) (lf 13490512069) (lf 13490512069)) (node (lf 13429734148749317144620) (lf 1044912087954685964) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162463) (lf 8707908145663846449220) (lf 3162463) (lf 3162463)))) (node (node (node (lf 221195) (lf 1035914785042776094) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 9297996768450533867548) (lf 12953460911) (lf 12953460911)) (node (lf 6241869907) (lf 1112479277443743758) (lf 6241869907) (lf 6241869907)) (node (lf 16443547829) (lf 8117306067439661121562) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429708439) (lf 1135009370007896122) (lf 14429708439) (lf 14429708439)) (node (lf 855787295844221082) (lf 900815594260381736) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838175) (lf 891820490371940420) (lf 8657838175) (lf 8657838175)) (node (lf 1148553160883421374) (lf 8117360116132747804708) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 158336117375004) (lf 126456924340326) (lf 158336117375004) (lf 158336117375004)) (node (lf 12819226783) (lf 9371909854331165917228) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 8781388846397831544844) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457321) (lf 15972958318) (lf 3457321) (lf 3457321))) (node (node (lf 1044931881915957412) (lf 1116998270905679936) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1925339) (lf 1144037464077221984) (lf 1925339) (lf 1925339)) (node (lf 69826572574767) (lf 90169483231246) (lf 69826572574767) (lf 69826572574767)) (node (lf 3244397) (lf 8781713137456840015942) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 1117018062114979940) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714383) (lf 1135030259722092640) (lf 16040714383) (lf 16040714383)) (node (lf 70926084202601) (lf 9530507278) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 11745353871) (lf 878297596391964716) (lf 11745353871) (lf 11745353871)) (node (lf 16443187381) (lf 9372062967922403770396) (lf 16443187381) (lf 16443187381)) (node (lf 123709890978005) (lf 98415821193230) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615675) (lf 8781442897289941483546) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878285) (lf 117661167542358) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311917) (lf 8265096200508301541416) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930162520101) (lf 1062970470351863900) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926620958785) (lf 1062939680603734052) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 99517413531813) (lf 864776900563173404) (lf 99517413531813) (lf 99517413531813)) (node (lf 811075) (lf 7084387492795500675124) (lf 811075) (lf 811075)) (node (lf 128108608659657) (lf 7305757406889440149516) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440961) (lf 8707908134668730171440) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 123158389784672) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221903) (lf 9371657643955939688476) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330785989) (lf 806229005090111500) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056439) (lf 8117450176030667472910) (lf 2056439) (lf 2056439))) (node (node (lf 14295441555) (lf 1116999921515298860) (lf 14295441555) (lf 14295441555)) (node (lf 1564823) (lf 9371720695450234617886) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 1112510065246175268) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889361469) (lf 8781541976481743814682) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1302559) (lf 116561319690324) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 1144006672785473576) (lf 139101174472885) (lf 139101174472885)) (node (lf 125909316706469) (lf 6936615359831718608908) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195149) (lf 129754989428796) (lf 3195149) (lf 3195149))) (node (node (lf 6912598055) (lf 954855490180513832) (lf 6912598055) (lf 6912598055)) (node (lf 1026937276495052932) (lf 963880284305670208) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 891789700623810572) (lf 16040960235) (lf 16040960235)) (node (lf 3195211) (lf 8707755023276515573828) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355835527) (lf 1026927927893983260) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446957) (lf 9150359765465805717532) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108003719927611542) (lf 999897532962947084) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566549) (lf 990869991937769486) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250788484) (lf 1008913530995081268) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16711622837) (lf 9150593953745941037086) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612319) (lf 2023552) (lf 140202699612319) (lf 140202699612319)) (node (lf 9335178535360133824700) (lf 96768029491236) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999886538786652302) (lf 1135030264486920288) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 9297996777246626889772) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041038983332) (lf 8707556834106585333772) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178785) (lf 127558113624156) (lf 3178785) (lf 3178785))) (node (node (lf 3825606697) (lf 94568201453612) (lf 3825606697) (lf 3825606697)) (node (lf 127556839325892) (lf 1035933474928508992) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127639781) (lf 6051225688587089690638) (lf 139104127639781) (lf 139104127639781)) (node (lf 3318163) (lf 1062957272789778500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 774711504212951080) (lf 1155085) (lf 1155085)) (node (lf 12953460905) (lf 9150449837458353291292) (lf 12953460905) (lf 12953460905)) (node (lf 14967087323) (lf 16577052686) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 96767358402586) (lf 974951) (lf 974951))) (node (node (lf 32437673631771) (lf 954870336271843392) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 810740299420041256) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794717) (lf 1044942877702815812) (lf 794717) (lf 794717)) (node (lf 70927023841377) (lf 7231970443788607258660) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11208532131) (lf 136348770959472) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 1116987273641852972) (lf 4362592305) (lf 4362592305)) (node (lf 9076870067985174806694) (lf 107761535320076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244337) (lf 8560172052492199690288) (lf 3244337) (lf 3244337))) (node (node (lf 1417261) (lf 123158725328992) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1144039663100477540) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 7305649321597894688782) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3162479) (lf 8781650099156684619868) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155655) (lf 3359091) (lf 8781713149551467921500) (lf 155655)) (node (lf 59927477755949) (lf 963886878691082324) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989263) (lf 138551887888496) (lf 6375989263) (lf 6375989263)) (node (lf 140203773452463) (lf 8781388847497343172622) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537246853) (lf 954855489308098600) (lf 10537246853) (lf 10537246853)) (node (lf 1482931) (lf 8265105201110486532124) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 891790796242968590) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 122056126218266) (lf 2023639) (lf 2023639))) (node (node (lf 8043492070650799079562) (lf 1026927930309902400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311931) (lf 864783494948585512) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 107764153057348) (lf 6913040483) (lf 6913040483)) (node (lf 70927023743073) (lf 8191237164420267802660) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 29140078370853) (lf 139651063988336) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575985) (lf 7822284274044454305838) (lf 8657575985) (lf 8657575985)) (node (lf 66528037642343) (lf 129751768203276) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473717) (lf 8191246178216592326704) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 1062952877965025444) (lf 139648178307184) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5839167571) (lf 1035953266137808996) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186161) (lf 8560081961807954444302) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1450125) (lf 878307491996762156) (lf 1450125) (lf 1450125)) (node (lf 516135) (lf 7084306415907579953182) (lf 516135) (lf 516135)) (node (lf 139103053766813) (lf 990890334647713818) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598971) (lf 8707709964190497603610) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361549) (lf 13422911600) (lf 10537361549) (lf 10537361549)) (node (lf 68723570745373) (lf 1008898683024703528) (lf 68723570745373) (lf 68723570745373)) (node (lf 59930162274341) (lf 135804451029084) (lf 59930162274341) (lf 59930162274341)) (node (lf 3318163) (lf 120958090969136) (lf 3318163) (lf 3318163))) (node (node (lf 125905424130181) (lf 810734804546256926) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 864790092018352180) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 8117450174931155845132) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 8560172059089269456956) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1351813) (lf 136352529318008) (lf 1351813) (lf 1351813)) (node (lf 1071961176731410574) (lf 8264898035527627112476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16443482325) (lf 16577036300) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 882783600880680974) (lf 2056403) (lf 2056403))) (node (node (lf 12147990681) (lf 109964250431534) (lf 12147990681) (lf 12147990681)) (node (lf 9076653869361316282518) (lf 9297942726354516951070) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 16577331248) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067180253) (lf 8781641055673546145818) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6375596047) (lf 117660831318102) (lf 6375596047) (lf 6375596047)) (node (lf 139100905971885) (lf 900815594528817196) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644005) (lf 8707502790911056789516) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162383) (lf 122058944790596) (lf 3162383) (lf 3162383))) (node (node (lf 15503515811) (lf 92369178198056) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520135) (lf 1144024269400817728) (lf 127007083520135) (lf 127007083520135)) (node (lf 1126030764565946594) (lf 990868892426141708) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3342681) (lf 8707854102468317904964) (lf 3342681) (lf 3342681)))) (node (node (node (lf 17716789252) (lf 1135014318951071772) (lf 17716789252) (lf 17716789252)) (node (lf 11216124835161333678120) (lf 7084360458003596869660) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120967255) (lf 1112518859728715788) (lf 8120967255) (lf 8120967255)) (node (lf 16712114405) (lf 8781695092272004923406) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 1135014320561684532) (lf 10268893331) (lf 10268893331)) (node (lf 16711622825) (lf 7822194198753371848744) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161129118) (lf 1112497971423395888) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634616894) (lf 122056797306916) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6509813789) (lf 125357412712548) (lf 6509813789) (lf 6509813789)) (node (lf 12953575611) (lf 9150449846254446313516) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777123) (lf 6936714439023520940044) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326241) (lf 129757271130206) (lf 3326241) (lf 3326241))) (node (node (lf 128104984289447) (lf 1116991673835913268) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175328519692063621130) (lf 9372062987713613070400) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 130307833233580) (lf 7305604285601620901902) (lf 130307833233580) (lf 130307833233580)) (node (lf 3539301) (lf 8781641079862801956934) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 8781713150650979549278) (lf 548899)) (node (lf 59926403915789) (lf 1117010365533585494) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958095) (lf 1144052857240010876) (lf 1958095) (lf 1958095)) (node (lf 1076488969238724782) (lf 107761669537806) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1171471) (lf 1026927928699289640) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9371954881531346681884) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 999897533097164814) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 10335813658) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 1116998270033264704) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 1008916278968844328) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772475619) (lf 1112516664597741638) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590881) (lf 8117459195324550135844) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88253503491431971867082756) (lf 1144050657881211000) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869299194305118384) (lf 1117002670428586030) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129454227497) (lf 7305703363693911605260) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424567) (lf 8191345257408394657840) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 86871620280350) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 6420178592157042720796) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1117019159479058534) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 7305757407988951777294) (lf 958563) (lf 958563))) (node (node (lf 1269907) (lf 1008913530458210348) (lf 1269907) (lf 1269907)) (node (lf 1515687) (lf 756691606333358110) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 98416626499610) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 8191237158922709663770) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 136352865214584) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472891) (lf 8486529186987256873000) (lf 139101174472891) (lf 139101174472891)) (node (lf 107598678058756990325784612) (lf 1071978769118249054) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178761) (lf 130853695766576) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113757855906) (lf 954849992622374942) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910645915652) (lf 1008905280094470196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425608) (lf 8781532961585907662860) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162439) (lf 8781541995173441486908) (lf 3162439) (lf 3162439)))) (node (node (node (lf 122887) (lf 774704907143184412) (lf 122887) (lf 122887)) (node (lf 26941189365801) (lf 9371702679952213475356) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376054855) (lf 846775145632071692) (lf 6376054855) (lf 6376054855)) (node (lf 1728691) (lf 8707754993589701623822) (lf 1728691) (lf 1728691))) (node (node (lf 14295670937) (lf 107214061568046) (lf 14295670937) (lf 14295670937)) (node (lf 8120639541) (lf 864777997390446622) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 16577511494) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527037) (lf 8781650062872800903194) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 87421577519247) (lf 1026943873429831776) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697964) (lf 7084360466799689891884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497435301) (lf 6493947545257412608012) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293455) (lf 13154385988) (lf 3293455) (lf 3293455))) (node (node (lf 2751782949) (lf 837764098891923500) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 963875880890449984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930605) (lf 999876091680899084) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277149) (lf 8707863109667572662340) (lf 3277149) (lf 3277149)))) (node (node (node (lf 17717067780) (lf 109961767116830) (lf 17717067780) (lf 17717067780)) (node (lf 11879702701) (lf 7084387479601361141788) (lf 11879702701) (lf 11879702701)) (node (lf 189124053827668) (lf 135799082319884) (lf 189124053827668) (lf 189124053827668)) (node (lf 16980549845) (lf 6493992588950267789338) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546515) (lf 1026922978950807610) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 774711502401011752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338141) (lf 1112518862144634928) (lf 6510338141) (lf 6510338141)) (node (lf 1148555360443678942) (lf 11006902308) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 158336117096476) (lf 1135032463510175844) (lf 158336117096476) (lf 158336117096476)) (node (lf 12819325103) (lf 1135017068803883052) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 8191093036038052151308) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309861) (lf 15570305128) (lf 3309861) (lf 3309861))) (node (node (lf 128105521225897) (lf 109964048924736) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695883) (lf 123158725001312) (lf 1695883) (lf 1695883)) (node (lf 1957999) (lf 8707556835206096961550) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 8707908146763358076998) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 1135030261601239136) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893165199) (lf 1035951067114553440) (lf 13893165199) (lf 13893165199)) (node (lf 62129856946281) (lf 127552879132686) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961593105864873598986) (lf 1116999921246863400) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 103916265447589) (lf 1134992876326748188) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441861148) (lf 1071955127135223822) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1121531563521933496) (lf 8191147086930162090010) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537051025421) (lf 1144021520621748288) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977629) (lf 1117002670025932840) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 999920075568562268) (lf 1876069) (lf 1876069)) (node (lf 70926889394241) (lf 8707854084876131860516) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 99517413499043) (lf 774704908015599644) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115490054320) (lf 9298167915131978907694) (lf 106115490054320) (lf 106115490054320)) (node (lf 13282160193960349040680) (lf 8707655913298387664908) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 8560289146082511536176) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 116561320018004) (lf 303109) (lf 303109)) (node (lf 61026049777679) (lf 8264852999531353325596) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995625029) (lf 1144052852273938544) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007267) (lf 8707709957593427836942) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 94567329038380) (lf 14161240211) (lf 14161240211)) (node (lf 1466535) (lf 7895981169550786134046) (lf 1466535) (lf 1466535)) (node (lf 1135028616763703452) (lf 1112496871106445348) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732019293) (lf 882790197950447642) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14832607389) (lf 963886881576763476) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021037) (lf 9150620980841263448104) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474425509) (lf 135805658988654) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293449) (lf 120958896275516) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113757855876) (lf 1134993977717522462) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276696404162) (lf 9298023806540972556346) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1117020815994978472) (lf 8560181039900245147660) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3293511) (lf 8781641074365243818044) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 109961632899100) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446959) (lf 900814493943431196) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976533143) (lf 1112497969007476748) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 8560280120191559106574) (lf 8121131109) (lf 8121131109))) (node (node (lf 810733705035399300) (lf 878307492533633076) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12953526453) (lf 109961766895646) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 16577708126) (lf 140202833862815) (lf 140202833862815)) (node (lf 1139548161054703804) (lf 1044919784536080410) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122606218043535) (lf 1117015862219309152) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 7822257251347178405932) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8707908163813707907236) (lf 8117261023746805940236) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277083) (lf 130855172161606) (lf 3277083) (lf 3277083))) (node (node (lf 57727649128485) (lf 963864888458526764) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 9298167925027583557696) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788193594314407980) (lf 8781713105571002810380) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211615) (lf 8781695121958818873412) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1155211) (lf 86870747643934) (lf 1155211) (lf 1155211)) (node (lf 106114751766697) (lf 900825489059872796) (lf 106114751766697) (lf 106114751766697)) (node (lf 8255152219) (lf 9529876494) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 8191093043734633545754) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642887) (lf 1144021520219095098) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065261234) (lf 8264925063722461151272) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 794719) (lf 1112497972765573188) (lf 794719) (lf 794719)) (node (lf 9408965512754617893054) (lf 8191147092427720228900) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2617548835) (lf 1117019164512288870) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 1008900882047959084) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 738667313292935180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522857) (lf 7231970450385677025328) (lf 3522857) (lf 3522857))) (node (node (lf 1044936279962468516) (lf 1135012669415194688) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1794187) (lf 1035953272043389028) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 6493992582353198022670) (lf 69826438291503) (lf 69826438291503)) (node (lf 3260781) (lf 1062958372301406278) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 126454038659174) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695945) (lf 1144037459111051360) (lf 1695945) (lf 1695945)) (node (lf 62129856913457) (lf 7231916388498450808846) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892837519) (lf 810742500255236140) (lf 13892837519) (lf 13892837519)) (node (lf 12685058213) (lf 9372080982320913285148) (lf 12685058213) (lf 12685058213)) (node (lf 139103322218715) (lf 78073916481550) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523833403) (lf 7231970438291049119770) (lf 8523833403) (lf 8523833403))) (node (node (lf 6241361933) (lf 123158725681248) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311901) (lf 9150539916047970631720) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930430971973) (lf 1112518865097424988) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926084087873) (lf 1071946879858491428) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 95119098552453) (lf 109961633005596) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 900822192135553076) (lf 1614019) (lf 1614019)) (node (lf 128108608659625) (lf 8117414146134136815628) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522881) (lf 8781695110963702595632) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 125354527252580) (lf 4630814725) (lf 4630814725)) (node (lf 131404458745999) (lf 6346436651858344083484) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804051) (lf 1112473779751305228) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 8191237152325639897102) (lf 2023651) (lf 2023651))) (node (node (lf 12147990675) (lf 1135001673426501676) (lf 12147990675) (lf 12147990675)) (node (lf 2023615) (lf 7084333437505344225310) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 1062947929356861476) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727329366109) (lf 891797397205205018) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2080595983) (lf 1117009268907638868) (lf 2080595983) (lf 2080595983)) (node (lf 106115557073053) (lf 9298275998224501112872) (lf 106115557073053) (lf 106115557073053)) (node (lf 134706081112293) (lf 7231763265011608305676) (lf 134706081112293) (lf 134706081112293)) (node (lf 3244301) (lf 130854501072956) (lf 3244301) (lf 3244301))) (node (node (lf 11342766243) (lf 963862689435271208) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 1008916280579457088) (lf 1630279) (lf 1630279)) (node (lf 15906726115) (lf 8191345237617185357836) (lf 15906726115) (lf 15906726115)) (node (lf 3244363) (lf 8781541999571487998020) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355901063) (lf 85771236016156) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446953) (lf 9371720694350722990108) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553853078) (lf 1112511163147206668) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 8560289127390813863950) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087519223940) (lf 1026919680415924276) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12953526441) (lf 6420241649148895789096) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 882803945067020336) (lf 140202699579551) (lf 140202699579551)) (node (lf 1139544861982818492) (lf 103365099356196) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 999903581552459926) (lf 1144037463741677664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523358271) (lf 900825490133614636) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 8781343810401557757964) (lf 1892455) (lf 1892455)) (node (lf 3211553) (lf 129757136912476) (lf 3211553) (lf 3211553))) (node (node (lf 7046832169) (lf 1116987275789402156) (lf 7046832169) (lf 7046832169)) (node (lf 745551) (lf 1116998268758130752) (lf 745551) (lf 745551)) (node (lf 130307900350637) (lf 84671925010446) (lf 130307900350637) (lf 130307900350637)) (node (lf 3342687) (lf 1071964472044535876) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1206980094170578948) (lf 878296496611885096) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 864788446912544936) (lf 9298023790048298139676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832853203) (lf 1112492471583473678) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 103364428267546) (lf 974935) (lf 974935))) (node (node (lf 85232590831888008332066826) (lf 963877535526600768) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548349) (lf 900825489865179176) (lf 1548349) (lf 1548349)) (node (lf 8657838173) (lf 1112516664463523908) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841345) (lf 8117414159328276348964) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15235063971) (lf 136352529055856) (lf 15235063971) (lf 15235063971)) (node (lf 4362575921) (lf 1135001672419770412) (lf 4362575921) (lf 4362575921)) (node (lf 1908841) (lf 108861046964236) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 8707746005082144538672) (lf 3309873) (lf 3309873))) (node (node (lf 33538393350181) (lf 13423018096) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 126457259884646) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 8117306060842591354894) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3285391) (lf 999920072146010204) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p34924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d627b8174a2670b841c647458f2e1d12898c7ff0ec544be40f87caa25b1a1c22e512b8cde1b5a894c121092d449e03d80af0dbd44960578489020d448e01a8080a2431a1c34184eaa23f1a1c34184e0a23b0adc32685768fdf1fbc1d6511b80fe1cec39e881d103e1d4c39880ff000e01a288cc03500d11d5e3ff87568c2b090430a5117a222020288ac6c10422048c2eb903501051f463fc87d0a2270a341458030a22340d42eb510f83aa063a838c03503be41c2886c56b07ae0f3a885c6b50bad1dfe3ee877ea2130f7c24a50f1804a005c04650a1809211141dc5041837640624c4d0350ba91fe63ee87f889d30b9407c44e589d20fac272495787da0fd427146f381e2116a372c68306e6410217ac6830de50a8e19b86a70dad065e144833105460bd40238197015e00c22fac69b0cf61bec2fa86e4922719a406f490f9226243c4c4871512f91d1e3a3881d0e5d058687881612142255a883c07b00f20572882c04f22070204880c73d103e43fe3988066a1fb0b7406b46958d021a5283dc68120f542de39f88a380d2214e40787328d331a0434c4327864e214c188884e864f0c4c19388a2a09309040e4860a8fe7207c3f948458d02412241dd0b7052520e641d8845107143ee1749048a1f313dc794484588ce2112418c3d9084920be41d882f1061282e0148027002a00741f780ed1415261637c870d130926364c686fb12f943de1b682e307290bbe08f8e9485070a0c17750f580f601e4413c2b1055a056a412c827104943ce03b8079015143c60b0890e941f1a0450750ef88f6052c07f50ed857a0e52875d0e101011e9640f87a4a1af0da486b50e98732438e01e90e300fd41ee2d6907aa1cf10a422e50e587320204871c3ab21c31d143cb87ac8f0b205c3c24791904e1e42417c169105d436e0e285788f070da486d47298e521e0c14950df8a66194286ec95b052542ce34082e72165436e0e082710481435634090b2a1570dac1ca49518c8e1b62485c3770c1d2406480895112fa1c744854901a156435438c8900a1ab1c6c38e89508f130dcc86a472b8e561e22149c2810525436634186a10ddd260603d8077004a005406c80dd069204ea489c9130e221c34485491393021c6c4894775900a1dd286bc07904ea0e541578240a1ab01ec14486ad05f9434e6c081151a9943463ce8815902e2052867c66d0db1433635086d6a19708942f181b292b742d4409416182c2256c388890082c31c3c38e891282bb057415e8160a19305bc863c73d218b207c3af50c38c8a1b52860c6710db11e7e395879ea17f0db41ca50bd9d8604446e047ed900a1fb285dc6810cce42e41578692900f1a0433582dd0d251cb639688070c6142e62848578a16f1e6c85ac8230f05410635686f283a70b3414081db03a6410414a478b8e5a1e2c15447e9904e1fa2859c6650d2542c63508650a15f056c27150ad8d421b5410c86d8a157243c38f8956a0570a2481550a985121a0c3568650913f227c0c4818711bd227e458818b113d429e14382a2a14b3b74796820f1af1428e1088f2085db1a7414182eca0571ab481550a18e2e262284fc7e9104e1dca123c6a10de1091612282bb048d42764ef846913a91b7e24181068db71b7c31a86daa1370a2435382faa1331a1c076842908b540fe3408667141d225614482f48d2f1a0434b48898cde1b72443c889112a11a44434b0196122c042348b04963b0aa481f879896071a0458e455d8d0a071c28885768aaf2c24581846516010e5e2ab86370ab90e4e1cb82ad0725425e5868b050e062c2234bc2e70cd21a5a84acbd9183e1c6c611509385ca03e416081f6a1232f7c61986ff1869423e3398552a11b0db4379508b85ca07e2844d06d0a3e1fbe3d585970e4f1c9c3f75087a0d641b4842c7f50f4f203c3d3508385760e3a840c2e30d311f063d2881f0f8141fe02283ba879f0e841e7507d8d0241ee1738698a0f318d4323844a96470b94590c0ed01f107ee0e2857a83eb07d415781fa941f0b9c34b4a0b81d2039c27183f70061281e5038a0b141e118c50a4b1f85d21a6258ec2e90d2d2c6e5068b231652118c58f4a0d941a2c842328b1c941b119c2348b1a940f281c50684651411281e2338469140d41de0e485090aed41d63338690a0e703d426f837908b6191c37950718102098c837c73d103e1dea836c3990a3e00e41d6472581021cfc39287a7075941ae28f85d4a0d30b5c1c850678e8241963ff87cea0c70e64293803f075941863368650a0bf00dc0ed8068a0bb00bc013840f20b716f41fd50598f561dbe3ee876ea0af121432850558b7a179a829c2350129414624483faa06700ec8198080a09f1b042ec408180e20202826c03f03aa412e02a8068a093199434a409580e60252823c2e703e1411617083948f5f20743d750438c361752820c2a90f0240fe413878aa07b015c04a503186f21a84818503b8e7640e640e8746a06f20743a950358ff21f743a1503383221cfc3b6c80f0ed940c634184d70de540be05c80c5006140b634281c5058d40ae1b982fca053107405041a7832a069c018502785c203e2812c6830c0e30be0e4857c966f4094617858f166d40962c085851671408e2c08c04a04307142bb501f8b02141c295501d81da116a80dc1ef03ce0b1a80cc5070ac5405e0c9819f0061) (ReplayFast.packedGroup 6 0x24a919c54f22dd48c621684d908b548be025854f077948b61b986ad0ded437e29f90dea0e3187c838522b8a1215da914c3ed0bcd489e02c82c6a44b10a422d522381aa06ba829c40920a548868ed83aaa40311cc900521f8e8a01fa90ec7af0f45486e29183aca433150c2f35217898a1f6c3da52158f621cf403f52138cde1b62908c7af0e5d483e02080dea41b03bc0798030a41740e404947578eae1d3404952098d6a1762903c6b90c4e176a902c56b0795480e2908596a40313bc24a5051883241428ffc6730aa947f621983bca3f71ae431385d6a3f3036433a81a923ef0b6c85351f58e5e1ebc1e05053809e414a87dc17f21f547ce20b805d045e02828f8c439075547be0be8030a3db110432851eb87ca125a8f4c53d0aa219428f3c6670b3647962848554801b40dc23c80ff001a1da28f1c561078547861e185fd8bfa20043db51df809e019a8ebc0af020d463601a807ea2df012422283bca2c700f41d5513f889e20aa89dc04f012544e61049122a21b10541e650fb8a6e159c28a50ef809e0252874c41700ba0282871c0af01b1410627390238d5a0dcc17b47ff82961ffc80cc007012526362b583ce930b01743cb482b80ae0f02411c04f0e7640e404a417b82f61e3a410c28923191fbe1cc87ee903f106489f481d81d203e240bc07121c5203e0389162901b0e648b7480b80e243a2392c3990e49202620c913a900b26144c647ff80ea43ba33ec67d20811a3633e90188acb19f42b245638cfa158a1d5c39907550ebe1cc83ae87530e641d443ad87320eb233cc6790d191b9e33d86e6820301d408043c387360f0a3fec583204503fe03a80fe812f01cc04b429185020a4214ac281052902460398090812701cc04943c187360f0203fc07100fd020e0388082810b01c404247a1851244e23cbc41522191dde3d087768c63205c31842a9902e0aa23b8c7970ee11d463cb87508f1b207c3c6476b903e1daa0bdc80502f51f9640287e48fc7208c40447dd904620823eac8230fc51e4e41187928f8b1f7441547958fba1e523e1c7ff0f891efe40787c28f67203c3d94769903a1da2008c81d00211ef640e87fc8f7720743ea4631901618c23c7c80d0c610f9e3df83e68f1b1ef41f347698f760f9a154c78f05511c8e3c682a882f71da40bd40118e46004281ec40300e640f22fac68121f50d961b285f4a1b71a1486d46f3885e1bca123c683048d42ee2cd90baa1731a1485c508d8d06423236fc07b0dbd41ce3419072963f1a0458f50758d0241d2840c681210141de342907683f71a140fd410980f60422082c07b0209042e03d810a821b01ec08643d387420f4a1e5c3a1079540a603c9028814301e405046ef8d061bba17ec28905f90bee14482fa8def1a0c37b46f18d061bc2083c07b020d10c61d18430811b01dc04646938d021a4a348c6810d211bd634186f48af31a142bc4c2f8d0a30ba2bec6850af915d63428574a0431a1481045778d0a15da2bdc6850af50f461d083d0879b0e841e64515874a14521dbc39f076d0ef61cf83bc87770e7c1dd41818516060280ec68720391166343845888c31a1c230445b8d0e116a22fc68708bd44761cf91d68c87190c88e503f8b5240fa83fc39f20fd477621984b28fb71ffc3ed51db8f4a1cc28ecc1eb0361475e02584430aa20ef28eac41507f546ee24091ba90031f7440051d38a6a151432851d1847a183a8e7c04703611c9601e820f0a4e1c922ffc5bb0bfd16562b08594a13f427c0f151cda10a17528e5cd9b0a3e3682850c39f21411ce63cb8738a393083c76f51c78cda1b5a8e2c0552231470e27e8174836f015403341af836e00640d751c18cda1b728dfc42b091d46f60a782c6a37711fc32851b9807a1c923aac81f0ea945c60368763a2e21d8a8dbc02b01b946d616f838ca18b125c0ba87cba18a1f2a8d9c5b70b6a14242be51b1887e19428d7c22b036d0ee61cf83b8a35b46ac6a881151b3d46ae088811f1d4546a61048d7aa34f1cc439ec81f0e7946960d081f4a3470e1c7a051a187460fea8cfc2091e7946761cf804b0775466e01a917a9f573e9435c8faaa24b01ec89251999206245c38189108f9f1f3c3ff87a8a32f11f425951958d560bd28c9c6c10bad46463728610a23700d40ef808120de09a259fc03522352cae59f8b2b0e062d0a8c7c6db04562dfa8c6d1390969462e0458b5ea313047408981211aad461e27f849685f30a2417c51858ca2451c1d283faa30744c40b65181855e090a8bfc37f04c945ce0099172a2fb10a4328517b83be412a404c8090c6145e6020812722ef02bc06f5175804206c28b9c021035945c63ff8734a2df00f428f8724a2db13f424a516b870e45a62118bc0a2cf077c036516582821cce27b816e80df203c399806d80de00040365163887243a28b0d02705c2457e15e838ca2bb09a48adc733101e1df28a7c39f229e12c28acc443087a451a8a8c39f22a1455e27b8b62a2ab03a481351538e8244c40ba515180920ef28a7c443087a452222ec4e10d0e03d422e49e593ca0c344f5514d8382090a8a5c7a50ebd0bde14482f68ea71d4c40e875c8ecf1e5c3b35149a28e0fea873c68721cd451e2e285c30ca145160268066a2870dfc0b8514183660a6c163513f88fa44f686684e6a2771bb427351398d4e0bda89bc3a50ca1)) (q (ReplayFast.packedGroup 6 0xc29e4c45b140d294e8f4832180960ef218dc31b06420c3c5ce4a5194a64ed4528830114a94ed6529830506162d3a58bd3b5162e161c58953c7842e4dca9e2c04f241601a25a6cf6d04223cea529ca53169a0c5c5aa53a1840a428c7964b5da742363a5a9d3c516d22d4c1808b5ca78b4f145aa830d169d4f16183831916994f0e0ed8b1a81d703ac0738030a78300e403353bf807a0202907c287051a483a9dec1d716611ffe81b9039080e1ffa9ddc53323754a0601e9280a77303c401853b78ade0f4a6b8cd710a4e37425dcc32506162ee297cc65b25f14ed62c985891801439601e90e4a7670fd41f593b18d0a1a0c30553af809e01a29d6c05f079d4eae02380d6a7530fc41fb82b900c6444a9d3c59d217102b602380db01b20a1c05653a58ace46ea9d1d3a3274a2fe42c88c04a74b163c2c98bfaa7472c5458b858d16214e862278d92a73f103c212539d8412186c2eb539b827a138a80cd01901fd4e668338494a72f11e408a916ca72b015c1e15393a26205ba9c8d06509354e3e37184c6a223444404252d187fe113c968538d87561f3c24a538b806a477a9c4c33301b54e1e02a83c0a70b00f403f53838c6a1a529c0c6a1099e4232084c48902114dfe35186a507f54df617480f8a6f7004c01081b4a67700ec290933aa3730e648dc53798d421b5234fc69f05054dde19d8390a6eb4dd458b8b130b062c429bad3750b22162c5fb5375980216145fd53738b7a17a29b8c6a105e94dbe23e841907f54db601d820f01014d061cd9340a6d7165c39387b6a6d30854046536786f21bda9b2c43124d9255e1f6895709c20de437853638b7a17929b0c7750f0d4bd697a91d6a6bf11f499f535d87ea179a9adc3f50965434633c90d107114d66020813501194d5e22491eca6ab12249a9c12723ad4d4601a934f823e01fa9a6c853036d4d2e241810aa417482c3975349823211e424a53478d0216c2936c5ed0bce1a8c9365345841e3cf29a1c64b0b8d1fee2e085bf088610f432847718ee21fea9a0d1e30b764c4299fc41b09c54cf692a9146a677175499cd03501011de681c877887a30e84286850900620f441e784130de54c0e1d09302a66f12240b153358352036a8f8c03923e14cce3d283aaa66316f430850ff807243fa997c15322494cb61f5809f23ad47e602291f8a60f19d498340ad815a0b1a995c19126530024034532785ee1abc1fd53258c4a421a97ec43925f94c8e01b91f4a64300fc98e5059a0b2064298fc039263b10e48b687cf07554c6e39c8068a63314243285317890e121497543af807e149c1d7531380ae4c4a98ac40901254c4e2018092a6231ecc1f3530f89ee051c986c40700ae113c985c4c50fbe4c263a89296a3f302bc8bc91f901194c1e0d490a6a60b131422683cca60710548a45301846a025a97fc10b2516041a97ec3ab0f9e480297dc6b909fe126a97cc2cf0cf14bde16082428d5b12d4259866f0d4619421b9c6ad06e61bc297ac37102154bce1019042a5e31f0c3da4b1d963a0e22977c76302dd4a860a384f325414bb6246848b25d714e42a58650a5d3480494b87510fa54b9e20192e5827e44ea971c04f25454b862a481b2a2db10e48b652df838e14440c052dd88e2125296dc13d23ad4b6607a845ea08716ec82147c187561f0423552d78cda155296ac54d24dd4b4e2028768a5a3044423d8141098a1f5c3ec87550f6603fc00383c0a59f10c43285271a4e20212966c43f24dd4b2e0ab8159058d10be217912ca593094c57452c782564b16057810aa58746340db51f5836e01541ff844f23e94b061fd810b0d5e0bda95fc47d09614636398873d2319114e2298430a57b02c42288430a57715248b752b9833600c295bc2ad02bd4ad60a0847b01fd4ace02c805b058d4ac6025848d091647a41de51e38802478a8dec15123794abe93783faa13f06ec84f867ca55b408c275475388f204fc07f875302dd4aae02791008eaf11e409f875701fd4aa601081b2a54f451c82852a5a34e06da93cc3a124f14a8e0a384f725434a5c94fc16f253b44c43a6529b8e5e40e494b50e38256438a94cc061058d4a5e203814701254a561b882f6a527015c201813f022240ee049903b00fd4a463668447096d4a3e2de905180f64142946c4b702164a2e1b887a0a513153c91c528783b6412a942c0d901be03a416d80f8a50700f428f9281a4e201fa4c6c415131913c62788492a4ff0104046527d8ad616ca93dc2210086023293cc5bd23a949de1008080a4af19ac92b527581ae19dc06c5273810249c687083aca4df1704936c5bf0ca149ae06b80d90cee429a24cc5e907f61ad42388498a4d30f0c117855f0c1d499e3bf8262a4cb113c1e05263a37619442e083faa49b01e420e85bd0a864932930c54122dd1e363c687d6a4bf0e7c1fd525d839a01a292dc04907754966829874700c948d62039234a4af0b7434a5255816210c2929c02b036149462a7919ca46f48dc8e2524f8402075489180e180de1cfa06dc0e1002e036a926d0fb2481492e01a81db2436476c88c52498a72152c1d891bb096e491e2ee83faa48b122c3285243a34e02023eac7eb0faa14aa920c5e523431b3436391bb2342194291fc047036200ac06c523d86de1e8291dc04923f948e62de82170bcd4136100904d246f469c89152358296) (q (ReplayFast.packedGroup 6 0x2ec018548b893e0feaa44c43321c9521e344844d08d9520e0279296a8ff495c2db547d86e24b02a35c473092d4e0608f880ea6830fec89bc3a3226d4a6e027929b00cd4c6e0ef896520d94a3609a80af09064a349a9530b844217aa982c6690d214b4e1f285d4a4cb02543975149873e10f424e9148a34f0f6c2a4919ca33700d48cd91a7281d47be1cd847307fe1da28d6c0550d8943461ed854107754166203930492e341641d6496d828e101c2798473261525a6057810c92cb4c6c3d6496187b642824adc07300ae4d024a6c47325a525162dd86170ba924ee02483b892430f6c92d490584020212309c3372479183630983ed0c1923bea3e895b25f1237e057810491930e8403091ee8d8b0ffc93246098c0a18241fd469d8d3a1b12458c07b00ee227e8c491ac8d1b06f42f9868c911b195c2c8883f85aa19e240ac79105d90d9640a896921e620fc446827d120a259438d83f906ca179c4588077004e00546c58f730422083c7a08eef10b70a7c0da483f86ca22c41fc8077107e216c2f38d8b041e3dca42dc83f06ca005401381cd03623bba41fc36507f2179c4b2881512d21c6c38687190e0224144b6894d12e24e043508945279a119449d481586ca0fe4013801524ae06d44b285e7102a25b49a28665108a2414173888d113e3bbc384871f12e225343c486a126f21b5c256834c902b0fe41b285e712ca43cc45883ef0b9e205441f888d04fa09cc2d189051192258430787150be6405241fc8150afe0d9445889650b9e495c46f865f06460fe42f38027002a06d4879824d059a227c1488f1d0f0e1c543ba890503c609d40dc88c8902b0d9445889650b9e0fe42f38027002a495c0da907d21022234482889f0e2a3c723b9c36707290d96879827b120a0d944b6946b11de1dcc180830511be216c063883e8ee709ec4828965102a1dcc4b4871b1e811dce40a836512da09ec482896504de3d04384877312e120561b2896d04f6241413788c906b6259413c888d049a005401283470696237c40a89690bea035a40ac2d10b26196c38d90d08ee70fe41f78665108a1a4415682470c1e1684490436584f6241413788c906b609e444682d112ca093438a836507121e743c28815290a25a492b947e86cb0fe435a85e504f6241413c888d05a2259413788c905fe0c1c18c88ef11be1e2492b897112d20d943b99482a8ff51fc46f54858caa164c33c548380ee08b41158183049a09e4137888d1192164ca40c1b903c551fe32f8292a8fb196c148547b85ae51e633890a6a68b0b8c42250f5a1ea207276fcedf268a35eaa3bc0e902b551d6332869085071a7414154738dfe1a6c373547186de0bf2a37c36f0c2151b692b907d03654fde013801527ee084c0da53f780ee009c00a81b527ee06caa35c07b066e426aa34c1150121519e3ee8812a8cb0ddc9b8518d806a013c8c68068a8c7145c94054618b1e4a02a2fc3d9131951761b58390a20f441c417466b85ba19ac853409588060252a2dc347096d1dce4128772a8b31b4c2f443e78f4e0f9aa2bc3a107464f8aa2ac10f23ad514e134906f010551463348b028fbf1d443ef544f867e0e4aa26c11f0105512e09c8380a4ef00ec93b54498da21942a1dc47d081a50eaa23c1d5040209a2a22c2f104851e2e028878a967f01c459f544380a20192a20c05d006150fe0888eb2a87b0a5c0f681aca877140c2734779a0a608d43bc53d5880e4f523bcc77904c50e060218380a873054405792c0a86f0dfc09091c287030874046432987020ca2a1ac2e503e11ca639186610e5150ce0c08030a863015c8f1520ba416019aa17c4a901bd50b63858bc2a2eb004c8ba455d804215741e75287806e4a1a1e1c401078517f620085fd078550ae0c58f08a85314242ba542780aa412e825921123c50ca635e8328812304fc0b8875f0eba1d5481c809701220f7c00380fea84b0a7c0d6542380ba2632a10c129265d507e2a6853b0ca150761678294a837102c1ee51118d8216ec88854198376141c2b25417828e4f12415c403105549a62a1822120a9025602b90390f5e49a404a5309a27e015c98487b8a42f015422792170781505623c811501fd504e08e8084a7370f541db530588e61eec81c84f3252e051c026930490571ebc81c80571056024c226939aa497013c92543c380aa0f0aa08c1d500d1503e1048080a7db0e1c9f651dd821e4772961c035023e4b0a3e7c3ab0f9e124aa06c0f508b5502e2a185eca8130f541dc5407823e501624b921fa43e1f4a9ccd3990109500e3e687a70751500608f93ffa732020a9fec3d723394a6602f9298a7f7054c08653f981d2138a539c47d08261382535ca7314f20c045354bcd808a0ef25e4cbd5179211945e6478b80a61e2a9fbc27904554fd6015801901b946de02391b703694fce01c91dea7e329dc9ee8a56a7df0dac9f253ed8a0205d29f5c36d27c947561d091d4a7d304449c253e780ba105c1e65205882a48129f2c2e107214f8e076912ca7c30af415680f8a7bf10841e652a980264aa2881c04f006a440a9eec27b07254f6e02380dd27b300ac0d953d7880620aa9eac14b22754f4e0e6806ca7a31b4c3688552a79f04dc06d53cd895219bc36a4e0589ae0de437a4e03a79a37ec701851f1c094f369e685230a4e39929e6ce430a4239029e5c0cd017a) (ReplayFast.packedGroup 6 0x449c09e95bf807a482aadec11f1dca04447369127027a00f4addc4092415536e10994daab73011c14f9595284a00ac0bf908f01bd56de21f84470a6e0bcc32855b5a18e01faad9c1310dbd56c62f987af078556be2dd851f0c2e4732ad6c471021917f630b85fcab571aeca3f55a9841e3bb2aafd55f23e14ce63d78fe7235a3ff22edd3390bb5569e2b59205275a182c485845b0c8e0bd2ad2c6470da9568e955807ea5334a6422b83d2ab4316ec30c85d2ab3f16ec30b85d2a417013c905559d8d061832acdc5270a3e3ba2accc02b0032037aacbc28705120d3293ec3d924f920ae23e882aa8ff1864aa25419ab2a3832875c03d21d60eb4a0c851728fd49ce28b9272ab2b084ca5750858d6a421299cc03d2671564e2dd8617210d56463928df4ab1f4914086558d8e961ecc89f511182464442ac5d5870cda16daac1c7a72b0556262a38671035d4cce2199332ab0f16dc2da85090ab5557eaaf87a2ab0b1cf43d291dcab0747c470955818a8e14dc328557f80ba0f32abec11f230d543e08881412a1d461e35c9186aaf700f425884b529d310cc08794e8aacf120c09884b4aa0b0a7ca82550b8256542a95fc503257d5526ab3845aa83300f41d691630a2e55222fdd41928e617eaa93c4f72a4d55e6231816ea9e7047ca35c4f328d541ae24494f2850b16ec30b906a82f70a140bd54dd87fe5372a13c1df284d55de1c38174aaeb0e940bf8030a94f189ca534a918b222a42ab9c66d0ab555c616b82c6aadf0804775556da7664482ab5c40529b955a630385b0aacf10a406c55658536036aab1c6870d06139208dc6c10236125aab0c369071d42161d690850bb1557e3d791acaabb16ec4a655178d82545a994c13d224d418e214901d01ad1da62dd84010ed125c601c90630a4e080c0ea87ad12e21ce4994555b822a556623c931e8deb0db437a5391a7221ea2aabc6af05f555562b983d2a21711f48855553826a12caaa8c7ad0e7201b2590c6f301be036416d8b20a2174d64aa181fd2215553e994818eaa9b05fc28a554b83fa4d62aa4c43327b5551e08981748e430e1c3718720aa8b16ec2eb5541aa8206caaa1c135096d550601580dea58b181c1e94b8981be00ac0da47d5824e4b122b1c5070faa158a5c3cb89170e118c5c555378b76186ca9b553f86fe1e36089816c80eb01d423d878d098954f61a281b2a82b000c81b9414aa77112c06e52f7857a4bdaa9cc31911dd54de01f852704064732a9ac287051606caa99c28d050e0372a98c2bb02bd54be8938d5caa5b449c6a7552b888e1942a94c1290215549e22784c4aa4b09641288af6a2ff081c8bf55238f5e478aa90c1370965547e21983a8aa3b0dbc12151f384ca04f48f9551b853e4f3a8a1c1132285546611f90e8a9db105ca765193840e464aa88c4792a21481e31383872a12481aa8bc1750f96126aa8ac76f28b7214c995528da2f2049c241935928b64a32a89c29f069d544608a8494aa1f0e1c27c8170aa1b0874a12550b890612da262c14108f61312a84c2690fe61deaa83c6e317c5541605781292755537603a94dc92d312244b455038d5a0feaa80c36b071953fe09388dea9fb0e1c13447bd8f7a1fc2a7dc6d1237553e608e8170a873120ca1c52c789064b1a95cc05d07b906ae0d592b8a4a7005c929525d83d20a6c0d751ab809a49748ba4c2f985e0f642bb40b7a9aa042c05b926ea31301f48c491aaa9ef25a409d54f588f2046424b54f382a640a4a78c01f021953be1fa85e8a9db1a14343805d07a53ec6087811d23564cbc7d854eb8852112aa74c08521c20eaaa73ceed04163cfaa72c2192959532e36994cb2961538e08f9200a9c317941fa84b0a9bf10049c354dd88f61da2a6dc29f27a606baa6cc05523c5535e143828906a953561468289021503be07780e92755534e0fe94d18872439296dc12925b5533605781292999533e05794cd808e0a7c06f5245891a4912a65c3f5096953260a99126a87301e4893812b2871531e345846ea98b0724a61c8450b6117f62b085fca983006c01781aca97f0a5c0d754bd87d6041aa5dc675214d52e631a86450ab10d5e34380f5058d040e1a7810306ad4d1e3429346a82f19b42ac4971807e25c24adc40112b54446108911087a318fc1e84757822a1d5a3a9c1150ea5003603a800ca42f0ffc90b530988064c229dac407282d0c6e18d93b4a677083c99d51f9a3f22f3288ac0712229443e01b910e91df0b3c47754858e1a521289fc403227d504e01a9412a7430bfc9d050a38412428a8e4c21123914ea615b93a8a6ef0b5c9bb521b806e486a90cc2172431528628994a08d1b1604346547386be51ca9cac403272950662c29418a83b196ca0e53b7882a4eda34fc0ed26f90d8e1b1869e8cfb161433e51cda39a0eb2a5bc41b02b20ddc050547b867a51eaa5ac045077152ce07690e6a1f7170c87d46f38d0e1bcaa58c6d3043217a2a57c29f035d52b636985eca9570e841fd54a981d2058aa53c38704c952963699498a94711cc26254a18d5e171aa4fd0e12709242e485860aa84b011ca1251dda2c647749c2549d808a0232893c12b224d443e1428281221d526e02a93c0a933120c09884b69043140c4105497889a138aa4ac5430361524e31b8667292315f42d9548f85d21a52a46c41307f54c5602793148177)))) (q (q (ReplayFast.packedGroup 6 0x579e2a083b6a9e353c405049e993c2272c0c389e8abcb12240a98106abc7054c4b455e1806e412aaefc0af2a5157768d68d82abb311e408a9186abab0e6c2399311a62246b2921c03724855686836921da43a53629b5c6b92b410f0e2b0861703b614849b583c2a09701540ed904aaba70b540f155d18d82126aae7c473242d490e0db820f2485571e93795d08ee31dc42ea4c19963e3062ae2cee1041e35f28fbc8a1031622ca3ecc6470dad1f5e076845e898b3ccc1058ee081ff113c0a084c508f6044c3eb87d90eaa1ecc8fb80feab871b046a855c18a464002ac4cc3f187a0b1aac1cc47188a0b1aa0bc3a507e617a4a0b85e69b43044c6d0557189ee4b42762c11f1d89536e0888ec6a4d703a493553418d8e1b342f0934092a318e44a854cb826e532a7d8c11f1f6117e640085f8a98b03a40af54ab8da6559aa24c4d108b51b2e3659448a90f18dc2e3547d823e04747185463887e02c406c4b89853e2e22a0dc11f19752c5e58b8c0517fe162c58a4b89808e2e229d7c6730896192c2ac4fb5870614040b8480dab9e3ed44064ea782220474753525da66e042a91fc34501b9477641585030e761e8c8ee4fb98806482a7dad5cf2b9a07f4ae7925d275e07a47dc811d023e3ed27dcc1e90222043c92e95cf03fa00f408e804f1d4e4b1c241912706e220847dc8163276a4a5c07481cd247e1d229d7c03d29b60a7c023803d021e570c39887a517130eb41d5851708662e2292ec1e903ce4974ae753658a06561292ed24b007a013cae0811f02223c5caef8e7896a32b940c58b50a3ef001c36251059c1a082c6fa41ef8bda53bc0f784b49edb009400a80df23ee03626efd41b29560f72415c40d0a0620aa0f3c1e7101a377a71bc6650db1377e6ef8e169c6708642f686cf24d9377e01e81e701021cfc3d383ad0a2e1efc4298ddf007a020439f8853036e38426efc40b07b2109427683d90816019c036804d039a0f34a4385b697df0fd425b480d807a4412125cbef0e2a2efa0f3c1e7007a092c08e95a28497385c0fe81e70416092c4068817823a5732406c03d073237d402381eb0a86502cab89239268e494c92e95891c36047440b807f08661cec9b287af089a537c4068e108497079c01e811d2b46573a0f3c1e71e76092c0f38ddf2b9a3832406c3d91019377e01e810f0222047c6ef811f0222043c79b804f007a571c0fe922926ba179c1fc83f31cfe02bc963947d224d377e6f18e31258e449c2418371104238cc0b191f501ea03cc717840b07b20f32125c1e703d238dc01e804f2b82043c088811f1d4e3ed49639127090604f41b888212b8a3ee20f7c10f28c5079e01e81e703de092c6ef807f007a4aaa6efc1fd007a0e9c0878111023e377c0238f6d0f5a1ce4ae14f6d875a576428b94e51d85377e0fe8f5d0da65394a5894ef0b7e4a442ac424b83ce385a0f7cf6d03cf092c0e681e703de53146ef81fd007a560c9d7918d0e621cbc0878111023e1e9481c83ad0756145c219905526ba17b43678e85015e5354a9491d705e204f41ab913b26ca102469154c584960734ae781e9231a5774aea424babc2377c01e804f2b8200f40fe9583023e044402781fd007a3a14ae380af20aa4d742f6952905e20cbc13f824b055e5312ac1c04f2ba5377e6ef81fd007a4a0403f85170e7e52b4ac155e183d2573c01e95dd2baa568aaeec04f007a04dcaef95dd02225702aefc04f007a449c241813d00ce482c39884070e7a1e947b3850323b9577602780670e621cbc3d2903907564a5c2198ecd232f140c8cb4ec582223b1291fc7a5247d531682a85ed298a092aaedd1db23e14d969ae9364abb302bc1d683ab0a2e10cc9ae85ed0216575e19980deabab07a408f8f5eaba7571ca564ddf83fa044408f8e1318f231f46ef94ad0da652c429f92cd2931570e01e95c3039a4eba7b6c1e91ed9574636985eaab9f07a470c55cd807a568a9c7c40908f6052c9c755cb964e2cb43848b04ab930db4308541986e2058a91fc3ad0756145c219923e847308e4a0c55bd8252475aac8c6850d0216d2ab8c287051606b2a67d127027a4c4aa0cc23b058d4f4e21992bea51740f42f99394901b1a542db41e983d2029483687ad0e7215fc2e483a72506203408781fd04224a2c9f98e0d27a656e2945d3f32b2146e642286950cd212da8a0c0472a6a008402c9140a1d7449c963928b2a1507a605281e921d600f48828e16a1d7029401e81e901021cfc42995bd2372145c0f594cf0b6e019ca0c804d08160f3434f90eaa99f0f64a0cc03d01021cfc42981b7220a38425a6c2872ae107a62e4803d074e07f4ade94cf169a07a4a0c94db80fe4a0439f851710a6536aa0cc10f0222047c7448f5d2a0a449c0a784e92b7107a62e495bd299e2d3470b81e9283207348c641e98222047cae18e891eba07a4a82881d224d533eade80a503d60844a679419a502145c01e807f0e7e214c10893f32831571e28b83ad0f5a1ce49e054cf823e044408781eb007a533cae18e7f1e6e449c24192c7027a0dc44108f392b8b101c90555c3807a565428b83ad2b6f1eb439c91dea99f07ac63e8c791c1a377c7099419258e56dca6755bd814a1c947748725007a37d402795bd2b83440403f55bd823e3b94ade8eed081e570420384031dce3b8c2818830ab83047c77281111cda) (ReplayFast.packedGroup 6 0x416682c94198e764d4202fd127258e04ac02f9418ad8b0444b6254c5a7c25312b62c7ff0e764fa2b61c141022243249f4524987d64922b60c03523e95afe28196bd881a1092b5dd5850e610e761ce817900215ae611f9028acfb123424591d2aa7316440c59538973b0b64a3c4361850e0b6416342ed86c20bb25bac70918490c8e191831117392dce2088424957b196c86e92f895731c143848b38956f2adc5b98ab909862dea55bcb75156e12f455e4b75897e13045ba4ba386060c7418a8ba2a1232f94848967d17c55ade15782c101f15ad60ea96ad83be3ba29d0d3a12d592f963708be4acf71c14b3d56238096588ab23c2012c8d505e1cf9416a9bb0e6ca6e4c2f839230ba8fcc12723f14bd605792f49947047465152bd890a4af2ab6c4192ad9521633494eaa82b085ca05442f85aa5212078c0f1085d208623e8820a58301ec9605249873e4922356c3f50d592fce35483fa8497092c5f953ff8e4e1cda819c1df00dd228e0ea803524ee40cc39f800911454e3627e93fea2db04fc27e843908f245b49c694150f91488691091dead67431c9c256b1a5564d42b57c44123a5085610a93588ed30e6c3b456ada1463cf2a08c03728215aae1109358ac1314ccb0456a98c961552b53c2210bcd5a964858240ad47182c4859194ad43011486855838092560a4b2c96523e15a7e83c9212a73b16ec9ce569da2d22efab4dc62929f958fe10786190b7658fab4cd075260a4542b4bc3db273d1d1e3a39166ad2b1114b49c04928114ca61ec939ea60310249805183806a482a36fd1830e9902ce994920a80bf017c05983cd01ea1b7ab48c3cb2d1f4eb49124831881620c2ab7c2092add5a365f2967f178d3e0eb1d80dc9efb3df47ea8fdd0c523dfa7bed68d1efa188c7c1568d8c4e18947ec568b8d16188c602414b88f213bc0a5930caa7b54f40d8568986ee1bc2b43c66d2186156ab42c20104123c5ab41c64f225959feb3e9091187359f461c4be597ca4244b3e967e97cb1c0438486fb17c95a061ba824898731c5461c567d8e361c14b3e567f8e021be45f0567d8e2230dab3dc6f90e062f5ab3cc2b90c9e116ab3bc7010e122d9a6b8cd710a3e148c6b95675888a4a32af9d5f30e9559ce241812b096559c630181c92bfd4ba6a71811f25d21f4c000966f8e8a4d3aa94c48d2a51575eaeb9498acdb145c5e6566b870605d2b34cbcd293a178c25b56678ade47fab32d4f702115236244807b0742523293fc22324fd593e03b9359026a593ab31c2af2bfd54862819520acc319442208430acbf004c030922b0775464e2dd861b2325597630d917eacb719a4349565982a6139ab1ed1f12b6f00e4adb5159a2b258f2abec209289a1d0c3a087f920ca47ec1f2957ca6cb11f49b25657806a4a94a075655a262470ab29c50308fa1b4c09b84b4a58b1364962565189ba1842b27d3410969593609683808a23071c2888578ac97020c3a187410ff241948f5d1eb0bb1575e09b80af2bae4b1ab24c2e30cce1a52a9cc7112a715916b22820504023bf2b22cf7704163bc2528c64f0c76112a18dca5106365914532830314cd591618a830914dd590eb21964517aa1c24611564784163c82b22c7070e3e2f9ab21c71b0e321c045ec485b808e216ab20c5bf0a2958fe35c9116ac7b0e7c9b744d389a6132c1fd4757809e04fc3ab8003241555de27f9576a6d3010c9b4563b8cd21a52b1bc36d06ce1aca970c04b03d64b82b1ac05d082e0f3ab11c2872c6e588a043c2b7055658d4043854303f158e631d864f050e0a3422580deac6f085c0f58543035d021e1458287044249ec04381b4ac6b0a2c1438043044206b2b19c2b50481510603c828b051a0e84a2056318b7a4dba3c5c78b0f31588e15b82ab2c4658c410b81f8ac630a2c143854f0365560e2a083d7077530f661d813f187933ce21a863099470a2408f811119e64b1c6514cc9ab060814664562f8096087cb11562d82660232b15c2ab05720a1c1469612ac530dfc4535627811628bab12c9f102ce2672a6bc0450442588a696c445241d32b6144828d195a586c69654d5826e535a61ec13d05120a3461d8c3d028e04342448c5ca66f0ad415c8289051a041499b94d4ac470a2c143854f036933ee144828d027a04fc0a38ca52c3633eab10c289051a329cb0d8d16a5c30a2c14392e0ac3f492c0f3561d87ae579aa6bc6d329ad32c6658820b1991560e15b82b505560ae4ac1423d847a10742de860ea41f04d4907561b89120432b0cca7f061a29bab07c1312c1d585e15582b901f1585609b8350ac2703e406b561184460232b07c48329a9583606c82db01bd55fe93686cd0bd950ce02e8417074201e4abf83cf0de615b4a19560b84261b4ca0556098a7e498ab03c27f2c0b0abc15d8390ac0704740888e9ea413145c90484b0a5df4bbc03656018eba05baa94c0af05e654a2ae8c1212ba1544e1099512ab570844ad553438c8e4d0aaffc50f0aed57f60b794a30f761d724f1c9e30be62842a91c137096d547e28b951e850b56bc14280012a461fc29ddc53f277557ee0888eacabef011c10981eb053e57da2fcc5f90f6d57e60248541077a110471955f781be00aca1255f5805e52841fd55f390a64f02af8c03700cd57be0a980a0a67f12240a9933eabdb4a94a0955eb8282485aaf4d2a50109)) (q (ReplayFast.packedGroup 6 0x15fc15b89250af2102c1ea84250c8618ec1558693073e12641e691132cf21324025927903ee15549d144998c9a15fc15b89250af2102c1ea842509da190c15c82ab01f2024c03e839f0c760a1c146801328120eec2198c3b0aaa49e42de849d01ae043c282928f099604ec3088219045e00d44f4921f093127a615c82ab01f218ec2bf8693056e15fc15581f7050e32346538cbb1a4a02440ed8ab913d130ee326857f056e24942bc80132812102c1ea84250c760aac34980932c4630ecb8c81fd042609ec62a96bf0952328e32482b505ea5a3464e8d3119464b8a62ac4ed05720aac07c863b0afe1a4c03e864905120a1c146888901ae043c09d80830e7e1d04429906518aa25a426b968d2716327262ac10f08660ad415c828902c653dc96e8c3c987719342bf82b7124a15e4009940908160f542128649056a073413e827918760bd4212863b055615fc349850505120a1c25584a92b2e0c6cb468f40987b32349718d169877588c27682b9055603e431d809300fa19241448287051a5afc36a80d72a26043c09d8969027a4bba492c63b055615fc349839f0c9a192415b892508160f5458b83cb079e109413981f72cf200742649623099e0fec30685c6924b18ec155857f0d2630ec15c80f9073e0adc3278287225a018c8898c5503ee588c9fb8c3d124e24b42c3892498ab18ec155857f0d260ae407c8a89162e30f61d88423140d30ee2bf82b70556012c88483ef83ee2c5a0a5c0a51989024e05280a701260f6c630910907aa315415c864f225a0aac1cf82b7056a30ec0318c3d18b24ea488983ef00f656240a58c5d084642ba884c3db056e0aac02583b503ee5c6a61ec09307aa0ae4327912d0c760aac1ed8693084603e42228a068127428449d80a718b210cc0528c3b187a5c8c205842509da013c15582b9050e0a3402480f901ae043c0b7875f0eba44bc81c910901255c8e1cf82b705560ae4031804901f25c8641a9112ae3f4d94398571d97ca59fc5f4571b8afe193431d82b705560f54349857915115c66326863b05160a1c0d681af0096154ab8bc035222d2cce5998cd89047208c8915097870e425ab8ac03d2b5d528e27994a2ae270f54b1a5711a24640d48214b958df21bf45ca570f859e2af2b86c3d520fd118626f837901ea0bd432384608f2f1e5c00983d7240a17141dc83bb0852474a957c54b255d5c2e0888ec8ae133c8c1048d7c915722ac45684691175577e24495deae0f2fbca2c57058df62a72b81c36904ea0e52b73c3b90ab15a166c096819e4e080477255fbabf6369aab7c08d015155561048f26a8cf1aac82b50a5a14a080c6b153758d0a4d1c5448d1aa4bb5a146e182031ad946a61fb83f1006140b62db902d0b5d42f6ae28f4a9f5755bc8524ea587ee12da6d0d0bd1b42047c6ad4da1822a42f2615cd9503b6359234ec3130d39216642b8859006130a679091a91e7920fe2c9883e966715fc2bc93748ffb1ff45994c0187ee12ca5fdc17f0ca12a661b5815e90cb018420a955490bf23d438686f91531213e08a8de28987043c46f430f90be213c1fc830f0bd2130c43246c3a8ce1b0a5fbc1e71e912a7e54f8da11ab52a7e088811d1d492a6e2a185b6952f2a5c7d58f3c952f1af435d8fc691eb2a5c54d8701153d22c61088f4a864f22c442b430f864e22fc47a830f10c92d36341836d16992c4e597815a8ffb1ff4600858d17fd2c4628b8b1316212cde37c8b2c96672fec5fb858717f12cbe92e8104962716442c688929623225c4bf858f12d52a265978b3718562ccc6144a87962a16145ff4a3d947a2a1c2c48bf6950f2c4451ec5810b1e2c4a261c5cf1e79130610886c12c9512fe51e84bf150e130c54744bf898212fc5444a3d946e28d425e8a3c8be70f1489645638be6158a05dc0cb0175070e0e196e6ac03070404e96808fff04fc3ff9600ad6300d4b58530d828e13cc239930cae030fd427596ff8c0a5a22b7ec5c507f559beb3787d2adf710ccb4956f989f61ae4a7a522b87960f3428481cb0ca248ac24685c523a95bde2248a52aa8711f41cf8077026a45bc22296692a864dfc8e356f5809e25b2b79c03923e9554e2229552ade34f04b77c82b0e5d477623e91dcaddb242c9b856eb8d2241d433285e4add34d4408f9152833b06745ce56e7837e00c232bc6570b1a19e2b72c6a90ddd416e03c841d20b55b8e17191b8adc300dc03256adadc25ab477a56e183b607547c84fc58a4e14847e240ff87fe03fab6fcecd028e37bab6ec3a1073e0f72b6dc44917995b662868180adaf192c322848ea3d744bc3f991eaa6ef4ddc06e54038872500c24d55d587fe57525e7c64b0c6e112a5e5cbd31796118c5e74b338b122cca613c3a12dad2cd60a3813f1d952cbe5978c271662160c59a4c278b22162c6134b2f8b26161c2c68b2eadaf102c1fd43c98de600c41e480f708bd5b560c58ee8a4ff04cc93f535385760ab40f8531b80724c6a957c39f262e4aba3a9c7f52085000e08a8753027e000c0b7876323bd4c9e24493530faa0554b269326ada70884b68c54f245e1104224926ca44300e49105395a62e177c92f5041891225a4ade9040a42b00d490a9394ad9f16f420c925ead9b184430581c90af15b2e23e916f088a0e7c2069521257e497c336937f0bba1b5ab64c11522c95b1e02492eb0775) (q (ReplayFast.packedGroup 6 0x195c40887e90d1a300c0e282e505a6195c40990b5283a09e40c181f096e3178c8e0431f863e0c645428bad111b031c50242d185b60bfc9838bfd05a6031c1ad9479150a2c640c183050b220b423dec26f17211dde6068bf50eee11a45f54777978e2fd4502816b01922a122ebc2d321b90d6e1a3819c862b0d6c1c442d5975a062c606859105aa159447742d5aa72303c0c5859105aa0c0418a8bbb16e2184c5c894e90eee206c44685658e363022168d4e91776184c5c841e3849e52020ddc2d10a0e06ec0c5866105221e043c387e90fca1dd433e85650a56078ca7485bb080209642ff87bd0bad5ce623e84b4902b20543c052b3a566028242ec025002a035a426c84d10a2062c42e5737805a006c06b573585ae0ce41c75501904e5402b99c60b03921842b98c5110af20e9401854538b7a182a8c2c43f088e46127e2cfc71f8a3c12317c37f023a514a298c2011af914b6296862f0a615cbe11a8f4c931326249b64faba14a3eac6c34c2998524e841038d78a14b3eac852572dac12416ab91c3f12e451f3e21c87cea8b31b4ca2c55c7843e571a98dd31b17dd5cae4c6920500262c82b83d16f277247a225bc48126fe12daa2cd45926365c1a5fdc6c90d9e48bc2a7844117f656b2b94c4490da95c9e60d8c1d0e222f4ab92d075260a0ef2b91d6090bc917e62b085f929b15c8621e9503a376540ab8dc6870d0a0f2ab8cd2eb0bc9476e97b845a984b476c8b348a38402228a611cc23184a1c445ec568d8ade5532b36d1bb087a451c92f562385620ab40b1523fa47e0362b10c049088a575ab04c47f07ee0facb04561ba62e5b3ab09c2d705be06caaead3530bd1574e97f909aab5b087c42d559782660e02ac4c66f0895550683d88faa6a71b24367913689e311cc35c84f0a36b4d4c8da553383aa00dc92c512ba6fe44aaa89c2bb055a07e2939c03d0da651642f281fd24e5503626d940c837306e412a95d2a9d306e412981e2a93f16f4b75541b843602329fdc489020d44262dd9108a7ef04ac241912725ea058a9a5c13126954ee60588047026e0a7c21f80dea723103424283fa99b314fc66c85e8a67711442824a9d953a29f4540870314f12a7699d8a9d0e162a3299dc7050e3a2a3a98dc3f525224b3298ac3d524a11de630f81df0ef115ce027931a80c301842b983ce894b1074252530b8d8247c421c9390a4b3013c92c52e1809243428a7c56b2d21129625584a5095e453a96ec5bd296145262219148a213185c99d50af80aa4994034505987b60eea698c049077a4af49574d298d82501266cc6c90ca13306aba8650997f0ddc3509371048e1b64b1886d699630b8c3494caf85c658ea656c36d232932ae14f80472a8132a632f83190521329e334948e9947121c2704c9d86f659fc7a040f781ee4ee262ac7e50f0d1fee93d854f245e1fec257930a966710ccb3649e98b7657521f7c9e9029733140538c45198a052c0fbc0a51019052e62a801303ee052c023801b002a331424a864d0c760adc155864f05720a1c07c80db08962ccc24e85030842108cb3c869527be0fec2de857d03ce15fc1f74b3398aa011c0fb828705720aac07c80db0c9e125431d844b08663314a658cb121c907de6628b33014a315402380d3018a07dc087863b056a0aac653880f193a04dc25683910d2a328a653ccc5014a5afc4078c9d998a3234b0f8cba9667315402380d3018a108c0fbc10f198a02945998c9d293e07da64eccc5014a1254326863b084a48a424c855896673314052810f007a01f432682b7056a0aac15c828903fa0864042873f0f4e07dc21283eb081a102c207827902c615f4a7b84b10bc621142da8b3283ef00f4662863b056e0aac32782b903ce0eb42bf85170d2607dc50385f31511315615582b918aa07f4b158c71007a53a262ac2ab05720a1c146961305560ae462a8c7181f254ca62ac4950c76193c22584ab095e07ba61ec4a9089530ee0f581ae93d312546654925812a1cea24cc57f03cd12566628495124a126466c49258092024c97083db21a242841dc8cbf197610cca0d93510e82419497d8cc0892b331424c8925014a024c15c82b513d2058c1ed8c3b26a213f43a09065092a10cc49d4495823e0a2414694e3092a11c423c810d195130ee15c82ab01f20a1c14680492142035c0878c3c93d30f6c1cf82b705560ae420696bf084a03e44f4806300925c824f4c63b05561a54276803b05120a344f48c8d193a047c9a896e90e8244c4832816f027a30eca7a94052b5a31c261dc7150e22288a4f4c4ed13d230ec0878111266e329a61dc4ed097630ec09e84d102de48143ae8d2120724c5261dd621027e26b24f4c04f09760a24146811f26a21cfc3a0885322625b840b781cd027a04fc2db85170a8232b4107964b0d72586c6574925814a024c144828d1926249420583d5084a13b44f48d292d7e346408f93510e8244c40b7813d027e586c65549e987aa102c82c96951a31249604980a50076343464989252d62477cb778d18924b5b04694464385120a3424493fa893333140a580930afe01f432682b7056a0aac14582b905120a1c14680f9124a15e4321840b07aa10942768499003a005403d83f707f20f34a04815b2cf210ccb5f84cf0c22035c117826f21ae09cc08794f7069e06b435a803513d2487c24d44998c9a) (ReplayFast.packedGroup 6 0x224662a803d03fa4efc39f8853036e0e8468a8d1303fa31541b783f1074a0e8c872843311223fa436595229123534c62a4381a1be17921b7c36f04de0dbc052892504360e047ac8f4103fa0e7c46388911c8e3f7ca09873b20721ebc945489184360dbc0f3857f2db91e362bf83a5073e3bbc448858f0b26258c3c68976918f0dbc052892504360e047ac8f4103fa09e446393bf0e7e1e9c01e81e71a6e2212463c39f1fbe504c46395b10e75249610d836f1eb23d040fe80a5124a0dbc10d80a5049a2faa492c3f3073e0fa4723892528253fde05281e69ddf0e941cf85870b12160444b878d111d330e2c38589112d32761f983e90c1e25dc13588338b2622423c6c6670f3d0dbe7ac8f41034a3cc41c9836f06fe02a447d842300aa0e7c0d28db100720fc41d183e9074247d49e088331b9e1cd49f1933f2262138c6b0813d0f190dbe7ac81fd06de3d021c0cf591e8207f40d290b51e6202949ee890d07022fac6a48403007224ac211895502d2482a5f5cf591e823cc408e81fd277e1cfc3d381e7101a327490d82171c110e060d2839f1b620dbe01a95ec864b07142be421b9b1606961f9801b064a086c0d280a70726088cb0883430bd1086e192927f014e47320d2c32507e60e8c1c08f41034a407c5f582890436229c2f385e9014e1a9c79890df03fe330a10dcbeb064a0694486901f07020fcc1f4821b1e62408c80a88d71dde220c12a88c5014609141b790489ddf2e7416c93070bc92fae1c08f4111d63bbc7fb88830617022c475885517d60c2c0ce88d69fef0c944758eef04363cc448683811e820fc401483e9005a095446280a30116091442a810b17d6437418588d70226048414393411d913bbe19281a5121a407c1c08f4107e6229c2f488a1014e2e748498f30834b0e047a0832507e63fdc4538eef014e23ac79885e7121a505c450825b034a220a7fbc3250436088479881f52d6a220a777c289064a0fcc1d188a70bd2029c3538f310bce2434a0b941f04b60acc16181f911050e0693f83259dde565c0538eef07023cc47fb91c107e200b47a08207114e022c81e810b25fe0c9448a88d70352241c2e5890ca07b029c777838123823fdc7988f41040e229c04590eca02b3d04045832587e200b442a83252ba624521c0c3f307e200bc00d83930702087419d832d068653040da82df072a0afc15a836d2a261acc2a391369fef029c7fb8f1d18aa3cc480a80a31cd540560ea90149fef0e847fb805518aa47040538f312b2e0e4c0518e6b121a405412a95f32079405601c83a11fee0fcc1f490af24b240528e0ceef2382565c7a051c1814e47028e6cf4123830dfc7984eef814e3cc462a8f7312e23bba8c6c967111e164c4b550ed90aa044c74748a19142229c18488d691430c0c18088a0a1bb0fcc1f486158d0a0afc16186830c2942d61268f4107260dfc486509384b6220a80fc3f30a865a9a5fec3f307d22ff27acc3a11eb134de2c783ac993b463490a8585250131561cf8f4e98070fcc10c95d497fb4ec469b4bf9a4ae037248ec44f0846247249fc5bb2b36473249cc2571e6124de49c893f106f0e8c1d08467106e4f8c49b4bf58cda154a5f5c85511d60c4c48a4bbb883601e424396fc975b0ac48764b91a5e211aa53ad61906020c6453a47d98c721f625bdc5bd081e184207fc4f701fd2de610b85e882c3058448183fa96e312c406a84b49633150c6c24abd88b652348964a878aea2a16207888dae6642e4305483fa43a0eb2409c487283d2046408881316f61c045bc481ba0ea2c5a40ccf41040a3cc240ace2703ce3902409c7070e322e0a408cb7d17021c0c5bb47dda1aa0ab41234799857615e448546e7ac360eea316c70905960e243ce87990f0a2094149862d0dcd1ef606e923f0cd5195e1a586568f3f156410b85528d3b2a1c5fc436586ca249c2c6892c8d1b0f5c90246798802478232cc6a10cca1b5a32bc4af2425175e469871111a1159616d81ac8ac7122420d965886b31674a1443358856112a18fc36904e20e520f1c65f030e0a449b081e2837b19840de8562862f0a4462a901e85ab42d414a42d381ea5122168c33f27b90a0e6068bc705a60b4416a8bad0506159455e4283981a0b545d6828305a20c5c5e3834b181e0cd45dd8359102a2f1c32d82d305250c5e1688bc7181a302418b8c9c85ab2234141c2d1181a2f1c1698a8505aa303c32a8711063e2eb46048c9d06622eec1ac85d70cf2204440987910fba0a0c08a869c8baf15fc2c9858d0b0e2c645fe8c0305b2069433a81c50a1207cc10c8554863f303416882d5181e0c7c604442f85ca207218fcbc70e22195416985d7085e195c97c8b1917fa15fc0d0909314090b561688c0d178e302418f82d517d50c7e18b871b05a6196433c8813103642d43cf8293175a0d6c1a38b1904be0c543de8f20862f163418b866d17f90b565e38c0d18121c6c16882d30cde0b545d68abd062f15fc2c9858d0b0e2c645fe8c030342178c8f242d5819e2812168c777178e303418f8c0f05aa2a1434684a917d619646048317175a0d6c58c871b05a220fa346c31f181e0c145dd8317175a1a9c17f82d30aca2dc46048bfd0cae0b4640c877505a2281216acc0d178e1ddc18f8c0f05fe0b4c2568565140a031c5d683011776184c3538b9116e22ff416a8b191812))))) (q (q (q (ReplayFast.packedGroup 6 0xc0e1f983a507d20e843cc4271822e0e520f9c57f0342045c1d283a112ea436c2bc82af05760c0c5888d33072a24320d0d0b3215e40f40d2857f198642cc85788f10abe045c1f9839f07d23414314858719be09c4488896b1216183c16f838f038234dc0d081f29a0b069485990af0d1625fa661c3f307d24ec468248f1998623c44bf50af8afe0c0c85782e3121a162444150b38afe0fccb758d33207b160c2c0897e9a670dec08b81a5207a34ca857c2e7060534ce2bf839f074625fc41f896b0c5205842f18cdf19c234ca81ec68b034936363418cf18d4244da654c2cb19511e36b228d9b1b1a07fc6b445d78bae2312138c39f07423e042b08f7884d7199c2ac4117849a045c13583ef07420e942ba83f304e2179c2f28cf121261e344b385830b0a25fc85988928f1b16043c68587216625aa678c3f3049a045c13583ef04e2179c2f283a5074215d41cf897512c63d243c6858d216625da138c3f3034a045c1358cf10bd2341481e90b504e134161d083a50aea0e7c67b8cff215e3412138c117034a09ac678941704e24376017801b100e40fc0d64271834a045c13583a1074a15d41cf90dd02c24704138898f0b0e3d22138c39f0e0243b413885f711a147064bb870112f543b61cf87010be2225c2c48fd6a1bb069408b826b07420e942ba839f12fe25d44c38705121a17dc13a88ce8bef17dc7a64cf187420e942ba839f0f3e178c333883f04ee3d243c68c9d92fe25d4478c58b11251e0e46788d10e1a234a135c117073e1e0c1358f488f070fccb75430387e6435434986670bc909ae1f483f3276240f41cf8c9d0abe183c8e8860b204623c42c485870b0225ac44b88f304d61e0c9b988bd06062442478c3e9193a157c81e83f30c16408c8e8860f27620e7c4bf88f10b06162c4b3889304d61e0c9b988b9121a0c0e85a830319e132761f483f3276240f408b81a5074a0e8464e897521b615e458882b72e66259c85a892b08463d6264ed03d022e09341f783e907e64ec40d283a50742327486d857916225ccc876896b216a3d6421190dc993b0fa41f993b10c1632749b990b520a943b60d2870d0b26223c85a8898a1bb24bc2c98884a16b0fcc1d2802907d2468435090cea07b045c0d283f3073e0fa481e8cff216a4ec468250b5873e0e8467b8685215f158430e8974a1270e7c7a4503d849a40f208bc24d022e213481ec3ef180540560d290c10cd6404e35081609fef0e7c7994fa387e60fc41719637072120fe41f898312fe1c444864f599eb225644ae870d12a93dce43388610e1a218a7accf5913061c644c54f598e261c3c4bf491f923e24c4389892a97fb1a845f5c161130e1c144bf48b591ba1c2c4744117849a029c42683ef022d21361cf8ccc8437230c45c87011179045e1cf81171af905865f587090e36263a08bc3f3243206941d283a10436045c81181610bc6184c35387a116f644dc15d86650afa09e42d8416182c2213413d890c909b058442686fb04f6245a426c16104f624520b0c1610e121c544c84161930e1bfc4c1411787e6486410d81a502c2045c2f2898304f62434388897f07bf169c495411782c20fcc90c801b043606941f8839f00520fa401686b52682045c43083df29ee2434a3d93ef2d3e03721efc3f1073e0e841c194f71dfa3e8c7d2813d0076015427f9405014a0f7c81d8e2c82c30fcc90c821b034a0fc401483e902c24d0408b88b5109a1c7c384871b10c625644c7903129ed21362f183f3243206945fe90ad0ce22134818827b12221c64481484d87e20e7ca7b88551dc209dc4264bfd834a0e941d08beb04da09dc5bd85b12c0a15f25f5c9170e02244245ac01b07e648641cf83a3005a19ac332844b0bea03720b0c1a502c209ec47d8715126120fe2d589150e1a24422d5c71b0e2a262a0b0c3f30bca06942d3842304f6058438f836f8e3625620b0c3f307e20fa40b087131229045e1f8839f005a043c08b92ff1f4a046474f411787e20e7c016810f0246045c97f8eac843706941f9839f0746179c2f490df0d42131445c88c30e121c044539649117906961cf81a51e9d07de2c488b4834b40547ac836f005e06942bf821b107e07dc7988beb209a0bfc78e885b284a0a7c2d5903f11b65c3c49741f7843607dc41fc21b007a0fcc1b785e70a2e0eb43d687391ee506960d28bfd0072375480a8dd918de31b41d08f5906de0fcc1d183e90bce17a4a0b8517283e1a84446883f1bb534cea0b86a1283d2ff65fe901506de0fcc7fb8d331a6a404caea8bea9fef2ff4798803d1eb20dbc1f98ff70bce145c1d687ad0e7245ea7fbcbfd1e623d640ef8eef246d2ff67fb81f71eb209340a58055007a0e841b783f30746179c2f494170a2e0eb43d187af23c62ff4a0f86a1150a3dd280ac39f1e9e40f40f49014a093051c81d503da02a0dbc0d2839f005e006c6d8903d0a2e147c2938dd523b235da81ec39f034a36c401c83ad0f5a1ce41cf81a51b62526c7ac5015834a362c79896571eb13dce0db8f589ddf08247b94d3787e6575262ad3d7089a4ab25f5c8191e620dbc7a083932c51224616f970286df22440d2836f1b8e31541d08dbd124b00e448ed5db036d0dbe1b78137034a22441b783a5074631bc63686cb07e212d41d0850308b20e840d28dbd0a0624746e748c7a77e1cfc429803d036d) (ReplayFast.packedGroup 6 0x22c4799431f84d60e4a144c26b04fa0e4a135c117034a0e7c01183e9212609ac19f83430bae3df414482df063d0a2608b81a50512174413845d7873e09f41448f4b0ba3188c45c838f92ce17444c14271873e3d2a135d093022e006c016826b04e209f4144838f100e244c658438f96224632144c3a5073e00bc00d83970aa60a840d6427184d6424c08b839f00460fa47be827105120c7e1ca970306d60c0c3c688ce85130e941d082af05be15e464e4271900e0b8c86a877306a909ae08b839f04f63df401683410672006c4c180d7034a2c7c822897f06da1be44c341f3ae123d2a0d0c2af0af1045e0d0839f022e3d220ced04501ad045e1f9819d0bca09ac08b83a303e60a24138884d21bd09c61388392851309ac08b82b5072909c61f985e906560fc485f86b283e70fcc2f4826b022e006c01682e105ae0e4c19f80d6833b09ac0ce81cd022e07cc2eb8cc304d651ec425819d022e0e7c14488b911c6093c0c388cf196a32dc138428984b60954b81889c84e34d4cab041f384d64d1408b826b068207cc0ce81cd0bc606842e481a5074a0fa41d085b104e215f499883692ac25cd41648289063e25cc4b3870112d50c7e0c586610a5a1f9c39582948513238c472870111d109c60ce81cd0bc64d1c1358341022e0fcc1d2801b00520fa4016836d0d425cd41c782ab05c2468490980dc84d709c4144821f033a045c18f879904d606941f988a50bc909ae13881a1034a0e7c67f8cfd26a609ac41f428990961e640ce88a704b62432138c84b0f3206740e6839f0512229c13885d71e6607fc77045d7805e006ca4a4289822e23c411285d705120fcc0d485e48baf0a244258799033a06842e481a5074a0e842f18907121a095431088eb118a060c29687e10fd219f448490250bad0a26478819d039a045c017801b219606740e681a507e623f414496eb107d23f64788117044923c63cc819d034a0fcc1d2839f0442243447588d711e2179441f8667114a1562478c39f0bc6241c0c58ee091d706941f983a500520fa4143866b107e05842f190150d0649022ebd2570bad23468fb818703122382425c39f1095229647d85a7107d22862d389308f330e7c3cc884b822e3c8a3ccc38703490f7e1ef883e8c271e644c5871d12b909ae1f983a5073e17a42f2821f04d514a600d802d01b90c7e1cf831f26a633840ea8cb686b711944a1431f99be075465a4289805e006c2a181b2833b0a240ce86650d020fcc1d2839f00360e8c01483e9005a211492b85f505564684a9d419d91420a240ce8271034217240d283f3074a0e7c1d183a1114a0c7c81283770bce16c49b8861306b614a438e871b12aa133c4a38465109624f2294c96b12ee23cc472850705960c043308528863f0694450831f17d52296450831f034a2fac14482711142045c0d2839f07461a0c35090df070e337a450c31f11060a240d2890d11420c2c0b048a1863e0a24441890d033a06941bb937111420c2c48848a1873e0e8c38c8903099e23fc23288fd109719bc61e4289863e09c40d28289109522064c786ff1315212e18f81a51102220a0cec31f034a0674441884b1103226438a88929097069408b831f033a220c425868111020e7c33288930e12095c44d8cdf19e1212e44188970e36224a3c6c0a10379175e0b0890c83cb1c144c3419d863e09c40d2819d0f1a231442581e50bad212e0d2884b11aa1a0c1f983e926a60ad412388cf0c1e1c6c2d188d090971c24467478d833a0c7c0d2839f0f1a228442586811a6522861cf86831a65212e0b08beb12191e861bc82468f1b0c7c1388117034a0e7c01183e9109607940de80a10f1a1e844c5871d0e0a257470289908f4306943cc87110dfe38144c7478d834a245448886f90e1e245c7028902833b0c7c13881a5033a0a2641f81e587e616a42f241bd9c1e5cbc791419d834a0c7c0ce828920461e8435382bf226e19940b08ff7070624320cec19d173a069408b8271063e06f41cf81e51e6622841c188ea83cb06941cf81e486170b9c42241e59e660e0c18541bd873e08943c68d051a6e229c45e8b9d0e0a230c81188a511423cca0cec271063e068408b81a5203e23c405483f30a86179c0ce81e5030617241cf802307d202844b181bd1eef0e0c1c38f76837b243446b88c5120e06f44844963874a0fa41d0857d0b4a4cc4818842491e3150c1f985e4863f09c408b83f307e20e8c47882df12c60c7c1c782bf056a0db41b386b307010c7e01688f112c634dc19583f1067e042c1118117073e35f418f8e8090970fcc1f4860f0b3e179218fc2df073e008c1f48395063e04441b5884b014204fc7074d3787e617a24b1c8f105be045c4b1838f06861b4c1cf801b109a58e49a94d0587e616a42f34963822e0afc15a896291e3341444d88f1034a224c3809345112d341668288f1022e0e7c341836d071e34ce66593529a0b23c408b8cc385660aac4b1d353072523c608b81a51132224c38686fb112e43dc44d48338e1e240a3ccc7110e2e2562294c5290fce1cac14942718342424a0f9c2af210506862bf83f32dd60e7c08b81a503e618a466f857f198606841d283a104e220fc0b09353216a1e6486d8b111a66241a3ccc9770b1a258a138c57f022e0e7c0d281f30c5218747c0830303420e941d08271055e0b7c2bc883312ed)) (q (ReplayFast.packedGroup 6 0x6941cf8117072e008c0da87730b560f7a0dac023022e06941d2839f036a0a842ad83970cda2292150c023120e06d414a821b0046045c0d2839f121a0a8448a883f0b963c2418f88830316062446b85f7114d0c7e011954085430e941cf83a3095a240c3838719122e2444341865919961b2a0dac21b005e006c150831f0bae0d241a581b4863f0c7c2ebc0230542069441f85d724ae19822ebc02f003651b218fc2950436008c08b81a5095a240c48687070e32245c32c891085430a5410d8023022e0694150831f095a19b436b89030d420d1648b870712190c7e0118117034a229448a839f1e961aec1d28fa70aa6199c34589108543086c150834b0426008c08b81a5073e24344528f7c8543086c14a81310046045c0d283a5073e229c18f8345054222942a94345922a0694017801b069e06b481f89110df240ac48b431f82720e941cf93d106921cac0f942958436008c08b81a5005e006c14a831f122a1b6c1a4834b068a06b40da866d207e1b54809890c868b008c18f8915022e1b6c1a588a70692235c1cf96870bae241a18fc023022e06941cf884b063e0e5c4838fc50d723d2a18fc39f034a045c42587bd152e008c18f8773120e2134441818b03120d12426c5ad11f50d16453834511ad212e425831f834a1ad418f484b834a045c1cf8a970d6a495c011890d022e0e7c017801b0cc23df410990dd036919860d2802f0036229447d85ad03650a5633082948fcf1e3444947bd9e121ae4782478da0f624aa330c1a5022e0e7c7a586b91e890a5610d8023022e0694017801b052a198436d834906961e340da866d17fa1b523c6c1170db60d2c0d2839f0f7a42f43c647bd822e04cc36d478d917a1c6c45c4661852a16a60d2831f804620fa0c3c3a5073e061c0c488e712de19d42ad429584360c7c2d48783052a17de1a2866a852b1e0c47382cb0bee239c08b877312de19840d2839f1132062c784878d05d21a6449882950b421e044c189790fd2186433e478d873e0e8c3c687998cd2112a3c6c01b005a1ef23b9c3a5073e1dca3c1c117074a0e7c3c186671142154a3c1c02f0036495c0d985f7a0f624c22d4c31f022e0e7c017801b118216a42fb896f036a06c440381eb130609742e68f7e8bef00bc00d903f24ae06b22d4c31f1182086c08b83a5073e17dc2d487738cce156a2fbc39f0ee619aa2d4c31f12de23042eb88e6863f086c08b81a5073e00bc00d86db0cca0d241a585a9036a0c7c2fb88b30ee704cc85e45f78e120d24471870906920d2c017801b0cca16a40da88b90baf0e7c0c68ee0863f086c08b86db06920d2c017801b0cca16a40da86d50d420e7c46188e90bae25cc2e6831e8b530e941cf85530ab616a4a6045d78cca045c36a86a1130d0c0e33293788437086c431830324ae2142181c01b005a0a3c06b821b10c6008c42a81a50bea219c38a88608437008c42a81a50e3621820dcc97f130e1be44c141a18e0625fa011c1a1022e008c0dc821b04f609f445c839f00360c0c395962d21790c0e45c839f005e0cec0ce94252179086e0dc802303420e941cf83a104360c0c467827d1126175c16b839105760db41c589870afa17dc4ba45d791720e7c39588e3030e3b82181c2750045086e13d80228373008c0dc87730f0609ec08b86db0bae069410d830306da140c9b847838ee606e401181a1022e06941cf801b005a029c1a08343067a1cac85e821b06061a843bad3cd01bd1dce9a281b8860722bc38c88bc84db0cf483441b98372495c0dc80230342045c0d283a5073e3d6413d827d08460c0c2db85d70cea0a7c2ad41b98046068408b81a5037209b43b9827b0606175e1cf85d68ee70e7c19f8303014e42f4395c1eb29810e2e1f983e904ef0da4ae4426d84da0b8c00d802d1f0509c6171836d27061bc2136c2e3037209b409b93e1072109b6171881d03720b8c011826d07160cfc09982e30046068408b81a507e60fc41cf802f00360fa434f8277084a138cb81827d0b4206b413886950c1e1864ae286350de22adc7e84277804606841bd8117073e13b4a478667187609dc47388c112de571418fc18d1e1109de1cf82772b8a0a262e588b284ef36b4b748fc684db0fc41368023014e04ea136c127025204ac1c8945d06ce53da0dcc1b92e6e0fc40169155020d06e6b9b8023034215fc08b81a5074a0e7c00d83a3005a037c6538289088e06e438686fb11ca263c1b690a927ca0d5413b8213112e156c4b585cb285506e60d283a5073e0e8c473898b059e1c0432d899106da42a49f2835505fe09dc1368213052622643c1855b0f0e25bc3ba818b03710a26011819d034a5cdc00d802d01be329c7b9839f113e41e41c582fd04f60d520cec01b04f60232011c1a5003600b41c98289289e0ce41a0819d07e60e7c01183e906d20db41b58611014206f446788d50df6234a144c117034a0fcc1d2839f00460fa41d08289072a0aec1b4836d06d6184405081bd0afa233c46a88cd0be23e043138fda85130e4c0d08117034a00bc00d82e305c20b5ca1e82892c5a3eac181c8c1117a1c3445c4289803600b41a180d684d719bc06f41f789ae1b920d0c26b27ba0a241358117074a0e7c1d0831f04ea1cac05385d110fe06842ba81f71e9106861f983a507d20e84181860f03420e42395c39f1172175e05385d19afa) (q (ReplayFast.packedGroup 6 0x2642144c38f11820a2445c438f871e173c2e6896e830f060c0c343f187ea255a0f2c2b903c903f627680fc87bf11a441b439f8cc60a4a1c5c3a327210d26a6b87fa868b1a049ba43238d06519a18ec31d064506e61bd81b886771c2461c431f87fe549a18bc47d2a410c1601e83ac85ab15249fe42a184e6580214ac66519610a3e216940c80c31054030428186da091a0c4c6b5031109c627995fc84d71054ad3421b80b645020f2c2b12531078eac891b283732f94b3f419d822a45b205bc3f5016d06260d281891eb2108c0c4892f034a1c34495418984360b8c34081b5074a0e840c48fa307220ad415d836d06ce0e2c89b925711d223dc2be86530cce0c3449a907b033906260dc8423031106764c3889b12f625cc47485cb059a062c18b4189836a24d410d82e3217e0624099819c8313086c17190bf04fa1a04011824d0296300c17f83f307d20e84052970304f642042bf827103ca008c92b801b005e06c40f1892b1152203444285cb031235ca0f1c8cb111e22cc47082cd03c506e60d2891f0046086c17181a5036a06e485f824d02960db434083f307e20e8c1f483a104d642049f186950b4218d484686f109c6183c074823884d7086c171963b034a06d40dc836d0722006c016826b05020cec06c428191ba1c4c471426b851e14a210dc117034a086c08b842311f5086e4818713121906e64c3871312bd06d60da81a50dc206e438086fb131506d60d281b5043605841409257052a239c33190812c9215fc1358930852b069410d81610502197437d81b5210259242bf892b04d741ec2d0826a8503250437d893c84d70694135896f1306239c44c8979059a062c2f8867d05aa1faa135c67b0df61a6c4718967112625d414082cd0316141c1359457128e109c39687810fc20a4435d852a84d710cc294421b84361bec37e89548437260c383895c836b045c0d289150df6243208bc1b5034a045c211893083ef1fa433e4161803600b4653963b02c243f20dac1b5034a1c54211892a83cb42ec30741b5822e06920b0c39f074612ac3cc40fd86160d12011c0fd004606d4087801b005a037c65380d6822f045c4c1871f12b9045e38a871712a903f692b80238046069441f8161036a07dc0f288f3022e00b408783f1021606941cf83df206221ec07e8ca51b1a0d2433885aa83cb086c2d441618046069441f80230436244208bc023034a045c48889170df224540b085d70046045c0b08911034a245c37c891504d606d4087801b005a50ba0b0c1a50046045c48889170df20a8448a4117834a008c0b081e5034a0c14011826b036a043c08b831f06920a542d54349836a043c00d802d06910c7e0da810f022e006c01683490db507de0da810f0046045c0d2801b005a07dc13585f7063e0c122fbc1a5004607dc13581b5021e045c00d802d1222245c37c8915063f1a9c199877484d70c7c8cc41f7804606941d283a3215207dc1358613122220cc48a426b836a043c08b801b005a0ccc13541f7836a043c81583f1005a042c0fb8106860b220438887051321086e10d82a1822e0ccc0da810f004606941cf801b05421b6c1a3829f0bee023485e8705114d0a86016810f07e2042c1cf801b05420c141a3829f114e023485e4305873e3a041cf81131e650a8614386711b1a00b408783f102160e7c00d8705063e23dc254830501b20b6c15085f7850e19c46c6839f00360d1c14f808d217a230a10dc1b5021e008c0d2801b005a0e8406f80d72966175c254821b11fe119c48145d7836a16ae087801b005a037c2adc66f073e0e8c22543498952037c0d281b5004624441ef84a9022e0ccc087801b005a0d2406c43338ce21a9c19986d686930b6c338810f07e20e7c016810b11e60c1414a82a1a14e3a7c7bb93690222366a14ac39f00360d1c14f808d0bed086e38e871b12a906d615081b5052a086c01181a5069220fc38d871d095a25521a4c2a1036a0a5410d81a5069212b41efc5ab12b10d262d482a18ab606d414a821b022e069415084ad0cb20c2e2eb871f0e12257a150c30b054206d40118117034a0e941cf802f0036495c0d987830cce1c541ef430b834a06d40e6830b0691156e33081b5034a086c2ad82a10f061c540118117074a0e7c017801b2a7a199c1efc3df0aa519860da81a50ab60d2615087830e2a1e32150c29504360a841a481370cd50d2615081b5052a086c0118117034a20fc0d284ad069219c4866831e8bef42f445e42a180460694150883f054206d414a821b034a12b41b7c5ab06de25522d5c71f0e3a25fa18fc31f12be1c144ac431f8e3a1c2c4c742a1863e0a84185c21b052a12b40da81a5061616aa2ebc9870e1625522d5c8930e3e222a2adc681052a0e941d186cb06030aac42242a1863e199410d8295095a0a8428b81b5022e06941cf83010c9232d436b834b11a10c063328681074a0e7c1d186cb226e196435388b503163bf418088ed0e1623da18fc2a1063e239c498855b20f622622adc1b50596045c0d2839f03163c242ad8ee90b42260c4bc825f0c32427a2adc1a50c46260a18fc2a1036a0a5410d81a5063e1c541cf88e30632062c09b8efc863f06d40d287150fcd0a860da82950436045c0d282a1074a0e7c256831f2ae6253c38e896a863f1dcc4a7871f12cd0a860da81a5054225bc38a89668543) (ReplayFast.packedGroup 6 0x24f4aba853d26f5251e10995b89287423cacc4941838e15f249ed52926ae53322f5d22f08921104937854f0bd524de1028f32926b081479f4931a24e3532497c447259924ae9848dc887c704dc1f14923a7725334a94952a923f04f409f952e922f1114b1090ea922b11148dd933d24bd244e22284b72e0d046e23c811a922310f49174017802e4f62471c5c111c524362df954c886b10ec21a87e29213071cb984907885a1162481c517060923fe2de94b11e8123f61bc96b890ab21540b148fb823a3c8247bc0af01b923ce90894de91e304bc24194ab096a178487892fe91db11f420c911f22b123ae12682ff06fe0e4c57f48e9a28e0fea473d2670e6d22d645a8e9a91cb162c03640adaaca02b2468c41911a1238e24383fa91c3106caf748dd849e2e2a46dd4212bc612240a992ac91af087ca5748d5827a3ca49aa8e7c91a7565c79d48d1890e17141fd48cf8ece50da466cb332ba10f8e0f583e2910b0b1415f815b224119869848d6e847b10742de823d10964ec433093bb110917de03b85f69197106423e911f00ee1fec2e28135230a4d6a2ebc5bd0bae10749d848c5912e3cc41c18f20918711f420d83fa9183178498d48bda612360a45cc20d0d8204848f548b5815e4fec7cc48b3888254a48e948b1832e5272457c6c1225122a609388a7815e229697a87ea914310649d9911e86af139c1ab84e0913b2f34b6d91ec91370dfcaa348998ace5902445c88b1ff9225e1bf91a2912709545a2488f88324ec482b83fa909f0484427488b827a04fc9aa8ec6910b1b4c2f2488384321b249b94881819e06ca43fc5cb0c1d006e00d8bba90f7006c92344b7803612da433c01b2a05218e00d912a90c3006ca4548558036483207bc01b01ed214600d8cbe909b006c99341c38036070a075c01b01d502ee00d80ba9097006c82d43c980360f22424c01b251d134e00d84d2908f006cb1841ab803606aa41fc01b24c5182600d8608907b006c9e548378036444a419c01b26fd1fee00d936e8fd7006c96047e780364a9a3dec01b20a1069e00d81a687f7006c1fd4799803640ba3c6c01b202d00c600d80308bd7087c5fd85ea8f07087ca0546618036416cb0486608ee3006ca1c809f224d0f8eaca951f2bed003e00783e30ee2064217dc6b105f51dd60eb9202894b006c88e841d00f20eec1dc853d094a4524b9045d7803616f482d841d00ee58c42eb96090ace1794b7694528ee71a14ace423d8b7a107411e93b10ace175a388c739250d19de1b693708cd74b2c9594663a6b2111409a933522dd1986112935c8bef4284222813522de4924b3445d7803616f420e80792e5a49020d8c1b1035e05fc33b86508b9b0ddc30382468b9707142cf90b88b5716fc92f8bce8ab7496ca7544d589aa2a9c55f8255159d135626a8aa304ae2aba26ac25304be2b121f9d62502d205944d043e980f6123498143df8ce645f21d2c13526b201dc241819687473ee47c34197803602bc02087d5020e4bd40b1962301d203cc93a819701ad0e865e18bbf08ce2ef21add17123850c2e00d812b090602bc97f92f5224e010496084b5265a1354180d62324d6058a177d4a521d5072e00d83732c621b920e3c01b038e072c0184289803646545f982f4836b4e8c85c8b168343057c959418982220bba0c3c4dd2329058620583d5079a597c1e54117ad6a00be7cb802d83be076c77b4029806a42dc0414023823e412200dc0230036045c0c48029003600b4657898a805b006c1d183a1005a252c9f18848805b0c0400d846712b900a60168161084600a2016c02d003600bc0c4830b04fa09ec0d088991182061c0da94250ee60a24775430b85c60db433141b586da0b8c1c841a5834a40047c9861f200d06960d28f910c2e3e520d2c61b0c4a400a0d0c3f304f617a207ec2b122bd00b600d81b480530e8c1d0835b126e0f7c4ac846327c6252200dc0fd02c2108c0d2830b0342175c00d80fd02c2108c0d2830b034219bc368866a803703f40b08423034a068434186a10b560c2c014801b005a1b6c2ad834301bd03f69a286650b96069418080fc805300a4180c42302c100a63ba86a100520c043884029834a1dd434183f3074a00a41f4830b0b9a17dc8d093530cc11dd60d281a1034a4d1407e472b8556052c126838c8e231a0433291368d4f0d049ee466ba7d60f7a096c12d2c21173615582b50b9916a615f8394834306844c785a9130d198e1ca81168b570e941d185aa8cc30fcc9ee85e70db5197615782d903c517de3368d8c82c305841f4842482c317dc0b0892f125624d438081a482c324ac0b085f7125e069438d88fb0c2709f416f90be8bef05841738189108a24c20b0c161031224c20b0c5f7125e006c01685f502c22fe22fbc885125600bc00d86890b2617dc2db8923031224c40d2871b0e0223ec49a836d04da236c0d996d48bef24ac0d281890e361c0449888fb126a19b42ebc36d1b1a0aac2e6c14b049a0e522e5c3011b1916ae14386710ca10dbe3508e3686170dbc48189110e32243207ec0fd0616240a1adc3df126e515c234835a83430684383870112b106860d089548b531c0438c895e8a93539c6c4452b86d603a458945298a46149c7ce4507807a49c2213c2b1058207e21efc83d07be211a1c7d12d01ea139a08bc117031224520dac189036a)))) (q (q (ReplayFast.packedGroup 6 0x1e5e22092bc8d1b49bc4b9405380a601441ae8b1c882b084479f43d78d1a10541eb971b1eed1a3620c83d70d1a15acb8d845708a21e5c305890b0dd2406c8e985b29eef0f5c7bb5091842234ea846c3d720fe14d4a5a80770d1a257c46883de968b1224454400d801a1d72358c6b107f529865a2808b14c1420e2449664a0f31aec35e8f92a0df08148cf5069885212c2831c6e3178d416e018864b0301415e93a833501b1232643286f31191414683792768bd31b242f44f57846a3d5a5bed37112c51c765be84ed0e3a1c3c4088b6505022dfa824c2351ec140f690483bca05f0f14305502b8a3e141a482c03b120940968378260916301dc458501f80724a6a80cc0372789405e30b9110a02b5ad458a4923815e55d4491485590aa449a809c4f717f52156241807b008e04ac97a88549fef18941344bfb880e11ec0898bfb22853e9e1ff93109f470ae415b8063106d33fe1e593ad19fd3cd63128f349f07101c011494f888a253a011c0350045251629089449eef1e5c1354f73803e037a458c127248a22c27b7c6f320c6037a7acc6392d51253e88e8bcd0a7a46ec0228077026a2c8492a894e9e6b14849de4f05838607c271bc47313210c962d783250b6d381616096d89b1b00d4a034d37a28e5a32699c13f228534b6290851f1e0d3416223843f10cd33fe379954892bf0f5c2b584152d1e1a32444c05502420dfc4af94108dbb1b744448551077924461268495042e447448842958e062c1c14a8b389223153c488926c96eb153ca5d4a6794ce2dd45eb4cf388124b92185c12f24f60c2a678d50f218e4fa2670d70306d2460266fd6e50dde1aac1fd4cd9872623145e94cc384322f6265fc8612e4530d69ea87df271d2ae65838ab9167930a684e89d8984719940f68b9898432df43828b64983f16fc2be4963ac86258c60f871d0e1630d260fc9632c862f8c3818bde980b2f046028705181130761fa848108fe507c2f24c1b980a302437c8c0697e32f0438b8c06912b32dc44a807b07f529b6aab8a6c8baf0facb51423d8bae08f2491d60f124506d62bf81b48bf310042fc465d85ba19725f4c1110ffd2f66a6a8bd8965741d45954b9f88262e7a383c7130e0d299e38a8a6695271a0c5494bbb84162eea4a5c5431295236e20d88da8bd758bc2f543df8d0e0f7a0f2c41303c92266299889883971e240e540b5890a02d2486c53b12192f9e03d922a97cb14cc66c462d8b9230a20ddc58503750d7e1af862c950f14245434bd9826e516242fc5c9214918be102862e8d131a2442f484d80f621325eac3ed2e011dce16182bf04821dca229c2bb00c502d605a845283db495c42281ed035d2efe31b86450db129d615982c303f11dde3bb8a7517e22efc382877691bb549446e8b048187030c00b4bb9aaea4b3a5dbd1a908612eae00b93aa9753077c6c74297852e0d3a5d2cba51c7e04fc7574ba5828e05046f24b9f88ae4fe2538cc1b14e230725a0cbd316ee09645934813890a204a557c2df155d2cae403907d035d2a3659586fd0e1e2d0251eca8d147a2a5438e8a7a947b1c7c51e4a8d951a2a2c38d8a789733201c50781ae972f307c60e86ff17a529d6381942c94e31be460f4a6594ca2ee45cf83131755298e20a83752a3129065208a7b1496094c5314a419482095c12a8a429483290412f8a6094db408ca37889494d35c9c5348c210e362f5a534c7150e261c345ea47078e3e1c1c5f44a678df61c4c5ec4a65950629c41868a68860f29d45328a6d060e299a5cacb97172a2e6259bcb2b166e2ca25d1c3790511206640c8d8a9743308cb3d8c210dfe2f5218ccba106320c345da4ba197420c1c5d24b5397be160c5ee437586f20dd43084a938cde42c2548c66f29d5258eb21909518361c145e9458f8b1e258a547ca8b151a1c04547458f8b1e164c548458f952a163c549431d97462d4c18e8ba906122eda19dcbe52e3a424419d870d17cd2e8e1bd8ba316a517de69685f6996f1ac417b4cb5882a16f42b596a29963408ca3782f6994f0104093808c993b0b0422d8864987b0de49b84c3b8012504261cc7191edd2cfe070934e8233046423c8b3e8047013c0114c03809e417a5fec47926392fce3a0906522621cec3dd811f028e101c5f994e297f71d7c3ae875520724062588cb111dc52fceabc94a297d709bc52b4b11962235fa5ded6471dea081477f4bbb83fe35e25cec2250bd92cce85c860c9623082c79a4acfa972256417a888c887710ec6794aaf843e52fa553c47902324e62551c48310952a5e5ce80da947b1c6453e472b856a1caa02bc057147908f6926823c949b03dc22f488f91a2223a0b8c38709fe05c251ed58d2469268639c87ad1711264608f938c931752e44c5498fa4fe484a4c5d6d7091e18e42ac4987811e02a248dc6e90a0902c605880af091d246648d891908ca24b24c1c07b064f04ec193497f80f602bc018497bad4a183a1adc1df02420dfc1ad49798442255a4bbc68b12eb306c2118c048d3b28f434e497380f64bb41fd496f83b63be24b5d6b51e41259e3148aee843713f44f840bf82fe011c03c821b2aea06cc05d80bf018602b24b1ca4b14921634526495facaa1cd24aed6b51635256615d90b91215255e2a7905492ab084479b494f896e294a4a5c21f20a9252603d80af049a12540258213053e) (ReplayFast.packedGroup 6 0x7f405386f7046a07b482986631dfa1d3c93f877f1e12529c78646f79de21de4737466383da0d24738421585fe04fc0898ab32a0229820ebc1d70cc6385c33182150dee5aac45e8e190b764d640fe93251c1d22f670f88bd2d5638a245ec0392a9656ba37bc6631c2e1bdc2f786632282077c036872f0f5e536470846638086029c3318f4903da3caa1a4c37f027e044c1a446638086512c33187ff874a10344534663ad56029c9ac81fd0cc607b43bc95931d351de609f80392b75198e3a38f2286931b7c9804043808601dc2f7877922823e8c331823520a61d3c3bf87ff2896343c7d683492cba3fba3ffd0530e961ecc89f81352142111420f91971a56253a3bcc7470def17bc331c0a7223a512c03b81350cc6428422293e11606107c2119197096e44cc37b89631e611d4627b87fe83af029c3a88e170ef207d46fa8e0b0c3e075c9ac81fd00da1cdc3bf826906fe22f493f8e0c917b0e5c7018b308ef3385c2f791410ef2578470847798bde37dc8a096b51bfa01b490894d88ea3029c3a88ee92a663caa3a8c7790ea222f44988409198a23c401f81db203e4f1409e813f21fa11f420685032ac6593a478c40900ee00dcaf0929b24163de47bd813f0a0644dc4788e90917b24c476e4751926222f41cb81f5127e552c3a88f2c927f3dfc0ed86170a422cc245ec8bd12635ad465f9052917b3be48b68ef08ef317bc8a087791dd222f4a998ee8917b3e2401b932323be5bbc7cb47798ef254cc3bc8135088a57848cb90951f0d1de69ac8135088a07f48cb877910ab3bcc9848ef68ea3185c01f893e875304fc90541ed809e22f203ac0751b0107ae20583cf2d22004ca044075926234ec05480750bde085c1d481eb0a86505490c960b03da16fc54d85b107b21d421d4c3a900ea17bc42a919f1afa244680f8d8290ab289c01c9233108345546d243a980ea085c2f7847d081a140cb5f911f12220ea41ee81eb0a86505490c960b03da16fc2d88751985e581c2be43a9849a11f488f89112332085c2048d7d0072482c09e813f09c6115c2288d4d2afe4b5455e407581521d446a385bb0bde0ea46a184051082469c69f80751a82102c1ec8d490c321b8c1f1c92719be302203ac0390732350c27b844f235a1f0403a87b1086634e43d283e321d521063a883a91a86351c2dd85ef1a8a21046a0840b233e34fc1cc906d0f4655ac42a8d389083185c2dd85f90dc635221d4c7510bde11f420685030752469c69f96bf00720f646a0840100aa526c398872f0f4a1ebc1d583c10866113489592be87531d446a385bb1a8a185c42096951a7e0ea4843873100da073476f8d3c923f1404a6348419a8e351430b8503081a11f42dd85ef1a821584ad085f91a7e1b84a1d84e101ea44b4323864b0b8e15d492f90f510811d463a8840b123e30d48d383d9084a13b420485ef10aa460401c90a8986b247c3a8840b081217bc8cf8855230200e46d48d5309ee30d46d8485580f6120c42a95f5258d467e20583d5233a012c0b094090a7a10a422d9171858215dc9d6491f8ea245c43a896950812013c6be80392782482c398813d027e247c1d491271ab546660a58c508753147c3f987a50752567a45ed5f320a51d463a891a7233222f48cf8db4a3331d440278d7f234e20ac39793c11af91d463a89198a33f407c6d24dcf9b7a47d46e75199a14235fc6c28d872b4235f23a8c751117a35fa495c92b1b6d2e3607580f8970b0cec18e8f408ea30f742818d7f1b0a50c43dc90930ea233cc6a64af5971a2bd412f8b84a2fb051c8be43a98752465635a93d2926324c469d518d87b6579a854cda9215236c28c0d29b241645f609f8d58926310246b18037241604f409f8930944f4a6c6c148439086337c51346618cc235aa8b8c3d92d7d45b6adb906ca2bf1cbcaf8406b806e01aa1e1c3c31b0910862108c10a2b3140cb9c5155a61236a23a3c74720a532fe037874a8b2b18742ca48c187b2102cb8d80771182109465f8c26a287140c8cb88632e7144ae89584e2a283102c03b804502c20f54a04855d087a03dcb5f845aa26f104c23e83faa2571e84270406b8d16076c290806b27fe16621e1c3c31ac52d26a768c5691bb23745a44ab3ac4e2aca894c1fd1711444e74d8127116944460948946924701ec49150799e4241e479850fd874a3a5a876c3871b793b7e09b8946841b083476f4913826e244a21ac4350e45294e02480c90771250e27384e5090a121c529421d843a5434099829f02fe250c0d74c3b849a07d480a4b49a1da2d220c8cc3b032143de0fe8259293a043c8e150f189120fea876d2c916c543861e284e0a1bb4b1430450cd8f2e121c69b5091a3e605b2769d0e11711229e241812b114d230609a88c126b139e676985231cf134f68488d3ca197076caa850c385f6555c8ea50bf91a21e5c69b50b7827e4a7c97250b582264b8a859d20b027e3a12858c13f2dbd42be85e9122a15330d46a94b91a35a113c5c850a5858254c284fc59118253bfe10782111dfd4276914971b2afd425601b929aa1271114b394a53a1ce294a69bca5323d2112469b9356a03718dc8614f77aa264532454c489083222a25bac04922a258345ba80de8d631abc3584d3186361784183468d8a961a3244ac2f70d5e22522d5c8e31a6216ac9ab4b1d8882116a452c4891149)) (q (ReplayFast.packedGroup 6 0x4a6c3978ee710565afc1ea8ee2904709fc0398143006a102441189312bc2482c09f8c03ad2a3a0a498ce89027e460a411c27f0def01cc18ac035081202ca13fc073011e0514b0f831504fd19a60f491091e91156e01a96b121650c560a180730bde05146698f5d1262300c20583d502c21cd4212844d0f8613b4236868b1ec508deb588f5e828b5ac4772414380e6023c2bf81e7028633344b08143828619a41ed823700e610240a288230ab65af427696b11d0a044485b414580e6050c33483db046e10248c486f7062a5af427690b71d0a3a3c73f83831305050e33483db046e01cc2048d67028a0bfc0a196bd09da33547728d491cd933569b6873b207233cc742803b1d1d08de04780730afe079c11b8669199b3354262c4c5199a330c7a544c580e6131401a8f3319af4aaca094cd580fa57148814669811e01cc2bf81e704ff01ccb588f44846f258413f8237049a12543348cd3ad6201ca411c24d092a008c334ccd12bf23d7a2adc24d092a335cafc8f6684ff08dc03984090dee0c5413f92e11ebd09fe1ed96bd09da10342448073006a013c03e8409023e4d444c18abd0e761cfc1bd813d2072214c84190ef00ca408c11781cd09d609fc1168541231a16dc334855a8def008c971811d1e6d0c569708f66846f25840398035009e10246b382ff028a050c24482371dca047c96d903a846f359c17f840900e605140a1848926da1cec81c92db22750516a4180230e921bdc772414380e600d4027824d08123d6c7738cd519a6047c9a88983041e00ec81d873f104605140a18853046e01940ec82a90f3a0c526b3c0730b9200d4027807d08124724116808110461d0c39f822f0ff2214c03281cd04fe0dec4c18f372b563d8a4c1c4fd2dd11f1e80094d91fc91abe4598efe8cc7047486486628bd30f74b5f445380920eecb8d9317130616aa1e1c2190bd101ce0538072842f122c246941f26b901ce039808f0f8e01d2039c0a700e6024c1e18217188e5b421e1c07301261024047807509fa352402485ef1ac643441e1840b07aa0584a04971b077610a43468d4c878735fcaf08d8480e7029c204808f00ea0f0c0398c6718ca13f4b1e8d491b5a357403d89491e7a04849718abd1b9604f4206848908a61e5c4b483fb07aa1abc6add1e923391f1eb1e8d7c80e7023c03a963d1afa0f0c0478075081217bc27e8d49234e01cc1098c2f1ab61f1c30b840b07aa05846a3855d1a972c8ca124c2f92925414478c2c5056603e2039c3c3234e1024047807509fa3524049804b0bde01cc20583d52812467c0b0919d0a7a0f7c6a680af291a0554357896880e70f0c61a91a7011e01d427e8093009601cc3e3845311e2185c6a393e12d6e256c0bf94a9185e32dc44a91d7083e294a617c0af11be563c08792e318bd256e03d8c2f12fd114e057807b0096102404785ef081a12241fd815512d2528444a897f057a114a0aac489027a055455e810f0fd51f1e1e191a70812023c03a84fd1a92256a1e1c08f00ea102427e963d1a920f0c3e38c671b5a31946ae804907b601ec05783bb077214d4b3e88b326ae3cf409092e3157a372c09e840d021a1abc1fd4abda53e44ea3e3c08f00ea0f0cb1e8e031afa0f64205971b0812023c03a84fd1a92012404994090776110422485350ca21f1c4598d4c8f8f01241dd85170812023c03a84fd1a922af46a58d6700f6048436087c69c07023c03a85bb0786102427e8d492c7a013c03985ef1c0635a46a9915f1b4a00dc3d791ef0ed24e1cadd8da908e2113409e840d12d20dcc2754e038812023c03a84fd1a92012404983db20b20ee428b8e031dee00dc8ef929b2b761cc409e87f326d6358405788b302524fec62f4ef7988622cc6a54e038092416429a851707b61024047807509fa35245418abd806e477c39887f311724dac7a04a8380920ee46218d4b1ace19849ab807b02421b0420687c790662a0c5298a0287871024047807509fa3524b1e85ef078636b46b98dd12bc21f1c6dc43c38812023c03a84fd1a9258f42f783c31afa1f1e205804907aa50240b083bb0866110422691ff08d6142428587c7275a1ce455e91df006e352a1e1c3c31afd352608a90b69a8f27fc2118a1292b7023c03a8d5d1ab6256c6aa4d45842e5b4269cc40d07164aba4adcd3912b5350e90f92009a83023c4064d3f881a450a36ec04b0db90e6e1cd8fa6832f049c0cb403b807658fa670c27519c11c8627c872087d3191c1f441eb87aa07aa2ebc3f50bad30d631d8c34861749fc18541e5857a07925dcc83717712f9eb8d8be68887110cb36419780f6065a0d8d53503612f965f285e6817f18fc05f4d3d8b763622390c6210e410fa631e83e88cd7106c33544a58096129269cc4791a9934ae8519122997f20cc36a4c358c6618e431a96f6985f03ac0314b1d940e03c406e4ab3a1b21bbc35584b09537012482c88b328112986072801093d33e5ca188f869313437c2f3494f8b76083c30c8988801f03dc58e4005800a003a3e8c7d126d524fe2a5844922a124c6772803b1eba412c7a848f19ba237244f48db6917b3e5c7c480571d3120867798e6f00ae3bda3bcc6b528fd1bde39e936c8cc70844042412f80ea075c4b08663025e120c9ac83a50faa4bd42819739066e2082331c4090cc600dca9983a98752029c73e4663a6b2) (q (ReplayFast.packedGroup 6 0x317c2018abd027a19a41fa85c50b860434b3082f7057a117a334c3fb012a11c43e488ae8c230124308804f09fa07ac330803712564a6c3348f388c23469c1eb90590cc2145c30892e3264604846ce4611806e13f46da8f390c2206da498c0a711f7010c6c448b989fa010c6e68147080e4b8c23996f51a92048490b844d1abe368c6dd882b88da058220cc489080610640db920b0e5e04f43d795bd18aa25a2334c52120be184645c8730846f2344308405f8cd2023c406805e81df111418b405f882a08dc077805f11f620ac1ee803525365afc7e7482b81de00d48ef872f1262140c41590931d7524c601a91df0e5e40e494d8feb299e3b3247dc23701de010c20596951a02340c7ed8eb300f6120c01a91d5253617147e785030c23120c03d91852ce5017e11b80ef00be25847de80352d8206dcb778fce80bf03bc11b8611011e0f5c1ec805f1d65184602189611fb50c3eb49840f07aa0c3c212423781de08da0f5c3d52d26012422081eb077503be07786111a8224c423e88fa9263013c9e087312b0a140c47dd01f1e51235680f8e968c2303bc01e861111aa013c9e08731028a440c3d2810f225223ea46ad63d0e4a3bd2308cd4101df03bc30884151d01234e3b991488c2303bc3088445082a00d40a2929b021e465c7434611882a03bcb588e84861f110461a80492e3634dc8a3891b0c2209cc13790bf004e06b4a1280d514da1b6c18741eb8ce6103c212849507ae5c6c8ff91470a12182c0f584cf079522d602184f726122fa475e485f9d9e3fb401a92928e93010cb588ec7082b04440a2c0352b45050e429938a81df19a40a284150e925ac420781431e8a04ac89388a71dbe0a7ca8280ef09d1050e2bf81431e891d262078c2f114e5ac44aa91028d5f30d420783d52d260fa4b8d84411a6d10560218f4d185e010c20a9102828b1d24357885f092a1d3c0a248b380f615543de88d1114b170c9ab4145811e00d4881929b041e3b9c2aa8445028915568a88049015e1ef42e185550cea0374b5b96d912b51d3e024840f07aa5a4cb8d83bb089211043f3966703d51abe3a4874f2d621abc42fc04f006a440403e90ae8d5f01244b0849507b641641dc84410a8a00d442f936d224632f4357485f809e1cec39f903910a64a5c0db8fe11a161f9a3a7c08f07b2017c1eb8f4500fa0f5cae280af289a1cfc429898d009a004c902856b006a01940e685b50d3e52145fc43d7892a0f5a3a4c0432b52440a236c40b07b25c6c54d405f88165afc02f43c187821ed43e1846c8e8f13b481e46f7a0ce5132326c08f0617329c185927f098a0ea620683a8898b02bc0938041032e415c9f094a917ed102632691fe875349fc5a24349815e229213fc40b07aa0584b8d9679025d08d6206884c83db22cc7624075858a0afc5974073881a43c2021c043009e4f0439887a50e7a00e4204920b027e04f480f963d03da08d4039808f075201d413f830b06910ea68819385060a07f4087811d0a2e3c84a568f8f224a3a5211ac043009e4f0439887a50e7a00e4204920b027e04f480f963d03da01cc11a827f224e0d269aa8f8e84ff010c0f6803908120ea211ac039011e01d49c29123021e07f447d88b51712217a097c04521a201dcb86840b07aa50240b0855d088203dc957845a8087102402186f7025e414c3a69131046a234c93d82210e921d5ca1b8746846b04bc829874f0efe1bdc02188d311aa08d4047959704fe1ffc26283491e652356469812f20a61d3489886f7008650dcacb8f3291a704bca9980431dc11bde02186f71af91d2693f8ca7026a3e941a48eac8e8f49fc6538e9e898b3a7cb2e8eb284ff3f1cb2e8fa4825f09fc021c073011e1d2449896a1025e1d1ca998ee90442021c46980431a365b42097c74912625a84039808f025e494493d854f245e0884021841f0846043c21985ed26ba1ad479392e3081213f455e849b027a1f243e687af0f7e1314a4b846a825f01cc662874912625a8403b86f7081204bc46a8f911dea33a4b5695e1006e4f149da8f85027e3e3c20585ab09123a5246ac4090eae13f4039927f1e42048497188d515791d2603985ef011e24c43a491a7008627a411a874720a61d3c3bf88d3034a40048bf95971f65234e829874d22621d1ca1b88d293d327a404791a7008601cc79349e988121d5c27e91a700e6565c790812125c62af409e89e92226565c30b8d4727c239f45fbc127015e041c65b94fe93d33a649aa8f968e9324c402286f7025e27a43a390532a661d243a5874d1dd21fcc429913120b201b428b8ee521ee410c77549e980e63c9c03984090eae3b74204803725362354905493180e6261a411cd491d3104be0478491025d1bde0398669811e156e03e80a8898b01cc2f7919f13d10c561c3898284ff01cc79140b389ee140427e8ffe80e701cc01a840904fe02cc8ef929b24161cc409f83151d024d9474343158dee09fa0a1c035011e079c7a491df25361cbc7a3882b2d7e0f647a140b384fe01cc01a84090166477c905872f027e1ebca6c8315180502ce039814304fe4aec01a8409016624c213fc073006a10242ad96b123be4a6c90587311eb604f439e848928aa01fa0a1c073006a09fc411929b0286477c773971f1dc1050e039808f0286208c5fb827f0cd2492c262482384fe01cc01a882323be) (ReplayFast.packedGroup 6 0x112c0c086530ce625fc4ad8b8d24fa013416496ad119a04943ac878505262a940b28afa919b4a8c5248d2d1ff1232e013824d130d22fe9c08eb6917b3b349848eba9043108c56d43bd88b21f5ca314163881e120cb07816310420ef2360d12f0d8223348f546df8dbe4b9a295c127015e0ce419580d70a5653fa3b1c76302d9046e08d87cb1a65229606f960d28f121565548ac104a62b2a411c4fd1a8d1fae4c98b350c4a268a22ec50308fa1174a1d4155a2624fb202fc37f2a2d00be0889282804f010c0aa802700be00bc09a87eb1f021114b4a91971f1a4c247cd47eb8086407c01c93f31f361cc49999196805f055402f80270fd600ba410c503223d1fae66283a38a06232a11bc039027e3ee2017c15500be009c0178135046e25841998f7b26123de211bc05f02aa023c1d29359026a01040178027081e43cc66282371e421b5c850844522de5a542118b21096e12cc9ad84b9234a22f423f93b3111a47a432c83a28daf3dec85a8e90846f023c1d28135008243cc662944b03ea08dc222916f2d2a024c5909075117a0e8e9e18820846f3dec84a8ef08127103c21188d3296900be013805f02aa023c0498135074a057446a813f005e0ccc80f8039074500be01795971e42044c519842321f228da017c3a703ea0e5cacd8aad15a6108c56c84f7005d024e80f8f9880bf017c6bc8027814e009c02f88fa804f029c049814b02aa017c20787eb0a0611f488f8237004e4ca402786d7027e5bc46aa481f80723ee236bc0392416100c6bf43f9826e4ee43659158804f055420787eb08fa024c0a58503223e08dc02f8027027e3532013c1550fd6024c0a583a72d7e0f74013805f07f21b5c281919722b2111c40f43f982aa103c3f5847d0126052c281911f046e0e9cb5f83dd004e29b4047805f07f21b5e0878d87009e4f0439887350f4a44c4836816f0a0237521fcc503081e34fc8cb9159004a0fe422383750dae2c4c37480f51945009e207847d0a06447c09b831722b2111c21f86cb2606451c2b780270c1e14541398947072d1fae049805f12210bce8be82f286670f64411972a85e700e480f920b080636d20b1c40f00f6120c09580af224e4b1c97a87eb02c60bcca5482c5230a036c199950a905714045344823881e0f648a74093814e024a186c9a7136e0c344d446dd936a26bc23289b08cc304fc0a38e868783113c1e0409382aa017c04996951af90ef62818237881e01ec11b409380be0ef4420840f02aa017c0478093214245bc4b0892b122e05748be86610dba447429e96b70fae2c0c9d3882318ae36d448a84f7084621ca411d3092626317c3a5891510a621d447288788dbb245c8be90a1084626cc27b8d82877b017c0aa83bd1af915569dc86ca877b11f4281840f088a45bc18b92bf0cda207c1de84e10dd2471a1dec0f50fb244b20aac3bd1e4e58f40aa43bd82aa017cb1e80a71b0105561de81551e4d0ef61de81551e4613f48798cc5008615547d086dd1f32051c2038473242e35247c58e9b211a1abc3b946dd80863e84677804509fa43cc66288d100063a6c0578073024e4d54334c8a52509155627e8cc5008615543348f9b028e101c97184732dea485c6a48121089a3e3474e882b1e4119a62aa86690dba565c790812125c63ca236ed0f3198a1b743b9c40f008a5c341ea971b28123d6433991ff26065b5c284812717ce407467f46dd90aa00dc94d8f2880d7188c035466987b61846282939e8aab010c797840d09fa155442680031cf915560478cc521e6234420c84fd0aaa4f8430888d1081a0114662970d07aa5c6ca0487970ce64c148ff93030daa3cc4822856f079613642648ba08c23023c66290f311a2106427e80031cfa331c459455589fa15546a386231e6115560478cc5008a43cc4688419081a33b42aa970d07aa50243cb867323fe4c0c79886d50ade1ae450b84c9079515566768cc5011e3e244598403104510663b9821287af20cc36e43bd82aa261a106c5c50b864d5c1de415580be08340aa80a71b850556053820d00be36b402f80431bae13f40018d5d02aa372c98686691b71055603d8c6718ca023c46880730426170c9ab96931b721554201894902a90836053820d00be35f2106c0a7041a017c6c0420d814e0832187cc3312fa32fa109c04907b64164b5783b8841b184427e805f1262024c10681eb042630bc0018d4c842713f4109830f080635246a6808f1166106401b8c42861f013c0478c571b6e35ac459905f1aaa1cd409f81152725084e02484fd081e0f6c82c83b90ce611046bf84031a923bdc01b91df08321cbc61f9147012907ae20783d50f2e07acb8d8d37185e084c14f830f217e4334374810f004e217487a8d4b09d5083630884fd00be24c4049820d045a35fc2018d491a9a0556207807b00e602bc0aa88d10b8655b44b4935720460bdc8a882bb04762cca116c1eb0d5e227c187420d809213f404991a707b60f5c82c83b90db614d411688bf080635245418037041a1064ae18b6e917f315c6ce8b1126ae1b0445f88d08c2313f402f89310c2219846178669131a101c9868d491aa926366da8d5912ab100c6a44669881e0f5428284248cc307ac3308037144d184602f893101261844334889f25c6360a334cc35081e1abc3348f39261a3672334c0af00f613f409092e31b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5adca1a93e1011e015c09c8043054652a42828eed1ed207540a38aaa85430a844ce430dad623ff2151c4f709fa3ff2150c9a30546097c15089948547266412b89a28273015c013824d0086023c4658077289604e402093592c560914151830d081a11f4281831722b20fec4429553087e0d0436583130a160e1c2808bd1171606f47b885271dd90c3604788cb0546015c013824d048a4d64021815d00c60c4c280831106822eb437a8339204e4f3c222830d15862b1c5648423195e1be45c7431380863dd2188c24d011e09141c38501157e2b34186842321410a8e9ac8139251a4b1c1d2844705464562186c24d0086023c0de82f9a03e3da211bcedb20225b147ef4227a18e05ca031c13f028e3b3a02bc027049a015c1c9806300ae009c0478897119601dc45480f311a21b6c1138237061a14045eb89f105f23cf435c8ea3027e2b34413881c861b225c7a082f909fa3b246928d27027e044c109816d200a40cc3b04237844e009c02b824d00c6232c45480f300ee234436d8897046e140466c82f9062108de013805700c6232c45480f300ee234411386db112e3d04186932905f213f47648fcb046e3fa217ccbd713e24f8417c8bb506320c4c0638a78861b015c0318027119603cc18684fd20123f2c2b99004861b089c02b8063004e093446580f3112e27c466c96b721163df4582963d03be4012113c02700ae018c46588a901e601dc46884230db6225c1869169044e0c463138f3c861b009c02b8063119622a4079807711a2108c36d88971e82089e5e289ef27c20be45d983110626462c9f841a9849a02a2079c077026a34fa031c057004e023c4658419098a19840d4806308120c3401380571196131433084191e72081c07983db044e022c52989d2844f232c013805700820c34126822701190c36047802700ae232c20c84c50352018c33091a7061a10267f58ffb117a100c3ab430d811e057479c837f049a081c1868e87027e022c4d2916115690c36047815d1e720dfc1268e8702261fac8b0813f1461018e02080771f46198479c824d024e47e4046844103fa065c2468063061a5ad4079806d1ff61cd41ebd131286d0c3682c93b323a503ce1bf96b500da1cdc39a877f226209a4a1b86251ff1018e0208127011a065c24683f523f2110422480af00ee3e8c2078615116247a40bf95750a2a071c0318cb101e653fa0d4c02700ae232c262866108323ce403b840f011e5a4c1ea970d08120f5c334815d218606a40458a5301aa274c1868207216106a6020808d03522992334c041024e58ac3574661808201dc207824d214211148b7969512c204d49ac8423241e12e459084b7234a554c9ad847f276622348f4865912b91316013805708323ce4465824d011e131433480938082024a262c4190cc21d3c01380571e720dfc26283332652043c27681750ec2214c9f98f468e9f3f3cb1e87588cc3009c02b84191e72232c04783a50cc219a23a6c113146245844c946699e8e19a409f8e868cd34fcc01c8735241644c4201953f1d7119864658135004e10641998f67098b3d1c2b98f648833015c01384f7028e520c3a69131112e05ca204d6932e1a257c2048652824b103c45340938ffe049c262956e80af009c126808f119601dc02081332b2e58ac092805711a20e8c20c80931ebe336c27e80031d161d3c4594093804e232cacb808f049a0104099962b024a015c03b88d108325ad402783a3011a07f404984fd0cc25b84398872f225e40e433487730f2e3a249738f548f2f13f4027806b00063a3a3b9c08f015e4fec459813d2626333a334c40f2d260f54b86879708661124b8d85172a221f9c9038e8e8cc313f4b158cb3000639b405793fb0cd21ef2049cf5d1dca01ac7b14057824a232c09980412c56565c0138653026601040469597081e023c027805701260754b70872f2072520c7a992e71d0e065c1fa809481273b9c9868ee280af024c02b8f5b26463d42049c041026658ac047962102ba024a02bc041026658ac0469597011e1dcc0ae80931e2a3c3c02b8e74812704cc020808d2b2e01dc126808f088a45bc4b08093077a4694b5a8a0d2e4a19845584773811e59d40cb8f151e1e11c4987465380ee5a548468772824b232c01381250ca62334b1e8f4a919b13f4b1e88cd00063a02466c04f0266010404681fd2b2e1ef42dc8ee103aa5b8439887f323f63d3a329c8d3024a13f424888cb0266565c013808f2c7a24440ae8ba50ca60ccc46688e512aa3eea329c24d03ea194cb5a8115145524460998041011a565c126808f015e065c82b848b27c25adca1a94a911be0cc48bc8bcf08960604339895b24fa5ad47a38ee1028e101c80c4125919604cc020962b024a0e8c7af88cb008204ccb1581250746565c0138f4512e23b92092c12511a73d2c80f8f668eb33f1c80f8ffa824b232c0999597004e04943ac8333119a04fc4698f4711cb04fc02784f7290611ec90b874b1e06214ca0848d3a03e00e44b8920b08063c42466c8cd1ce23abc9918eaa919b407c4b88e768eb3023c092815d1196565c013824d03ea0e5cb5a8653027e2ab4acd8f491e6a3b82329c6531d62407c76546538ae63a02092c8cb02660104046959700ee01f417f8027049a023c07d80af02c614ac0cb848b20ae4f84b5b94352952237c1989179179e) (ReplayFast.packedGroup 6 0x13dc27e8ec1082a36fa059c001011e009c0548505081e16f405985e524721b3425684a91eda2182059c5050cd2128425684ab24f24dcc9e38025003a0054a5c86c101660372360c675260e1e7c158864b08b64eda334c505081e19a400e801507ee4a4421193df079e2c842b784a90f3e4dca346c27707224f9416b885c8cd3141420785bd07f62184240849d0bae4dcc2b7879f0cea036c059d3e105ea09bc5bd4001811e008c0ae80270cd202a496e83a9000249e405988728003009c04786690152527c10c937320aa220c96e802308e2262c24780b1008e0a7c21580df01ba043c1a193e105ea258c00087511ffe58f47e940019da235840008ec88cd3023c013850525ba02a2330c01d004a2162326cec9117e358230ac5bd20aa0d2c2f245ab881e16f41508acf043e4dca2b9ca371476119c51a452b90de0fea28ac0431d8e58f475a44c785424dca245c66d0a121562204c4cb081110661ee939e88131364503440787e6264a1ebc26f015109d6305860f09b2137c13a882f07f50ea609f814722fa5ac476042a1911a25649b8426ba7620fec7d193a50bad04b61ec826a812f103c2de8b79159e179202bc88d05ea175c15d90b88047009c02b8023012e01140969675024e49eca0d83a925c2131c18683192d6a010c150806d006e1cd41eb8f008633010c7db837f06310c360218f951f364c347c64097812e008a177c04305de3f22150c04325363da2011c02700ae0a84011841900f601cc20685bf091202bc970830d2d62015c20c8408861b238c49f804318d631a46e985ab2cc24d5c6dd844d245e100c9c38d750e221ee2011c04300ae0a8401384190916131c1869309080e008c7f3430d80860c3203ac0751fd9131e02492e108160f54b49971b02c20eec22096790d19122e0218c691172371220cc91705410d260218dcd29061d2c3d991ad2d2a36ea150c05700860a841a48fc92d6236ba1a4c0432c7a3d82185c0432c7a3712180c043012a0c047e48f831fa10c06021963d05df407c7fe42a1804e0a8420685032956229a150d127027a023c09593370086015c01393f7012a0b140cb83fd081656fc7df93091fa10856021901f1fd9065e241807b07f624bc1774095808636bc80f8dcc80af009c047805705fe02540cb804512f2046e2de807b081e0fec2468849015e049c658811a832f025404bc64d004d02560cb96b1004e21242de807b081e0fec246848b012e065c02b812125c613f49d8808f18ba25cc2f286b5042a36d404a872f0f9206dc24d803323f908561ea84c4832f025c02b80270b7a01ec20783fb0906122c2468471276221240cb8d171b7e25cc01a905503fa335a0cbc027011e1064262409780ae009c4248197012e5ac428a409782424b8a000c14709fa4ba45f98097269e1d74000957912d9065e02b80270b7a01ec20783fb090621240cb8dbf102e3f0a0cbc197023a4b8a0cbd01f1b4d025e20390390f76025c263822f0dc22dea02bc0270b7a01ec20783fb091a212404780af00ae49fc1858041024e32c44bc811ba9fe0dd41804057804e16f403d840f07f6122c24693b11092023c02b811b009213141ea8fa312e645442198197042a3ce20cbc47125d24c3c6ce8197054243b46c7411b804e16f403d840f07f6122c2468849011e046c1a48f388a2b58f46d4411b80ae046c20380232c7a366a08dc0270b7a01ec20783fb09161234424808f0691015e01385bd00f6103c1fd8483091612342388849011e046c26283d50832015c7f0803524ca477a262c5bd081e4ec4b6380a9049a125220cc3d500ea015a08dc0270b7a01ec20783fb0906122c2468849011e046c79c8d170429046e01385bd00f6103c1fd848309161234424808f02360d260949337042b02a40cbc5bd081e4ec410c8e330bae4dcc33693188237407c7d24075806a4a6a02bcdbf261e36ca013c043004e015c03a88cb042a065c1a484091ee2048427e8043040e046cb1e943708323ad223dc37f00863b1c44586df1fcd0d260218fb71d520c4e27e8002832f232c03a8127032e10341a4419791960104093808d004e0c4c1bf821500ae010c04782a30632065c238847b0542403a23dc8af119e1f4a20cc6c10ebd0c6602182a11ff90c4e03a805708310856465807500ae009c126804306260c64206841906fe04d49ac9543232e07f42199221011e091475a81bd042910660218f3e86330c4c465807500ae009c1268043011e0574031831906fe04d4150874d1d9d0c6602180570626018c03a8ea91e7213dc23d901f242e3ea4b4a8fae8627232c03a808f0ffd0a8627b814729064a740b941399d523ce4b628fa880eb015c013808f027201d4465813306321024189813f022a264c413824d21560a82204c0431ec10c6602b8027049a023c4658133048a565c03a813900864f84b5b9477286a3d84746813f022a28bc515825514710c4e0218e8c86230c4408a811f1abd0c46a6d8dc480eb04e402b8027049a010c047807b015e54a409493371196565c020808d048a14ac18880d705320d1c19887d52bbe53fc82b82a326ce0a3c78280750426058440383131eae14145d09049261a4042189d6b50a0a2bda188c8cb008204a4046952900f604e402b808f2d6e0c44aef80730662171ca509179179e142cb86895a8623009c12688cb2b2e)) (q (ReplayFast.packedGroup 6 0x3afc8ee8d6082b7056c2714119804e0004059808f0152045c20785bd07f6005401280230a2e4e7ca4f83dd04760a4c08c9073078a2a4422b8275204e03e4480960d0c9a043c09f819d10ea21dc43c85871fb1046611d808f004e008c00080b30152045c2de840f273e0f7414986e9219e1bb4a4f866d0bc60fec00a801d004a417428b84e3276e04f4a3b8559053e509406b81cd04fa043c480864d033a3f2c08c8db0833b4a040ce8dc685274384305423b804e02cc9cf83dd011e008c000949f0152045c33685e3081e16f41fd801d27624b743638a6d04761bb41499073078a114422b8275204e03e448082ab05b63d04a0f82cf027e3b5c75b8d61249639ea167c86b10da0c24434429389c64edc0adc15b28ee0ae48d88a068477182c1e28a72822f103c2de83fb002a00949cf9373278e09bc30785090b3a15641ee86750ce60f1406e90f509c502ce00080270b7a103c9d8808f0a0602cc49f811700ee49fc05388d109a61b645bd973326e61794b199394822f009c00080b30046023c08b8485090e108c26241178092045c11cc4230775045eb67801d004a417402485030b7a103c9d885390152108c12683b9092a4d5c441813b113e2162059c001004e140c20785bd011e045c0598077008249fc05383fb11a20e2c26993a916f65ccc17985bd081e4ec486f8a848167009c00085030046023c0599055034e08e426583d716f508e6281840f0b7a41741fd80150152108c10c82d68167009c0008503081e16f404780b30a6614fc11c83f7090a132426684cb111e112c30582b90556166c07c80a9049a052c67d86dc8473009c059853f081e16f41fd84230472523c41a4239804e108c20785bd07f600042818023064e023c054824d004e108c1c885e3081e16f41fd905d016615fc00080230b92010c17f88830472133c26b823b124e24b441a862b019e200c46c87850cb60b3c149423b802a007401285bd081e4ec45db886f131204fc0a58ca4847309340138423081e16f41fd81170002140c25d93b10046023c5bd90d704760ea4548898127c603b4327823905b6249c49988f906be23621d4c4eb28ee20d21c8c027081e16f41fd801520ba00042818023011e4dcc0548423043204ec16bc89f0cc102ce08b8001004e140c20785bd011e527c1ee888d0dd2133c26584d30152417400a80b30bc6433c48c93af053e06b4139c27310fd045e00080270a06103c2de808f022e01dc93f80a707f62344269839309922decb99860b0ad60b5c179d0550bca090490990c127c2022c06d42d7a93e23148679373067608848d28f31275e5ad42ab41178002009c047811709962dec16b83d720a90b5e013840f0b7a000408b84cb0c1615ac5bd84c9090e140c04780a908464f7c137827300424dcc86794250915045e0008027011e49e400e945f022e4154054842327be09bc2678b7a834f185409d4117811e02a40139279016619b42f18015003a41740008503081e108c9ef83cf099e53ac22b848b16f6260407c82730ac902ce01380010046023c05493730a06086409d889f0846215a000c0270b7a103c9d88023011e000403b804124fe029c1fd80b312f25a842fb81f52dae051c9cf83d51f465b34355848f01624d5c2168b75021e022c9b9836f16364b8c08b41478b7a103c9d885f70a0902ce013840f0b7a000403b83fb24fe0104011808f01664e7c0a383dd24d209ac16b81a720a90b5e0478027000201040a380b3273e0f74135840f0b7a01dc1fd80a7004616742d3860b0d56123c215842d140e5adc4bd426b80ee3e8c20785bd07f64ec49dd85e50d9a09aa0a3c0270166103c2de800100ee0fec93f80410046023c150814720aa5a9c0d3c5e501161a9424780b1085622920a3c08f004e000405982a126524e7c20785bd00ee0fec053927f0082008c0ae898b24f60884464810f26e625ec35283c7091e02c40d581a7085603749f0916104820b5c26a88dd027e051c27e8ec085af3c8436b88d5033a1d447c742a1881e16f403b83fb014e01049d8813508fe58ac64e897b0ade468468284b88167009c0008505012f103c2de807707f601049d8813510c211fc240849d084649ecb158b210bae179486f850900ae5b9c88686751ee50006013840f0b7a023c00092e1012e4e7c05483d5049a125405983a90432131c82a40b3a73e0f54970893f0b7a103c9d8916f088a14e48dd82a10961025e000842321421412000c023011e000404b857f015202cc0f3812d806a105494d8eae81670bcc42040978002009c20785bd0046023c1ee939f01521414a4f809725ba12b443082a110ae0d9454f4001804e16f409680270b7a008c0478001016602a41d4866905ae41542f2827b04de1b1c2538b7b24f20bd49f0910685af103c2de868d0d8e12bc253905d24f2009400a86c101ba441c16b827707211b062f1840f0b7a4f8406382f516f6182c13981ad09151a36a4f939f081e16f49b993c704de52e45bd860f05ea15bc1e293e10f3e111c50346698b7a103c9d8866920aa179491c826f0d8e1b345bd860f05ea15bc15a82ad27c24904853885c8cd3527c20785bd0cd20fdc6008a6d096a178c34691071202033c18d8f408cd316f420793b107f6175c2b786692342122c023962a8cd34dcc25c84470f3d0ea6047802302ba0ea444f813b146e) (q (ReplayFast.packedGroup 6 0xbec1fd40bb8c725692059d30520ea4e6a04bcb911b7901861ec80610ad649f482385ae812b16f42078077008a4ec41ea84250dce051a048c423164d023e207856b07b20f2c30593ad2461022e3148c0480c701ec10b887a809f1ae431185d2808704d4020962b0745009e0208027012e09ac20c4027812e0a82011c07b09060fea00ac1630249000e5b78b5f16da2d1c38a89388003010c013802300020054027806324fe4b8405380030976022c18980a724fe010c6908d231f2a3edc097811308f5022e7638ed51d520d6c74e40038086029c970927f04fe0a8c186831900063b3c9868ebc80c7008c000804f0e92018a03ac3bb24de4bac1e1845280c7010c6af83131b89013e00a8027214245bc222804f026a4d6421185e30971013e00a802724c248cc222916f0002010c027847d257e0c5c20685030bc621eca3a85491155013e00a802300025a540278043116a217a027c01500020d2200ac0010046009c021808f002a1454027927f014e018c7e48fa91f0213f41bf81bd28d1018eb1e80431f2a04fc0218fb727e6044c1bf8762809f008c00080150a2a010c0318001002a008c02183112b9a0c2a00ac0150046009c047847d009e010409a962b081a140c442964e809f008c00a80010086013c75a8063882a36ba027c50308fa013c20a88fa809f010c6af96bb27150056013802300020054053927f009e010c17c404f8086018c75a8f811fa2404c7d44015802a009c0118001011e02a4180809500860fd4a588139023a051200ac027004600040218063002a013c0458075103e0852045c043014e49fc031883109da022c75a8f811fa22fec7d4408b808658f480f82ef1a5e2302027c015009e261a03ac04300c63ad47df8fd126261f7c18f404f804600042bf8043011e02540f3804f09ee3f42027c043011e079c75a8be91fa1005601380230002023c0ae8015014e013c03a80430546018c047824505de2b0cb1e81bc80eb029c93f804100ee04d49ac84b50bc251d46ef8c27072623141de83a0809f009c01180010086018c047815d014e49fc2118074802b013c01380230002023c00a80a880eb0e4c4628aca802b010c03180950602539400a8139023a022c7da404f80ea009c01180010086018c047815d0122013c1ee842507fa2b4490584f700723f42048c0750a2e009c01180010086023c04a83010152532c09c811d250204b203ac0430002008c031808f02ba009c03a927f014e013c1ee9429135a2b5456b93e12d6e422c8b08249155221542c48f9e809f010c0208077184e177c0279359011a0bbc08792a12c7a3f4203ac0430002008c031808f02ba009c04a8301002a024404a80432306100c03a409189da010c031840b08465c6c29590750086018c2ef85dd2dca2f640dc813929f2022e0a18760802b08dc6ed4001804e023c2de840f27620004059939f002a24fc02483d5011611f4242848727524bac32885e5012249fc36c40918b7a179420793b1015238cc5df408b804e005449f80010b7a023cb6780770152022c82a916f0bca09bc8568b7a8117005401380b3011e0004b6780770152093424a92e1293e00949cf83d5009224fc2de840f276214e41d88a8512b21ba49759661016a022c048827b204e26049b94091a5ba12c49f2826d1639022e0478027002a4b8403b80b3273e0f54230949f01524a240118901017620bc09f8b231dae39ec0ed8886802b009c059939f000216f4011808f002a41542f2809108fa1214243811724fe029cb53808b21360e4c08c83d9118a263c86086d901b619949f096b727c650d41208bcb0aae056c2808bc882b73cc412a8b8682330e4c0fa88c5131e4304a4f8b012d5a25ac27e812114d5045e000809108fa009c2de80150bca41540598023011e02a40d386a704f209bc10c8b7b113e137426c836f147a163c2b9813f04f9024601385bd002a179482a80b3273e00042078023011e0fec03b80a90d4e09bc5bd860f0dda02442bf83d90b42240413e813f047602ee230882f10e621e4a59846910e1024620785bd07f64e7c1ee949f078a08ea00ac02701664e7c00085bd081e4ec4047801500ee010493f80a707f623441c5839301220f649d490de812301dc4688847014e49fc86788c5293e4dcc4158221234a3cc49d796b51601005601380b3273e00042de840f2762005423e8485090e024429f859d0b4e437c225860b05720aac07c84088123005401380b3273e000420785bd07ba024426c902e8123009c059939f07ba023c0118001293e0054242847d07ee02a428b85bd081e4ec405d86b50cda112c50393e128ee045c30781e507a608bc07c801f0026583408781190a02056c09f809110421c6c56e415b82b63ab4b588d5282b74a04a018d5682330674326411787ee122c1e38047106e204a05dc865293e4e7c20785bd26e64f1c13d826f04324ebcb6c882b0c1e29b409d889f1e82281c1e380bb060d005601380b3011e02a401180010a2e4e7c20785bd07f6009400a81170bc619b408c857f07b214cc2ce85a70c1e242c86b890102b608ec5488275141603e4b06810f04fa06760ce84151b6109f675b81e71ac108ee27194771071056e013840f0b7a0fec059808f0046000430790d71202182c3c486e9121602a49d888ff02b6118413a8a0b01f20b6c167813f1d6e) (ReplayFast.packedGroup 6 0x200c1a486e70a2a00dca1384d908165c340b083d5281214e49ca80f7244901be1108660808b01bc0c1826d0406011401b81d50126410c3fa88530eda4caa049c5170a4e41fc373406f8cf2024c127806f014e14ecaad87568cf3024c127806f0cf2029cb26853b1e42215609084fd261519e633c8093849e01bc3ba8855012619a4137865a90ab1dd442a806f103e215c42cd5590ee5215e137806e90ab093c373484f8d7213fc3d8c3872189093e1278775ab2e1982127c24f04d919e6053867484db029c295424f80de19842cb86ed03be09b2103c203040d03ce8f886e680df0c440eb806f014e03cc33a861b008a0f9c280838713fe4f84822969c81e7469c373944b0b9217bc03b824f08160f641c988c501e6337c20c8bc70dc6131a127c52b2a96136401c861b036e47d439887f30f4a55141d59195098d01be0538183049e15fc0eb806f0f65093e127807d0cf20c444b086e68ea713dc2808464849f029ca9b852a80df011430d8c3a808b0114127806f07aa0f941018521040f06443a9406f808a01bc33481bd984a41b2037c0450afe17241cb824d03ea3cd2022c07d00de0f641ed804508ae54dc1f240458c3616ec02a80450cd200e49e091f50e620f0c3f987a523e20eac1eb8433221501160ea804480df186c77487752d6a080c01b83d508a601bc47381b6808b1984a9b80450dcd01be2e985ef049a081c3309537037a01161278515008a416428b87b100de1fd23d8d2f30cc11dd61fe95371dd119e62e981d70bfd0a1601b80550509081e2e9824f040e165e8d38514840f174c30d86e70b2e512c376820700aa00e414245978622565c376826d840e09b2142c37f22ba01a2127c61b0b7617bc126856100aa478c33c87b10f6e1fcc3938775050a093c28b81bd179a1114acb831123261bb2127c5610b76186c02a867923c61edc39387b10fe6165c1279042850b158430d82850a3e093c2cb47758c36158402a91e30f6e1c9c3ba8660879b00e427e83cc8f9754443e596c887ff19bc65f43c187fe0f02426cbed08463042420d30528ea4afa41cc203240d20d620583cda3e210e43d687c10e7211349e0804d07990036b64811502820032417c2090a551536b3794e2861b087c18694ad2772153441f482780f2230a410c4d127bd00060009104903f000442748158002205240bc00128f9200e0008c7c8fff000463f47eb8002323a3efc0011be51f560008e588fa300046f4414d800205323e4c0011c9d1ef60008e428f77000471447b38002388a3cfc00119091e5e0008c828f1300047284785800238e23b9c0011bc51d8e0008de48eb300046f84757800237823a8c0011bcd1d3e0008ddc8e9b00046f6474b800237aa3a4c0011c4d1c560008c948e23000471846ed80023832373c0011c1d1b7e0008c768dbb000463d46d780023922360c00119111a360008c8a8ceb00046fb4669800237ea330c0011be919760008c728cb700046fc464d800231d2315c0011bdd17fe0008e568bf3000472e45d3800234ea2c7c0011c5515ce0008e1a8ad7000472d4565800238ba2aec0011c6915660008e2c8aaf000472345498002391229dc0011c3d14ae0008e0a8a2b000470b44d98002384226ac0011c9513360008e24898f000470a44c58002397a25ac0011c7d123e0008e5488f7000473044658002398a230c0011c41115e0008e3a88a70004726444b8002394a20cc0011c3910560008e668807000473443fd800239021fbc0011c0d0f9e0008e0887cb00046fe43d7800237fa1e7c0011cd50f2e0008e18878f000471e43c3800238021dec001193d0ea60008c988747000464843a1800232821c8c00119190e3e0008c8086eb0004643436f8002324a1afc00119350d6e0008c968693000463c43358aa223a2198c9d713aa11944ef432781e2416c896427da6a21d04898827c863309a40c8877c81af007c00980d685ab054c82040f7a75a45c407b82d525bd0c4e3eb89fe85df082417743118002384a180c30107f50c3632586370a76571a185ccbf1066521a184c7d125f50c1e2dd86170bf10c061f882f909c10bee323848705f20e3c27042f9890e1aa41fd42358c96171c1c54093ac9a029c11a809285e71884a8342ef810640d49ce4171a6a2431c0b842d787aa08b6024822d2d8d0b3e32e947929762e72151cb6d08462dda150caa9161e05a457f42118b760844827429380023992141c1231a5109fe038839907ce47c213ec4fd02dd09ee102941284f3186c13294730bfd09d6b5b943484df50dc8a591f08323075401b88530eda0642136c61b23260dfca84422d88820ee20f5c1eb045909ae6ea85211aed041ea5e81068493081c7fb4127a7ca4dda083c107020a0fd48c8401580f6103c00a84830b7a0fea085c04100ee103c09380af0912213403988a9011a042c2e1833101ae5adc0c0895a809f461c1f2804e848b204c82a42418d7213fcb25423b85e20dd40824237ad6a30aa10cd41f2d4d085e2b39244842b365c8368d94823749fc0208ca70442046a0f2c6b90c4e2f82030c51700c2566a007c04907aa102cb4981610aba003a0cec6d3094648bc1124163881e16f42a0815b911a256414441458fae49520a1d08b110104fe3398334827319bc19a412d8506301438481258e022f0a08cc40f0b7a5bb43054117aaae)))) (q (q (ReplayFast.packedGroup 6 0x1f8c3f088290fda002c119823102f600d4038811f001a446c134852f03ba0e64391805114c205b2006c253070a510c391400b8c3616ec13c826504c610042fd400580ea15cc42f85d30b76104c03a8573000a186c42f85d3041216ec89c87430ff2175428b80710e762534005873f10a611cc3b484bb124200348cf84d8801b5ad488c40058ae601d442f85d304fe125421284730b7601c41cd80050c2e135424c80710b7611cc1cd861709aa00d42778283080a115c00644d59dd2114c22bc20f0d79001603885bb08e60e6c212800508ae12661f2820f1c6e11b6219885688af11cc01a84ef050610142dd8457001b196c236800d0e9d115e2dd812f841e4db43a187f90baa145c490400580e216ec239839b000a0f5425d9419129a20b4007400580e20f94229820f0a42076c09780052aba1fc2212c473097616ec03891a7233e13bc1cd84530c2e1094aae941884ff09fc373442592a6108c494427f880a11cc2dd827e88271014239827f0dcd01d642f85d300ea086601a811f27025b046a186e72df61362079c4ed0432109203ac3cb00ea217c96185d280eb01d442f85d3098e03cc08f880f25c2115a079c85f0ba600d424880a90826205c03f873f0f4e560c0794413849a0f64209971b106202cc24a854121a25874719801308524f7a059c4990dcd01d642f85d301664b0c26a807508a502ce059855d90be02a2059c40b077e217c2e9824d10d6219443484950fb20f540b0971b10da01d42678451080602cc4c183830372157436492eb1c6521b601a84c503b62cfa434c3bf049a21a2435c24d077e217c2e9931510d3205403a9381096921961e180751dd1217e2b98027008a0f2a124c1df22ce456c12445db8a4e176a42ec25704a62bba42cd5d7114d215e1ed893a9007200c9cd4105a88a0412410c2b3058607c4ac8481f8c4e53f214bc1fd052e3eaa40dc635290d200e83b97128fff043400f94b68feb10cc190476d8a0225da35ec76d2d250bf635882fc892f1af410284968fd7054c2b1902321051f6620583d5084901ce03d80728def209c2f09158892f13fc08f86f7092d1f464199060851f0f64a1193e7184e0a3c21691db21d11e5e03c841107f51e262de8c1e8f0b04ec53b476d886638da34ec57f0846206c34e4759aaa247c237cc07900e659c447046ad88462082355c1db03be3bca30fc7ad0e8a4d4203ac075004e4e042e940758c3e1b9c0138491092a19e4054857f07aa0584228840d2e36012449f80748cf3125401385d308c21a349a8873f10a601b40ed8d4507c9187e01381a88bef03849a84579881a11f418082fb046a15e22f8c47d081a447c8cb84290d5915e6896845d057a1bc22b5c7d920d1152647991c48a775ad44b7452b885201e407890e70572016466043678cca1b52196c367065a2252291c5790c1903de07b87170e162d0a243c3fb0716121c8e9448f882201e41fa8bd505f213aa240c50117a511ee1ea93e7085a104403c848110c259e4b8c419d909616f4052807900de058c82a819d0bc90ea682a8615066e4dc4082809d16f50e061c5838086e3009c05441ef83de07f49df957b0e7e0fd43d389030bc90d6e4ec89d708ce277a098c13111290c3e35c86230d161a44187421790921b3c10b81188693104403c8cde86335134833946a850b16ac82a414b849a02940a58796849f17942cd833a843313bc208840d098d051e013804508f504be3c48453128a0f9204ac3770511024e20d88e2811b51c417e83710141021e0a08e9e80ef2cf459c86f9167501be0518027810e01bc03b85bd004e1fec1884027810e01bc20785bd2762023424785f7004d021e046808724fe029c79c84cd012609bc25a4093810e023403780a7099a49fc79c87eb12f20f0c04a888909a9021e03780770922021c93f893f069216f41c5840f11c64ec4b0d8651177e1792043c06f0b7a01dc1c5840f11c6029c04380928237029c29d40938dce01bc20780770b7a0fec238809302424c843304093a4fe1bb2043c40f0b7a4ec4043821880df01bc2b9408d80de023408d83a90a920d6c04980a724fe5b4c2c7812f0f0a0fdc44487888237023437385bd00ee103c1fd84bb02364ec42fb96d725c2051c9cf83d52d9a01047d186ab02c62272110d6b516822ba412e8b04811b0234049927f074e12ec18c8221049e046c1d3811305090c669ac8310844312ec93f8221049f009c3884221814e14ac11081350621088693f811b044212ec0ae80a7049e0a1601387d0849f0dfc0a08a31236a28ac0ea8660812712ec037856b26b249fc05383a5026a08843c2858f02ba1d641fb837f022605040ea8a31236a28aa046c06f012649fc3c281210119024e046927f0236207a046c473263d01be053806f012614ac9ac828500de0104046810f24fe4d64653824f01250a161378310849f21643884223939627142f889c683ff01dc03c85d281ef2c3437e8b0a81271b9c03796a101ee024c28a40f7ad42010404680872da648bc2a78a752445024e29581df2d4207d433083490a56187c037927f0bde578404985650ffe04ba049c1ff15dd022699184cc80df14ac037822303fa022404986ed0a2a07541bf861f0a460c62049c06f044607f4376837f03aa0e4c20c8621050a2f041ec84d8811301bc04480932d421b9a049c5ef00ee) (ReplayFast.packedGroup 6 0x174c05381350e921eec02280390ae6010c19984cd23ea1182008c0110dcd00be3cc883d0965004600a8005002201f40d440118ba600e401780110ae60e940eb8045028e057431591f502821f241ec83cf0c422b5a017c5d3008604d401783330a2900be01c84c723ea1362002c00506210056002805f0dce01ec2e9880d0f661eec0178757002a20bcb8a858e80f7017c373807b0afe001405387b30f7613341d2875720da1ea43d691310e7245940368113039a076c790821d0ce901ee2bf800500f602442e980a701121eca048c80d0f763c84851811d205502260eb80430ae501ee002807b0ba6029c3d98043002101ee2068005101a00f43d990f30f7611f409b83fb0a3e45640bd85b92109017e126800503be459c39887370e7a1dfc02f87bd00f6174c0bd93be80f700143ea935903fa5a6c1e7405fa2ce1cdc3bf87310f4a1cf40ef913920da174c1e3935903fa5a6c2ab4005800a074413685d2800b13f400283cb0afe07442e980a70c4a077c6a396b7211601060488b14807f47fcb494005800a0f2a005c1d50eb10016002800b03a2174c02280a709fa010408d87490b1e10e401f83af0f5a1ce43e0844d293605842304041800a002c4b886e6800b002c0e885d303fe01ec00280a703060f6c410840f10ae1124220804120b2017c662908d228e121c044846080bf5a5c27680a703060f6c410840f0082416428b885708921104219849104060754903805f021658ac8a384870a09042e0998f4080bf048402f407b801607442e98045082a07442e9807b0e9a045423c80a7030a1d2203dc71506de060c0e885d300f65c3432996930ce63d643f3407b88a6042c99184c4801707442e981ff0a2a011402084910016469c42b83db20b219341fb865d088211249cf853509fa103c8468213228e1f441f2891b11a21ac4359848d00f60f0caf5874e80171dd4005866910aa196a005c00b10aa1bb20e8c0050ab6073c126849500fa124496184d903d6086426341cf8dce20342ad407b88e211cc23c83fb00f61d2a0c7c40707e626cc0b589aa830b0a4c427840282f720bc1e54179887a3d6402583b882ef09cc0fa4071804e01c42e9416187b248120a6c38322a5052e50c8587143904be19d890f0511040625994fb09710396088811d0ee502ce26284532ae21d3203ac253162901969708071006a00442b9806508a65b042624071ad2a02cc2b98011049a205403883a30ea63dac345861d1986351c79c93e127ca2c7c1c18bde80e3093440a814b09ee102c038855707425b0c0cb87de80e31b8c30e8051163e210a008c00500220c4201dc0350075019601d84d8802300442b9857f10821064028c61d0ed900eea6c9211036d0046008800500a20194281803b0a2901963ea92e10bfd014600880050ae601142dd85d300a217fc8d385f907ae186409740518a0600ec85085d30a0600d41ea8453036e1cc439e80ef21262a7c03f403b87b65af2008c55d014e174c0f386e680130c44002c57310be174c03a80050012004401d83bc8013217c2e98035000a4d3c39f87bf0cfe19ec2b9807500a20c1c3cf80710d8100162b980090022217c2e98035269e1d04832873f10a6047c2ae8075000a014480b857f0b920194334838f0ab209f44c1806d00ce0d740e681e1001a4444b7c876280cb15cc004801110be174c01a934f0e761ebca6c873f0f7e157403a90170afe00140328161089a01c627e96fb08d5019601a934f0e82419439f8853023e0f9434683750aca09f44c1806d00ce25241ae81e1001a5be43a840518c3e41b2008c00500223cc4008840300220f9c42f85d300ea469c0f48556802315cc03a885f0ba600d4008934f023e1d0c3a087f920ca4dac97d882f0866145c0f4805107fa0c847744051801619a41ed83b6802315cc03a86190d7216ec42f97170ba500262b9807510be174c01d807510be174c01a8573269e1d0c3fc835f0012084428e835f006a4d3c3a090650e7e214c08f84fd04fa01b40338983050657441ae81cf03b2014423b84348013217c2e9800500ea15cc4c185d30b76083c01a934f0e861fe4008876f00120a9c15281cf02ee0e2441d818e8013174c08f800906ba09f2008c6bf0a4a1762004c035269e1d04898873f10a61d0c3b7811f041e002403281d907121e743cd82a909fa05bc07280110d6e11dca02401180e24d3c39d839d023e083c008843b28010046107807107c211d40088179030a1f8c35f964a8013002400681d90596063a006c78b071100162b980750b76217c2e980352272082430d9115222e1d0c39f86b90ff21dfc3b788530baa0744002910f288e07541318233077a553c01a82cb28861ca2002c0750ae6186c42f85d3041216ec89c87430ff2175401a91170d721b74002851b0a320f9c005c5970dcd001642f85d31306217c2e9807522721cec2b985bb02f611d400282090c3644543a190370dbe1dfc0e8873f10a600d488b811f06fa0e140058253001a510c154875b2232001c0ee879305da04040a641dd823e09f2005c2090c3644e43a1877f0b761fe42ea8801006a445c35f907100161f8429784371015002e3f488250015074611881d104c505ee2b9885f000a174c03a82090b76186c89c87430e761b7c3fc85d50e8244c439f885310021dfc01a91170d6e1afc39686310f1e)) (q (ReplayFast.packedGroup 6 0x112465f81270726030422093050866006c0a18189043a52bcb5a421d95d22bcc3878af08287011445081b11f55049e00280012d2e11249828411028607f482a8cbf024e20ac10dc0451dde3cc2093c001008a050c0fe905501825a5c92d83b30882006c0938f311baa371c6378dd903be13f40d8826b1649049e001969724b60f541d980c1024d050e06080032d2e496c1ea83b3086608741198127808a14040938da11b2a37041c3821b019229e2093c045260a1a2c5948c15142a08dc2c296b7028614440934233808a3cc46ea8dc71ac2077c08a84fd148e03244e0421d80060874118c0451e6200d4118873f10a6459c0db8ff2846302149a7970a843b06240018387041a368428081df1609083604181a782aa1d020c4c045006a000c0c480830e7e1d043df9065034e247c7c841a7808a001400184ff25f6500455384712d9e3a6a060c001000a0114001969724b60ecc2248441260a006c20881cd03ea109ca898a7509d20834087813b0182069c0e18cbf05fa07e415582df0ca20a5caba804d105600a410ccdd91b8e37540228f310c4a208a106c04500025a5c21384e914ea544c0fa925b07aa006c208962b041a19443cb954d038a0d8406b8219013a181c4a142198002594405042119baa40340ae9004841740046e88e37201507fe02292f7026904160008045013a072408241eb808a08a20f4c0050619079e280966a83bb038404141db80020014208850308fa0c020a6c501029907663e3900683af1a2447a9705152907460008b4918be314caaf8c5a839f366c79c8d9f2abe3672054c4bb028213cc05441a98b86148a0d0d4dd2ad636ea0c2cf0709f23c320c1c1a1000105ee15892b682ef0004244815306e61ffc12341619836058460787011815058637d870d1819057601a854c82b7299c5cb4147ad6605ba09ac00105620af40a792b282673ecc08e8dc082630d2c06d412798322842090c0550781046e28085051425042eb608ff281ff039451189c70b16287a072c0e5138a161c4e440e58b12164c51040b38b02163451040a99b52573c6d240a78a9e15040fa40a59f8a566cae08f16812308a47d58a3e811f118c4df4089939211a44e0407b8002054cb1a807b21d215b4a8e407f800212243cb8153083613ac247837329e101ee000805d0df258d2038d3a10c5a361a001c00300e20014000848900f658d421186090ac501ee000805d28be1be2038c001000608fc2448153083601c4078810d28422252038c0050002000c24481530836182427540038002054c20d80a1003e57940518059002641ac8748071109201141968079112a1fac811822b0db6236c9f0842321ce037492b833b1032000a03cd421000101c600280010912190c0a9841b0a0650ec3fd933f101218242e1906b026217c2032cdbd1baa35dcaf08dda80bf53240004045814a0002013c6d30f0500960008005083611f4281911f0d961144180401d97ea423c95f4011800a191c11a400981460002002c079000300042bf8005004e174c03d81e7008900060008005004e174c004938106210026000801100120efc1d383dc802300241df801d002215cc20c85610c3a2ffc0fd8575285218dc34893a28023000400e8005004e174c20785bd293e4e7c011927300224a0428b836510c2179200ed6bf00120efc00280270ba61c541b7801d081e065c059401d8002002400280270ba6079c3a496bf098a113c20184f5077e1054371862107c60c4c2104011800a009c07285d28003004400086e7000a009c2e98065015100060088009077e001401385d3081e16f49d8801d127e45bc22292330a7201c48dd83fb004a594c28192bf000205dc2f1805f1159009620780050b7a24fc8b78539276201c48dd83fb004a00241df8959150a1114024802326e2527c752813700fe049c487407f801211943ef80ff1e8101c6222804905720aac638405f800a009c2e99653108e4afc00085e3293e22ec45b887d0b2630e200ec01d0a02155a00ec009081e001400885bd00461d8c1df801d0bd212d200ec009000a009c96885d280230c44002800900aa009c2e9803522024d3a004c01100121452008c4d9000a00442de808f28be007493c4045a5c21b9a004c05f0dce0114004405f8022002403d800525ba103c2de8023004e174c00a80e52502145c91c8660801300242b9805f0dce0c4400280270ba610e48b187a920ca13f408f94d1093607f435a937280bf004402f86d700e201ee1b8800480e3001498a83d7127e0e4420785bd27620b5c1f487d907aa009c2e9888312361c4440b813b16f6082c5f5405f800a00442de840f00be4ec43088005004e174c1ea80710cf217ac4c1837f0ac9017e2bf8005004e174cb4c805f07aa19e418a844a80bf4e7c276805e80e3001401385d307aa19e492783e480bf001401385d31092047c01a840f0b7a4ec402483bb077210cc054934f049a1d0424a9065045a34e424d93490dd220143ef40118ae600260088008802b432c90d40098bde0022008c5ef000a009c26c8071015100160028011122e017c00a8011000a00d422296c1036e1cc439e807f021e04448cb874a80bf00440028045ad2a1362021c2092e21005600285d303fe0044b4a896122de428422281350112075c211841f26b6056c2b94011802a001400886e7039e) (q (ReplayFast.packedGroup 6 0x11474c4313808a3132188c04519d50c360228ce8861301147ca4307808a3642180c00507f5090e022824285db011474d42cb808a3a52154c0451cdd0a9e0228d4e854b01141c64297808a0e4a149c04507290a0e0228f9084ff00143c6422b808a08aa112c045044909e60228f2284e70114795426d808a3e12135c0451f0d09360228f24848301147c4423f808a339a0fcc04503f107c602281f083eb01140fa423b808a359211cc0451df108ce0228ef48453011477d4031800a00c20a9c153000105660ac8000829f053c000415782ae000204cc0990001027604e8000813f027c000421d808a364a109c0451af1081e0228d98840701146c741fb808a36520f6c41b0001076620b8000833b1044000405d80ba0002093c001000a049c0598009009615042a285170822067442b844103b237646378c6d090e081c8a38dda83b300040028045006e12440ce804b0a8a10442a08cbf0166049c0ea8009234e0f6c28b88211072319424382130d5205841148fab291e274a0cec001006e12441ed850516e5049e00491a71ac500de00491a707b6049c01b90a11ad900de09380b30012012c28b81d5033a080c4b08037103e371a01bc0370ef61df43b5945a833b049c004804b0a820f6c8508dc2824f02cc004804b0a82469c28b8035024e215c4b0925d1e2e347468f81d5028609ec04281ed1e79050e3a195150e7d049e00083db234e049ca1180b322721cfc42980350096145c4b088a3036e3c3a093c04b0a2e02cc02191a712c2228c78c40c1808a05749618f8681670114798804500020024025854107b603044b080b31b2e3e4c7d08035269e508c39f934d1f1502ce4b080c10012012c8d38517019e5a5c2828001008a0f6c8d3804b0a2e00240608961019e208466280b2819f011477d8d991f2a083c08f8240818300240258541234e0f6c28b80c12142030e0228d911f26253c77a40c18096145c27f80c1006a4d3c3a187f926d611b400080450096150401a934f0e82419408f849102ba126c9a48f9920f2508474d40c1808a0004004804b0a82145c6cb936b0fee4194aec8d4f10ae10cc18484f1021e4cbc6c940bf808a189c3118d94811f2c6c3338b03011d02ce00d821281470014b65409b8d161652025c045000a000449080a3009610448b7804922a211241dd843307aa108c05981cd017e050c11b80c3033a049c6e080c11ba6318c27e82fb043a14ac0bf9575267e06cc02d809b1b42033c06a857b13c62a2a093c04503be36446cc84fd29b21ed43e1846f0b26427a05fc001008a001402580a3124245bc8a8843300920eec1ea8423016607342248441082200d405f81df198a00ec7c286ab19ce4d3c0ae80c30e7e3e1c429821d00ce0134aba403b808a4b0c01d8f94817f011409381cd2d6a02fc7f184fd023e260c12f8a1301922a2a05fc005000200d496181b72d820d147fc873105f61cf429581b1267e07f46d080828167011402483bb07aa4544490804b017e07ec213869709d202cc0228921009202fc0fa819d14ea0eec1ea804b03f6108c8a8916f00da1cc4397873d0f5e08cc01a934f012e3e447fc940f043a24340ec4233800201144908049084e13a41dd83d5009607ec211916f014637046e984fd1a8e3ddc4f140bf800201241dd842307aa4544219916f1242028c02582332d6e5144a5980c90af62a2405f8dc1018213f403f8da1148d02fe000804500920eec119806d0e621cf4490915128a20f5402596b70af62a24064962b014645bca5993e1084600d49a78097068a3fe47f1807f043a01546d080bf2d0200a2119c00100920eec21183d522de2484051804b046627044e189c7139213f4233858d1b823f8c2a49002846745444909304846300141ff421d8002001420882fb26ad086e02296b50a763e72047c9c1011e26f210cc045198d08464df89c908ce27020cec2b7043106260228fef04123e220a1c045175236da060cdc11b9236dc27e8b908163001400081c7244e242204bd1f51fc5012e0c496972d32000406084110096025c0a1819d000a00042de884b20aa20cc8a880b10cae46fc909823b0751050e00080050822012c419916f2e52454204bc18907aa4e7a025c0010312012c1ea8b72809700140008045012e4d8c00481892d2e0304208882b0286052c0d4828900963eac1148810809701140a581a9072a0aac10d804b0642584c0bf935683530da41b681a904ed052e02282af05760e5204bd16f008a3cc400481892d2e030404b814b0fea5ad204bd363247601140608f6b00120624b4b809707aa46740fa82291f562b9204bc0971fd213dc5c8409782ba13cc04b414b808a3cc40ef8210816702cc50f8a230b06286a059c0b30295086e32285c52d99050e02282b314ea16a40a14219808a0aac0fc9534818303040c4c0490471050e342868315120cec69a41279f224b0c7c440c1a2a20014000925b07aa10441d980c111da11f415c9683106e026427140c18002028c002804500025a5c92d83b308921104982801b082203040938393175a409c11a8cbf0312050c10c8233008a0874a578236828707f40a14189808a049c1c9823524b60f54b4b80030312086c1184235a0aa16f41a085e4831301140938bad204e0e4c06081890467513c19c8bab045106260228001000a1044b4b925b0766) (ReplayFast.packedGroup 6 0x50a434e400d807600d401b804b0a2e5a4c022824106fa0e0c0f085490a9e0dbc04b826d024e047c27e898304fa13043a1873f0e820d743fc885320ca013c0068066812f0114b49819d0096145c01d80370482152429e854f06de025c051826a812f08fc1f7803509ee025c13684d50806198c0a0813d224e0e1204bc4f7047e0fbc08f827d09820504201893d0709011601d8035006e012c02280918122153c952812681234b0c2034045ad260fbc01d8035006e024405380450436490c0db96c11dd21cc4016873d062e13ca048d6c1033a1904341845d06210116025854f07de00d403e819d09aa100c08e802f2bd100ee01a8b3f0096066c02280970166012404883ef061a00ec13683d528120b5c1e889bb0882024c80e403b861a0fbc01d96c1086a0d120cdc09701220384093c035269e0dc42088080812f0244025819d00da1cc439e80970a9e066a04bc445214200dc02581f5012e049a0cdc44507de066c26a88f12a35066e20183f72825050e01b804907de012c0ce811f258609f4120813d00ba0f541f49409073a028421986732ce241dc0ae846506bd02ce01b809104e5029e025854f033a025c0a14091806a00dc02580910166428422280a700da1cc439e827b281e03bc022812681df00dcb4a8fef1e7a5b04077900a832b00dc1e783d507d20eec29a967108160f8c23d939e8167024405180b28287111429c854b237649541de40b38122111401b80b303ea029c850804b024f108c04740b381221114b4a804900fa012c2a780b3024e438ca8d814302220474753919b1d41050e83781dc824f012c2a78049006e0674b5b839509e20acc15582db09aa08ac0d640b38096153c2a88091088a5a540248037033a06540cd8511033256649fa8859026e4f8458193e5298a41bc5788ae315422bb42c381690545029e04884452d2a01240258097014e13143eb819b27e9029e0518090812f012c0ce9695014e0c042858097088a00dc7ac92d7257e1162053c47d120d025e22290a10096067421b842309610246025819d0122153c04b83cf07aa0fa41e880492d260f9c220840d08b638141e44097809602442a7803500fa00dc28b80a71dd208040a1934f04f624147d980971b4201e47fc40a7809602442a78035014e45eca1387310e7a4d3c0598f19197632f421a96c11e2902ce01a80a722f61cc439e934f284e01240488905021e58ac991804b19a23d6c21a8f60814f17dc7a84091812200d403687310e7a4d3c7af409181c244e201bc0b3009615048d38517006e049c01a811f269e1d0489893ed11463c740258517024e02cc01b88a3006a4d3c3a09131023e4fb48d38043012210f478f40918096145c09380b3006e228c01a934f0e8244c408f93ed2586469c7894045808a029a03dc045012101c6022807a805f01140384005800a00ba007c005001d0d260028ba280030d240004549808a1aaa2a2c0050d610bf600282fc8a771bdc0004275808a09d223dc47b00010a3e0008005008a0a3a04ac005012914d64018000891f123c000452f8f2e0002295c045235d023604680008a5301148c745258fd600021c0c0050701148e41380008a4300143e84093800a024c000451d800a15e216ac2d500010bee00282fa85f3001417c430b800a0c2a19ac00506690c9e0028326859f0114167451babca000210ac045042914660028cbe8a2b00144a04163800a058a27ac0452155045e002811680c3011403044f3808a34aa278c005171913ae0028d3e89c72d2400044d9800a42fa26ac0051225134e8488000899b001486e44c7800a337a262c005149912de0228cd8896b001468244a5808a2e7224dc04510311266a8c8000892b23f4000448d800a2ee2243ca63000111de0228bba88eb01145de423d847a0002237caa3000111b646d800088d701144624467808a54b2232c005111d110e00284428513001414441c7800a071a231c66b000100b6022802c88c31dc40004457894a0002229c0450a5107ce02281f2889f0114a1a40fd808a03f2213c045084d069602281a4889701148a64449800a468200dc01b000110f64c28000887701145d64437800a21ea21ac0052c35109600284b6884300148c2441f800a219a20ec0451f55106e9598000883300144314417808a411220ac00510c10e2e002838a882700144284237808a08da208c0452aa9103e0229684838700140e1440d800a4aba075c00501d5102e4258000879300141e44407808a5ab2201c0451e4110060228f3087ff01147be43fd96e600021fdd6b900010fde02293a087e7001426943e9ac6a00021f3d44100010f96022951c87c7001442343e1abc600021edd43300010f5e965800087a34f9c00043cfa9da00021e5c04525ed0f1e8de8000835700140d543c3a57200021e0cfb100010ef6002883e877743a400043b7a96e00021d9c0050c110ebea1180008753001441e43a7808a2d721d2c005106d0e8e002883287434d7c000439d800a0f421cdc00524810e56022908a82a305440004393808a3e821c8d029000102860508000871f0114625438d808a312202dc05b0001016602c8000871310740004385808a3a4a1c1c04519c50df60228ce486eb01146cb4371808a3e4a1b7c0451f150da60228f9c86cb01147cc435f808a3e5a1a2c0451f1d0cce0228f26865b))))) (q (q (q (ReplayFast.packedGroup 6 0x56028804f008a04742018043002a04442bf8049079e01740ce83ef08021a2c053862300a6026c0cb823880a70aa402982ec80a3013c022811f06650116021800900a20c1c21c91f10f521f0c02240518012013c021857f00a21d7c3b087a510a60854036823700a7002402483cf033a0fbc0cb81e90146100a028c00900a2087427b857f00920f3c0ce83ef08021a2c05380bf0c3a0dd4103949f081616f423784870bae0a9c144856f028211240dc817280a30674027810f22b20e8c8cb847d001215fc02483cf07de100442080510842081a027c0430afe002405980c106ea08543d49131009e0c1c029821d10821004280868b017e25d2029c00922ca0194399404f80860024059857f018208543d6873900da07849e087a920ca44c43d587f906ea147c1c6838f09fa4c2c02791c300a605ba060c0b3008600240248039033a0304183931d25fa0f3423c821d08460b5415340c1816615fc0048049079e06741f784010d16029c30e8207293e102c2de83e30bae121c2b782890892075c04882d126e502d649784b0816715fc0219281270a1cfc429806d0b225184053c4010a0225d458f8d468147044c08e82a68137011c49140978a0a258a030c04900ba517c030804281230cec200406180c2024204ad59b0123114c11c408f80860e4c1148527019d01ae4f78a050e0a2802033c50b0aa5019609e846680bf0fd492a926e809749140c1404980920024021803900960c1c48e82028097012c25d804300924e04136949b0e621cf49f49385059601e41e0404b8092012c0218039270247d41a2404b8092010c136843901810126126804300aa43fc3d2873d008600e4024804b27d24e149df8305021e04740fe8517080652b45c482ed0e4a0aa2025c7a50012012c10e804300aa00e4033873522620eac2198317232e100c08781e70801012eb7980428093010c004803900be01248fa821c80931e9439e800900864e149df9163060a04740fe84330a2e100ca5694cd0839010e006827880770f641d7403787760f641f481c9051e0fd41f2810c805b00249278d7e803704ec02388f6801f142c5fa400d801200b4007801b07de003401b804b033a07ec1898203043a01541d384f70d8a1ed43ed831f054e00ec10395e10476153c1ba85bb0c2e17f4117813508be213201dc00d003600b410e800f0406015401b81fb0d8a1ed43ed831f054e1ee439c84f7172210cc090831307de012c0ce928700da08ec2c992b11a8e051419a402d801a006c0078009040600dc0fd802d040e53643db87270096145c04d8400805b0024025801b07de003418984350146012c006801b06ea00dc0fd800f04060154200806b047615440ce830f060d003e00d83ef001a00dc02583cf07aa00240fd800f005a10d483a83752d161002016c3d507a200b407a92252d2500b602580090036003401683750a9e010a016c3d507a20fa402583bb006e59c4297842d203a0f3c00d83ef0a1206742908009001a017410e802d060e0e3c0fd86f308b6038c1588427137627fc50189ad046e5a4c2c986bf029206ac0e9965b13cd00b600780370036003402583d5001207ec1f48509079e0fbc0ce844308ae10040fa8237005a0eec0ca809506ea479c96b862300ed00b602583d5001e00dc1e8819d013a03d41a48b7b0075003e01b802d001d00ee0bc845a805b012c1ea83e9006e41dc1dd85090aee5adc00d800d00120f4426889fd2d2a13f4183401b807600dc0068009005a5ad4036872f0f5e006caee403b801a002401d8d7e80870f541e886f307d2012c02483c9038e5b6201dc3d507a2006c01b802d2d6a07d44dd90992d25006e01b802d2d6a07d4025819d0076006c1e783d507a2114420696171375006e01d8093006e00b4b5a81f5003626ec47896170459006e211804b07620ed401d801b001200dc01696b503ea00340ce808f0d0e03c401f9317081a10d421b80b506b2010c813869f10560192021c0dd100e03fa01fc2b92d0500ee01d803f005a00dc0fa96b50846012c1d883b51eb2023c07893e301ba26f44038088807f00dc01d801b005a5ad40fa804b007e1a7402483b923fe14344dd80eb204e0ea404c82a0807f00dc01696b503ea012c85c96b7137500ee01b802d00960f541f48509007d00b6004804b0a9e00346c3801b22ce1cdc39381df001a012c28b86250b321a2c6c5401b801200dc6c2800d806e012c0ce8035007600340ef96b50aa214f42a7801b2d2a00b40db87310e7a44e413d80ee805b11140248d0d1a1e3fbc0c484d52376503c7d683010e861d041bf811d0b721fe4898874702e9006e00d804b006e00ec00696b50a9e077c01a807d0a2e34648008d1b281e010c39f87412006214c89881b71fc613643578ff91b424594761401b809600dc01d800d2d6a153c29e855103be012401a8517023e4d3c961898304fa1d0c12f8259027a1fe47aa83d507d20f9cb4983bb086641dcb388465092201f410592d313210036024803b006e012c0ce83ef001a10cc1d88441088a006c02e83cf073a025c048840723fe0574206802c812f0034222803702860a0a048c00d088a012c2a781270e7e1efc2198045923e100200dc00d088a012c01d8035006e024400684450882012c1d8843307de00ec0e68037033a090411f826d0a92356c06082fb0036) (ReplayFast.packedGroup 6 0xe45c487a30f5e46b46bf83d1017e0f642af8d850c4a147c06787ee81a700bc20e800d03e600e40fe80d317121ea4832829f008e10e406a8f6f1b0611ccaaf84ef092635fc2e783d1017e0f642af81951b09035600681f3005e01e49cb8d4c81a700340f9802f021e04dc0948d8117fa3532066c5450119032612e816904a22b1205ec6070b5d02a6054824a814f168c053407595ea02f403a8bc0817b095412b8afe81532fc438f87131789029e0e282e703f1024e58387171675019e2118962806f360401b80651b020674053809280cb00346be4037806e47c43d68739293635fa01bc067009e00346d480371b4a01945c884330199024e6c091f10f5a1ce40cd8d84806f019c027800d1b4e36a40498433006e36ac067819b25de1cd40a091311aa650dc6cd8129299a07d45238423148900de0068da91b4e00dc6a980a9017a00ec2028dae806f024c219800d1b52369c02780cd007636bc01b8405019103366d48da71b4a46b499187b51ad244c4a669437039d03261ec83bb07a204f42268270817b0034054814107b209c422683d0806f02740068da9012610cc6d3804f03a202bc05e875d0f5e46b401b8da4817b02bc04e800d1b5e0674a1b8d9b0252533446f81051ad20bc491681d50896077412c80f90445024e0068da91b4e019c027819d1722369402e9201047e1f343e98d5310a61d9c057819b286e05bc6d58d9b027a0f6401d8129014204141f4407184860282033c4fd09ee36fa008c00f07c2003c008800d0912054c079800303da408c0ee852508da108c44a829700e20ab4024912d0c72254434a833b1b8e3d041378db0803b27744e8825f137100460078153204650ea007c00d0022227c007801d00ce09dc027826d037236ba033c00d0276227c1838d571b3e369c1bf889b00721d84429819b036e37046d983d9133e00c453b401d802213f42808dc6801f004409d889f001e0072018c0fd204d007614b846b14dd0046007847d001a140c2918121002200740649557006224bc017822b139d00c61f78c4f04fa0dfc4f5401d8a06003c95f801d001e140c0f6802f0456045c4e78b5916ae0a8407c846905d22d6a00ec52303da178408b829708d62d545da8501093500468cb852300220074a5980bd019a017401883e70a26085200ec5232aae003c14b850313da266c0b589ea8023465c281973903da007420c400f84f211f428181210022003c15882b9057a0b04231821b07660f2a008c27908fa140c0908523052e004403392bf22b2035404982eb04560c746bd4093988a24ba033c47d0a06050c00e8658802309e4008850300ce0076291847d0a06050c354801c80cf00bc115835a801f004413c847d0a06148c006829705d6024c0c08155257e45645b890e700ba034c22383a5001e00bc1158831063a019c79e91cb13b5055613c800d1afa00e4008829705d60554257815c849b27644e8816b132d057623e85030242148c275824d125e0a1c18d8c4e82ab11f4281852303da465c087828b0d9a10dc2f08c29093605744b1800f0826137c02480a100262c74a3c91ab02aa1cd2145c02f045630a20c0d63b108a4afa049c011052e024c017822b08d62742049c2ad055e0aac008827908fa140c0908523001a0a5c049840b048624bc00792bf0de201242f083fd07ba03042d68c2912c6126a060c8dd0a0211ac24d89d0802309e4281828b03b20a8407c84e905560abc15682db0022439c9f192bf0c72060404c943b0182091a0c0c5030542439c8cb80c5257e4f8c291847d03da0c9c2b5802b886e17840d7401188fa140c29183a10132001428981810022007620583f08023148c281847d000a144c00c802b024200442958239003a151c24642a182ae03b41d0428f95e211a4573428b84f2140c23e8b9f01f213a415782db0a0611f402e80050516003c291851300320604008852b00760072007c47d0a060484291800d125e20c495f92bd001e1784abf40118a46144c145847d0a0604840f6881b0022171c20f86a301924afa13ec72b18a109e66c0804f001a227c1368d7c84ef227c09d804f001a09b46cd837f1b620a5c3108a7a84db09bc98f84791aa109ae0a9908284b30abc1568242849b14ec275405787d6015a124c389159d09061a78b84847f13bc3e5423b8a061472031c5e300c508e61c48420846f524c0f1422d84920052058c685016108a6128885c842f085c205421b83da0d5a10ac5030be1082e1f6830a820f146c083416382c616aa0d4c2bb03510076006801c8407047c18c41ff833a11720f4d59b1cf107861c484cc83bf057c1dd41bd837a00520eec2b903fd07660f682fa83a707648b841c7926e010a0dcc38914d906b665a840a835714c4021419ba2ce00520cac0cf2111003e2ee800e82ef05dc86c4139894604e20c4c38904ed05e60048b1882e70e24b99415d99920fba0a4c3890c1d05161c4860a828707b4270413583da139a093c1ed05f104860f6911e822b0e249d8410d80ba4eda084c153021103ce0f6912081df0f3c68840e3879e3452067c1df0029030623e840b03da44f205fc05d03b20f4a059c00d079e33da053c3d90799028e004841c809f0024024801503f6013c18340659aa60454afd4051802a0024021805100a74e040fd40518092013e1ec80f3008b012402180391069)) (q (ReplayFast.packedGroup 6 0x34366802907ba0f3c8dd81430ae20f142b78ab3018e07d40fc82ad05ca02b2063c153153e033c58d401d8032129c241847f08fa0fd47a080b7052e0ff4019800d033a1b1c2f3801d0052031c1e183dd014202341e7817b0636507ca5d401d8b4e5baa00cc297016e00cc0ce86cd0a5e10dc2f080e3095e007400c8681108a51d407f805e803b02dc004849b0a5e1784205840107fa0a5c019800d0d9a076c090926f08a20f7401485f520f60072071c52f0bc216fc0ce843708160a5c01980e3003208540ed40e38a5e17840ce8437052e02dc6118150816f038c281849f081612b4366819d0a5e10dc14b85bf0bc200644229475055e0ab41738895016e0eec211949081c7140c24f840b095a06742978437052e178412c91b90031031e00c85dd018e127c29740c78d9a104c00c85dd12c60024366841309363dac297809d08fe128c55b901d1851006601490552452131c0718009003212b42578963093603d412c816b035e031c61440f581c600249149055098e00642568963093612bc190802902ba179c36680a102820ff41ee83cf00be03d40a3967303bd051e15680f91851006601480e302ba48a482a86c70032051c94a80a0803309641e580f902d6473c929801902fa090c06c9463057e06c20b5c1c103f1057602d937b22ea0b640fc4147805241542f3922900121b3405080b7027a4b1c85295ff03f22a2454f8a41008610040fd8501028d02de15980b702f5038e9149055098e00a40fa80e312c6100411096b502a212bc1478009093505467a0922926ba179c259815106360a1ca3c82b3125d0546453909a81c700a491481f526ba1b1c25680330012108c9d18ee91e7611dc071831b21360bdc91e92ff02a2007c05040e3a8f20acc0cb80d1953e295a014c029033a00cc1fe80092d7e065414b80e307ea16fc06884a9086e178425685b7064a42741e884550de613a454b91b703460362068c02907fa0024b5f829701c600cc0ca80010922057402e83d10de603442ef822504fe16da068c0290922002401981952d7e0ff4000829701c605741e883cf0b7e17040ce940b0bda0f6c1ef8bef032e0344aab824082bb0a5c19d849b1e8202442df857f0b920c942a185df06fe0b3c5b38b69169e2dac32a92f90d361b0a071c033032a00040ce84150a5e0cec2f28f6b277631bcb6080e28053108c14b83d9001a0024014882b02ba36c400880391b9d05760f78f4e822734240f78c6e8053044c019800903020a5c0ca83d9033a1b1c01486f102de019c159816b089100a636686c7022600cc0048181032a0f64006819d057a0afc22491bb0bba17842d881cd02ba5a241bc96e5014200440ed804d042a44640878731005256140e3415d852e01240338f41093605747b5845f06fe2dac5b184bd16c1065620593b30479060631f864b0b7e14cc0a1957e82df0a5c36386f100ce00241ec8033033a044c0b7816b8bba17842d8849b02d505be291844906020b1432084a301f24f220b5cf41052e01240ae8f6b06fe455a0aec1db03fe50ec214842f1851044e342859d0226067401983d9073608f42be85c105820abc15d80f9054a002421186f100ce126c0aa85e1125e30a20aac42307ea00cc05a41138b3a169432586450b7e15a42b385230bca1bbc291819d0a5e008c20a829708b20124253800912c63dac7a08153023a044c6b04153897e02745204143aa9a089207fc2b11062117a074c0e926f903968a3852e81134efca6893390e7501e601c84fb0f9d01ae122840a807f01e400840338286022423e82ab057201ac07c83fd00120fbc00680e507b200fc1d08099074a332c0198011008e594c620897118c900ce01983ef2b0a493c39881b7008e32e2072c63b056e0aac32782b903f21a4c1e183dd074a039467e80cf01fe17cc10840e587de039402396b481cb0adc15581f90422271c03683c501ca1cc4ac28c6082870034035800902830aac15c80f907de192431d82b50c9e0bd434a829312c605047b58c6d279213dc2198a1313e20974872406b801a022415a85030c920bd40a0803905560ae407c82930c761a54b3c806b1ed647d4689842307a101ae211806a82830aac15c80f9056a0a4c31d869507de341c1c389f913e61c044fa4089801a2944044814105560ae407c89fa8283022415582b901f200240a0810f001a294421181531411022615582b901f200240068a5107de18ec15b8287051a037402381f1028605540ae83d90d265ad4044415d87fa0556006800902860aac15b82b901f20a34528828701ba004c15a864f033a108c1e883e92cf20b4c26480a10a5e180c121414385560ae407c828d14a20a1c06e8047028610e462892c319e9054e0a9880b09fa33e20a9c4fd18b1050e1f78c59249e32ea0a0c00d14a20aac15c828701f2036a082c1a906d61262079c2ab056a0a4a077c62722d503561d1836681a7526419b934a807b4d0c297402f8012034c01e800d03e61074017820904320fbc024801504e64e041ec841107d20f44023829f026e15a41fc8f6e807b034c00681f3007a4e047af403d801a07cc069803d005e10740fe813717121eb43a2873927d24f040db804d01de026c74540d39b0e084c00681f3005e10740fe80d501a6360206acc47188a035429183f90a16144c42d40d5826e0a7c0238f6f1b06) (q (ReplayFast.packedGroup 6 0x25c46bb402d800200bc00e80090052295c2118a590a0236f2014c049003a003c000802f001a00d4041873f0e82214c89881b727da00b47e08035007a3c4a00ec00f000200bc00e8029010e04449df873f10a6012401c924f036e00f473940878052012400e8039001e0024043809523ea526c39887a5015a25c41d58d6f08660c5a056c0330002319c6e5847d0a060c5c11d81d9047102560168d6a810f00740048029001e35fc02bc0391342526a01eced3277d00a60048029002a00c4196811103f500c60078025006200f2012c3d907d215a401d8033004a456201ec3d907d215b401d819d00ba0334007800d000202d41a683530532495c0f8958a8053067402e80cd079e00740078001005e0024019800d004e00c4014803b07b20f441f480b50ad20d4c365842d007900c60ce805d019a0f3c0078033053e4ee4023834d06aa1b2c7b7810d016900a600083972d6a07d457581e9022235c2013c3cf0066067400085230a060c5c25a84330a16144c287885b07d20f6487296b51ae207d4575401d801a3a04004800d022235f2007c00f003a0004017846b0052021c02b8031054a05640134087800200bc0148057006203f454c802680af2d8c0b38ab5103a2742014c001005e108c14b8b5e803b0004017800f132e295c018881d08462954516816914b1003e0ce8001005e0024019800d0566007423e9159001e465c35a83a3086608e4872960300863d341778f4a803b0a5c00e4027934a059c4ec401d803a0ab415782b305620004017802706c200a406789b88053009c14e82dd05360acc15782b1055a0d8400e817b000200bc004800d031e108cac380d0804f00740bd82ad055e0acc0ce803301ae036c0508447087e090c8a38301093a063a00ec17b055a0ac40ce8117000200bc00684e927ca0b6c174831b08063cf479c8027003a189c01481d504be2d3c4778b6680532bc4b878ae0804f033c0de8087154100760178b6514b6059455d4019812a010a000c01d00de362c00c86d30a02000492b80b1004e056c0e59614804f02c4000850300ae108c014802707a241f434c80ad009102c600080c72102108c07340018032140436980010876409c063842300bf285c509870d1429000600c86d310560cec28180570001007600e805f033a006436980b12d7e031c02b84c7067602dc013c0270052006436980c72d7e067402b84c70676495c07b80f92c764f3a07bc3d10d020ff4019819d00321b4c156868f04b203dc050801f2b660bf41a884ab094210c4937852e81ef0ab4b5f819d00321b4c0af81030046177c06040e381c61a52013c02907a2006436980c72d7e067402b84c706760ac416086990d2a009c071c1f1046d00a6b5f80c700ae0674014845f25b201641e580a08053006436980c72d7e067402b84c706761a7c343925707d2038c014824e81c75bacb31869880af00cc00c86d3032a527c02b40c7ad7e00cc00c843b018e038c205819502c611fc076c45b07a1038e06396492d7e067400c86d3098e0582063d6bf00321b4c2f285ed26c60fd4b7282d12dc60582058c0192ca60064369842303de52ac00e805f001a067405884c7018e009c071843b204e02d407380ed1022080477040ed80320ce416880d681cf006436985a705c658eca7040e38676056c2d680f703aa0612063c19d084602c426380192956003436983c3016a0cec83a930529c102d621d8ce115320282058c033001a006436985bd08164dcc9b18195293e04542eb8c1d049220ac2b782d1237619cc080405f8086007400c86d303de49cc28185bd2dca108c00c86d302c21a0492b804907a21a7c014c033003224bc9e7401d801a3d3c00c80291d1e4fa43a091310222459400e402999ba00cc0ce8196803b594c7b54019803200cc06380190052017c058801d260a1a4c33394e0803b02c4006800900320a5c41581130066007401980b50a5d02c602f82970052002400c869900ae108c7b5869908d60a5c019819d13de03e415e82c101ce03b414481f907a2038c08580470161042e1f48b170216375202fc29700520024019819d00320acc15782ad0512017c21180e3183a2254205852f048657fc1f48049025e0b9c03a412f855a0abc15982b1052e0cec07a836105ca04ba07ac0750091038e14b84a520ea0cec0488f4103ea5ad4475405f856600a4004803300320ff402f801d803a53ba02fc2af05620034205852f096257fc91280bf07b900a601486810066002400c80e301ea129429f859b27761a541f4852f0562117c497805e81eb00cc0718019281603d40cf819301fe11ac14b89ee825f11ac14b8f4113ca27da07fc0eb09d103d600c85430bca16fc01492570d02065400b85b3008e24bc28a80dd0d3e0f42071c0290d0200642d381550bc9031e281852308fa4afc090892e81830abc17387890b6502de34c907d015b096403a4057833a04bc19d837906ee000437583bb0b7a102c02b9362803b30741124019816e1b340ce800d07fa0a5c00c801d0052019c1e1841301421e841f18c3c803b02dc14b83fd001200cc0ce86810bea2114a3a907b0b4208f441881810092112412c85e10181006605b83fd001200cc366801907ea00742f180ad0d025bac2d08143237502b600e85e3003211f47b584a70946120c1fa8401016e0a5c1fe80090066) (ReplayFast.packedGroup 6 0x495c0568be116ca2e9c5ed81eb0456197c0c582cd25520bfc04a82910c0e1e040fb8bdc815b4d8c01785ef00120674056871716ee304c5d781eb031632a49548781012a1fa4303867d182d02b60009363005e2dfc29481eb05fe30b43708bb1255206ec04a86071861024e0498b26812b12540c380a0800f019402980070846025460386ff1811019604382e300ca13d41fd801f00260b8c21d80ac80a7000404380090162010c02480150076014c14140b1810e00cc340862901624dcc9b1840b0b7a07f428b80b3217605142eb8149024e204c11783811dd25ad40c8877d070e0982059c5bd00765baa058c0010c52189c0438009001a02c401d8fd51ba24e0480040b1805e189c004800d015e02c47de92c31b5902c600680090c4e00bc05780b1270236e2058c00d0012189c0178925015f00047f28fc7118e370a04cc01f0026037a043c001015e02642118087055a0aec282869902b2038c02e83bb076e5c0c04a838700a20cca057c087055a58ec15e925726fa1a5433393da8133021c04c8ce106d606740508013003e0ab415e80adac76409c5fc40ab8092002400686290c423ba47eb8dd3209a3fc204cc087055a067405680ab013102b604382ad033a001c055c4c7076e58ec00f8013057a495c9be80dc810f06740328083010e026e00380998e0e056a043c001010e141204ac42322d202465e286fb178d021e211806501221a5434c86670b66021c0e48242810f0194019819d0d02106c04c86ad010d024612c808700ba1ab41dd4087884603d2041c289024e1bc2032c2e30525015e2de8465028a142482a403f83563b8201eca8d166d00c60009588805b2c2455c8701161900a600086330c7a1b52013d6771841008e15982bf0525001e003815b0e2e1c2c61b4019967a2c9c3858294800f056c5f186fd17c100161a182968003001409b802700460014087819d08d60004405938508661cfc3a0885322624f049f6913502da01347b5813d0a464afc050943b07465bfa000c0090022006401380090022008c14b846b000a043c00081750ebe1d843aa88532782001c01680291b9604ac95a8d5c805b00140878f6b02564ad46b040298c4e03bc25b4027800a04dc0118005021e0a5c012c46b080600242008015009206740f3875f0e7a4e1400881fb043a00ec1ec84c720c6081a011c005026e008c002810f001a00040048dad08d6010c00680111b3636c46d4822d03ce1aec6d587650eba1f143d78721235a36bc01d8da48047010c002810f001a000403e8023004a1744041874122624fb47ee4025826e0012011c005026e010c89c874122621cfc4298035000a043c0068023036e4fb47e04023800a010c89c874122621cfc42987430efe0824087800d27da066c7ec8005021e010c9f6800d007611ac7ef861b09a500762b483e88033140427b8f6a802f0444ada950e801f007c00980592c1a03e406c4005801a003c0028f4f002e449c09e8001005e010c1c38501044e448a00bc00900c90016000802f000a4efc39f87a710a6003c006819d08c202bc893801708460074a6688592932034c00c827501961b44074819b2b0e3ba45a88304803b0004017948880334b1c9c49498802f003c000802f000a5224b394005801e00040178461258e005cab38337065e0934b399127013206740118483006623c400285130969005e893814f013202742308009007e4b1c372800d0002108c00b88f101d2409c217809b00ea00540fd958b0121005e017950503d6274a007c0090002003c0f5822b053e011c00b8027007200640168029003a009411d8d5523ea356200cc0090c7e138c00c91f518bd00a60048017004e00e41cc8001001e07ac023822b053e00b400e8025047600c40148d3d0f461eb40d08739293636d2018c009000202b48fa8db8805b009c0048017000200b40de8d86805b002400b8d84805300e4023829f07560eb421985172a36566407f8caa804f0024032801780020024007822b03d600bc00680290086005c0419139287d005e000802f0012003c0f5822b005200d439f8853002e06dc05940178012000400781eb04560a7c01a873f10a600b401893ab0156035c39d9037005e00a4006802701c2073406780170a6e142c758852302224ad47e64027833a03340008009001e08ac0f593b9053e00cc01340318012000400781eb008e00c4478803d032603fa01ec0090002003c0f5804704564ee414f8033033a06cc954817f019a009e00c8555096a0d4401380b480630024000800f03d606648a283a8805b00040178009001e07ac1158029008e4ee414f8033001a0674212951b2b32037c07580ff033603e400b82b32b023d22014c047053e43949df84330e7e546cacc80df0f4e03fc1828517002d00961ec80251ede0f4200ed0fb008e4ee414f8033033a155400e8027084a546cacc958101fe06ca013c033088e1274072401d8066067425a84b8803300cc23e850302420fe2007c001005e0034007801d005200c401380830e8244c439f88530336006402193ed1fb10066041873f10a600d40008507007a01b4b5a8018804f00040178009005a295c2118a590a0213dc6c18027080100b6004800d0002010c6d68dab0c4a296a014c01d001e00040178009001a00a40168a570846296428084f71b620024056804900ae)))) (q (q (ReplayFast.packedGroup 6 0x3e406b4069800e00cc0f6838b0a5e2f9486a805500ba01d4034807f89ea5c0c0504069800e435401e801700ce0f44264806880eb000400a8051050501a6b5a909680ab00f400b804901565ad400080730012001c2f38b39150e2cf455c870306862c9c525869d1b4100f60008017000e1a0c86c86a1048e1e8414083b72d120ad402e801f0026012401e864b0c6e1b542df852f07e601545f288dd0fba02acb5a871d01922c1a02ac00d068e0d2c09c80de807b1a0c00390d9048e0ad400486a1007a07ac026c6cf0bc20e2c328403d800e091c15d90d9076e01742be82b5055a0124350968903da0a0400b80390d9e0c8c21b803d01565ad457c8aef04a22c1a01ed4c3000d00e6000800d000e5a1c181802f070e2b8c2d896b4802f001c00b824705760ab40f8401780720b9c15582b303ea005c0038067007a1b2436783fd003a01240338387178204945e3401d800200741e8933b0ca101163108c04807b0004004800d00720b9c0e68017007a08bc022804d24ba015431082630ef61cf43f980691f8e4efc6e140698ef2001a02ac0010012497400680070d6a401c78c8dc51f92189c2ed404d8012013402a8009001a55f46d78d750a4e20e202acdd71e360e1c9a8820120490136004800d0c4201341c382670ef61cf49a88d73001636b2026c621000e1ad41c382670ef61fcc051947e808b00040338009011e258c27680450002027c021403d8002001c05d801700720b9c033819d055e07d401e89630a3218dc2be83d105a60eea01ec001001a001cb4380670b5d00e60fa8017000e07c416082c3056e0aec0df81c5038206740048039007a00040178007017607c40ce81c505820e8c118836700ce0fa413a912d0661012e1058006807b001c367803d0bba2114033902c807b06745f283010c961214025403983d617842f186c90d9e0c04b2092450ca212140c1401785be052c0f84007800e005c16f814b052e0a4c02f81f10f06015401e8017000e0b7c1bd84f511220eec02481cd001200bc134819d001a1dec3be80a10e7a1fcc429804d00ea446403480391b5901d60008049227234f48fd8da7007201a202ac017000e0b7c149805f1122184c02a403d802e052c14b800705be13d40f8829300be22441dd80490c26073431386210f060024017803d00ab18342d185a502c100f67fa92371bad005e03f800900ea003404880171b5a00e400381cd007a36e402a8964802f00f40248387002d024601e8049070e079403a405380a60e4203fc075007a0c54024407580ea00f60ce800700ba01fc19d8083092a0a2401e882a8107131c1db808280ff029c83d83e880eb001c024838700ea41ec0248387002e002400680a901de00bc0574017833a005c003807505ce40fc2f69363043e07d40f882bb0b5a020c0488bc080eb20ac2119169178a1c345e1405f85760ab40fc4053845e00bc13040178002005c004813b113e014c2358a7914fe1c4c53d405388d6000421180170012227c3c240178002014c282801680a7000400b8007001a0024211826b00060dcc03f833b05ce029ca42869f24ae1a541f4863901e244b428d82c1003607c200bc001002e002429240178136001c41580170b5a0ff200bc2e7141e07e431a82bb05e9001e00b8007067620ac000805f0a0a108c267803d07e601242478074802f005c02980b10186108c09a848507ea139421d85f3225a051405640c38162001c0b040b1802e014c00380b100020db420b8009033a052c04183fd00ee0fcc00181b50c0216f42da802f1b42274c168899e81630a5c0ce836d0106014c05883910846105c21d814b169a035c19f9373005e14044ec40b180a6005c0ce836d010601dc20b800d000e0ecc04995690812000409f4093801a0f7203bc05d03c20eea01ec423099e0f4200bc03d00a6024c05886f5000e33841dd801701565ad403b401780a606740498297002e33840508021043e509201ec053012602c437a814b000e33841dd81e3084600f42808a7104aa2e52049c001002e00340298297000e102c9b99363195a175c168832b043e024c9b1859d02c1024e46f898a802f000400480370002032c14b8053012600bc1bd80c30012003400b8fc7277e1d0c3bf80cd1fca0eec01d822f200218a413240cd877e02ba00bc001006a44e43a1873f0efe214ca53822f0776005c0db8fe0802f000489c87430efe529c1178391003e189c01a801709f23a14083833f0545032e04980c3062a031e0008009006d030e00080090092005401d836903f60a0c1af802f0d72080a049c053012602c602480ad99c20eea04fc23306e2149c061409380021bd4004800d052e001c04986270c42403c7ed8dd7200e33c408f8ed90252075a049c0010dea001c282850114e1021e0008dd32006019608f817080a7014c02f80070846058202fc09f09ae0d22029c00709ea0b8402f805314521c6451240538e261c3c5114007810e014c0328007012645a405683870091024e0038065012502b601d9074812741d42d380a8800f014c0328087000e02b40588093090102de0008049007613fc14140938126067429783b30c0202dc1298049077602fc26f8348816f2e4c38b8b9a8163108c297860107d245ac02440ad8002001c1fa80ad07e61412056c08726c600bc032800700a617bc004819d0126) (q (ReplayFast.packedGroup 6 0x1c4ab840b0b7a415401993b310260a145958505090e2df2001c007001600cc0018005003e102c2de86c90d9e05140168031068e0d2c01b856703ea005c5278a4b0e12290a01bc0012766001c32884650856036c28285f5153900c6000802d000a002c00f85bd028a001c3678033001a415402b848b0b36025a016c0010016001400f85bd028a001c3678033001a0d0411a805709161674308401f800a002c0018009000e07ac017801f068600c452d8a5f0cca1c0452e401f800200bc0038389001f035401340058002002c001801f00120034003800f0c0e00b4b43830303d600bc1c3803703ea5ad403d8005007100de30385af2ad2108c280889116c500b6005800f0c0a001ca3286830066003420586cf090a0c8c0168be511320d1c1a581392b3100b6005800f000e519420584cb07fa027403b8092803f012401d80748027295452e871b14b5003e001800b001e004c0008009000e1ad40248015016e018401d8ee906d20a0c0fd820f2c95004e0008007001e02ec019806915261a8436a8671003e0c0c001800b0712004c016834b005e00dc1c389d0806f031422780b9038500b60038a3d01b640c4227805b0141007e003834306da105c06d401394820d2c017803c801f000c0048033001a002c1c48007081616f40a48471012a017400f801300b2016c024800f000a0d2c30a85cb274e4e7c276803d0002001c35a87b1081d003e00781392c19003e34182c703e20db45204003801a002c003800f081604e4005800f0006001c2f186cf0b7a0cdc1a386a7006600640168b7b02e60274000810f0012001c46f80db089e17d403385b727463682016c40b021e0e24003809528ca181c19195992c8100660878098801f000c00481ea8007000c0178001001600340048003007e001c35a840b08e201e420740038016003c0018019004e00b482a85bd016642ec0a2402d800200b400540198002000c00780090066003400580070d061a8436a840b20aa00dc00c8119131651942cf801d009200f601e804b16ca08a45a5404b84be224a01ecaef15be095c57140378002415420580070d421a0c424848509ba01dc86f804903ea00da001c00f021e002c00386350cde19c4332834d007a009c00186e4804f009c5b58b830e362e0201ec10f07120264046400f821e002c003833d001e00c433780db05c20264020400f800200240078023000e0cf408780330016102c82a85bd0d92062420b829301b60b7c21590df00ea00de00b89671b4100c6000802d87121464003400f8002001c005800d0066008c197810f021200641c4800f0a31006682a821709160462007c007065e043c084867701f6052c011833d00660bfc3378019078e0b2417089e1139a003c4ea4019800e0cbc261400f873e1e043c88363139d002e000800f001614141fe4017ad6a01d2005c001000e00b436786c9002e00f40388009001a003c211800b003a01242808019070e00dc0188bd30876409c08d4031800201240ea862104b6022478540198846001c59395cb165a4d143808b2880170004211800d00ea5ad400c86290c423ba4801800b1fad006600c8006805b0004004800d033a003c01e8017000e02ecb438069005a00c421185190cca019c1a0814b087620442bb90bd15123ba4025804912e208046e8404b88b602fa018c001005a01a400380bb002e003c02583d103a6116a016c00100d200340039687033a00f400b85190cca16c4016806707b2052c2be402d8002005c01e800f006200340039687005a067428c86650b620134034857d02961dda026c05d0eee01060ce807e8063000400680072d0e067428c86650b6201a405d82b1055e03b42be402d80020674003842301aa16da007c001001a001c0168031002e00f4038800f2d0e01041ec958b0002001c0f680d48083000403482af03da001c2be80d50b6100c6000802d00d2003400396870176005c01e8071001e0abc2bb8031009202acb5a8b31014a13fc0204031801a001c1f494750062019c1a1833d05c2036a016c017007a01c4007803303da001c36486cf005a10dc24286510a12013402e809b017d0136003802d0bc6005c01e80710d9200cc2ee81ed086e12144c4907500a900b600386cf005a1a4400b803d00e2003c01682e305ba001c36786c904b20074024808f08461684026850111b9013600086c9006600341a5804d2c822f3cacc408f80020ba416e82af001a001c2d980c10afa179c5e78130803b00cc1ec801d106100b600b803d00e2003c157802d011e16c42f385b707b21e22047c02d000e1b3c00b803d00e2003c15780330122023a04dc4db04b20282048c5e724da57fc22880be811f01d4b5a802d002e00f4038800f055e001c2bd80ab15122ae45988aef1dd20cf40c68afc80e31a1434083cf0046019c02485b52d6a02ac55c400f800e2114007800903d600b600386a70bc600b2034c0012036001a007c1ed001e016415e82c102ae01c2025c04901564052007c001001a07b400380690176012c1a184f52e060284018800e8097001c42280010096003400380692d0e00f400b80672b1600040338009001a4e8c039852f01f227fc6d08471034a4c7c1ff404b8002012c034c00700d217740478845005b00f400b80670b6e01d4b5a83870059023e00381ed06860cf427a97030142) (ReplayFast.packedGroup 5 0xe8c36c863324264304005807d002204ec00d807309120774274802a80230004001800b00fa001c0ce83a32182484c002829714f5003e000857f000e000c36d8bbf033a033c00a8297074618a486786d90cca0044007806717b62c1c5a9902121b61734205805d01290046001846a801f000c00a8629052e2f02005c0030012004406340058002043c44f804722ed000e0008005001e07f4001800b006a02143a09131002e00749f68370803b005c001800f03fa00140058035010a1d048329131000e0cdc1a586b509fe080ca7a957705da04241b240178006003c0fe800b006a02143a09065002e55f497d84390085005e0008003001e07f40058035010a1d0489893ed0665002e0018007001e0d2c00580170002013c1c3862714f5005e0008003000e0014007834b0012002c1ba8dc3070e13fc53b842314f1000e00080050006002400e8007002e1b5433794cd21a500760008007000a005c36a866f0006047c08894cd1d09005e0ce83a3000d003e0008005000e003c33880168033001c86c83b7048d003e001801926f6001c00f800f003a4362007c001000a00bc0ce800b001e001a00fc001000a00bc0ce800b000e003c0008021000a00cc001801926f601a4003802901761a841818a93076e1bc49bd83b7035e007c01182e5236d008e23180bd03f100860008033033a000c00c81af039a4dec0058007000a00a41d1823106ce019c041849526e2007c8db82e500da118c1eb873703c21dfc024838700a5007e0d781bf10b5007624a93708033000400280070cda005e36a86a30d4a14ba005c001000a01a400380290176000c19e8341033a00cc005852126f606bc44880a080170004019819d000e0d0419e800500d200a405d800309ea0b7c29081ae800b000400280f30046001c19e83430006087c36493450016150ca0f80170712102c0358105085610b42828417140d005e00080070bba4d14079802305020674297838b00c610ac2828501016a0064547400b800e001419e8003043e2abc9bd8040800b000c10f80070d9e1b24002894b0a8606742f385bf0016308c192806701060084ad6400b879e0072002c0050006087c003819d0066005c00f800b0d0240fc40390d500c6204c8b9825902f60282005c001000e11c4005807500661ad4033896309da022c0bc8d8d070e346c801881305e63fe200fc003043e4d7400bc003043e00140058075033a001c367806f086e14bc0ae8b990b7e019c00b801f0896408405087fd027a0114043401f91ae000a00bc0070006067421b805f11ad002e019819d000e1a0c86c82470106017c8ba8813086d00160008003043e))) (q (ReplayFast.packedGroup 4 0x419400580070d6a53ca002c0130022000c00580051e7204740d3827a800b00040088007000606741d186d90cca433c14b8bbf001e005400290d900ce0c92002c001000e000c36d819d0746433c005803500fa41540fe822501021d0489880010006002c03e8007033a0e8c8609213000a13e40ba400f8002004c001800b001e01f47d9813309f2454c13d40158002002c0098011000e000c0ce83a30db21994867829700760f6486c85b7178e0bcc0e68fb70c5e08140969676802700040088003000e1b6c14b804900ea0d1402e81ad07b200648318308802300040018297001612ec1e08011004a010a008c001002612ec005800307820054008847504190056000800b000612ec1e08013000e067436d83a30db2199414b807d0c4200542058849027629f451e870109962a0200ac0010016000c25d83c1001a3f247db814d2709004e00084bb000e000c0ce86db07461b643328297001601f435a8051002a188427f83c11b1a11c4205852f126a1784009802702ee04ea00bd351001500560058051002a4144a2340158002001c001819d0db60e8c36c86652182433c14b800f001617245ed8ba717be50743c387e5270214b2008c0010006001c0ce86db0746484c8608297001601f40028011109204ec53d40118002001c00186db033a) (q (ReplayFast.packedGroup 1 0x2c03e800700061b6c0ce829707464304008800500a2005c3a18795001e3ce4091820506520bac0328497027a11c429794f71a61003e00280170e82) (ReplayFast.packedGroup 0 0x3001200346c5800100063d8c00193811e9d000e001846b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34924 : (runProg 6 (evenMask 217) (s34924,get4 s34924 0) p34924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h21 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u12 := (R u44 (R u16 (R u4 Z583 4) 16) 44)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,Z7837,(R u1 Z3 1)⟩,⟨Z1107,(R (R Z5018 u12 12) u36 36),Z1107,Z1107⟩,⟨(R u37 Z1970 37),(R Z5780 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2843,Z7090,Z2843,Z2843⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4260,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5147,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),Z6129,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7322 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z643,Z4526,Z643,Z643⟩,⟨Z1501,Z5364,Z1501,Z1501⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6558,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3269,Z7520,Z3269,Z3269⟩⟩,⟨⟨(R Z878 u85 85),(R Z4714 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1621,(R Z5505 u120 120),Z1621,Z1621⟩,⟨Z2648,(R (R Z6965 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3563,Z7650,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R Z5048 u12 12),Z1140,Z1140⟩,⟨(R u104 (R u72 Z2046 72) 104),Z5850,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2868,Z7109,Z2868,Z2868⟩⟩,⟨⟨Z352,Z4320,Z352,Z352⟩,⟨Z1351,Z5193,Z1351,Z1351⟩,⟨Z2359,(R Z6168 u128 128),Z2359,Z2359⟩,⟨(R u121 Z3132 121),Z7344,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z687 16),(R Z4566 u36 36),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1517,Z5390,Z1517,Z1517⟩,⟨Z2554,Z6666,Z2554,Z2554⟩,⟨Z3288,(R (R Z7567 u21 21) u85 85),Z3288,Z3288⟩⟩,⟨⟨Z922,(R Z4914 u12 12),Z922,Z922⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5591,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2681,Z6988,Z2681,Z2681⟩,⟨Z3620,Z7685,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4102 u12 12),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1195 u85 85),Z5074,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u74 Z2152 74),Z6046,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2937 121),Z7133,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4364,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1390 91),(R Z5225 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,(R Z6398 u128 128),Z2392,Z2392⟩,⟨Z3178,Z7383,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z728 16),Z4616,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1541,Z5416,Z1541,Z1541⟩,⟨Z2579,Z6892,Z2579,Z2579⟩,⟨Z3376,(R (R (R Z7587 u21 21) u85 85) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u91 Z967 91),(R Z4945 u12 12),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1787 u36 36),(R (R Z5713 u36 36) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2734 101),Z7023,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3726,(R Z7740 u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4176 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1222 u8 8),Z5104,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2222,Z6086,Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z7164,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4448,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1426 91),Z5314,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2429,Z6456,Z2429,Z2429⟩,⟨Z3211,(R (R Z7491 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z774 u80 80),Z4674,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1565 27),Z5456,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2600,(R Z6931 u128 128),Z2600,Z2600⟩,⟨Z3471,(R (R Z7621 u21 21) u85 85),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z1009 4),(R Z4965 u12 12),(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R u37 Z1882 37),(R Z5748 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2788,Z7056,Z2788,Z2788⟩,⟨Z3775,Z7782,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R Z7841 u128 128),(R u1 Z10 1)⟩,⟨Z1111,(R Z5022 u12 12),Z1111,Z1111⟩,⟨(R u37 Z1974 37),(R (R Z5785 u36 36) u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2852,(R Z7094 u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z285 72),Z4286,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5171,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z6135,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,(R (R Z7328 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z668,Z4536,Z668,Z668⟩,⟨Z1505,Z5370,Z1505,Z1505⟩,⟨(R u121 Z2516 121),(R Z6568 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3273,Z7528,Z3273,Z3273⟩⟩,⟨⟨Z896,Z4722,Z896,Z896⟩,⟨Z1628,Z5534,Z1628,Z1628⟩,⟨Z2654,(R (R Z6969 u21 21) u85 85),Z2654,Z2654⟩,⟨Z3570,Z7656,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u85 85),(R Z5054 u12 12),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2093 121),Z5854,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2877,Z7115,Z2877,Z2877⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),(R Z4332 u36 36),(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R u27 Z1377 27),(R Z5198 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,Z6274,Z2367,Z2367⟩,⟨(R u121 Z3142 121),Z7351,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4575 u36 36) u120 120),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1524,Z5400,Z1524,Z1524⟩,⟨Z2562,Z6674,Z2562,Z2562⟩,⟨Z3331,(R (R Z7573 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z927,(R Z4925 u12 12),Z927,Z927⟩,⟨(R (R Z1733 u36 36) u38 38),Z5606,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2688,Z6996,Z2688,Z2688⟩,⟨Z3637,Z7695,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4116 u12 12),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1199,Z5082,Z1199,Z1199⟩,⟨(R u74 Z2163 74),Z6053,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2941 121),Z7139,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4398,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1394,Z5234,Z1394,Z1394⟩,⟨Z2409,(R (R Z6406 u21 21) u85 85),Z2409,Z2409⟩,⟨Z3193,(R Z7387 u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u16 Z734 16),Z4640,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1545,Z5424,Z1545,Z1545⟩,⟨Z2583,(R Z6900 u128 128),Z2583,Z2583⟩,⟨Z3384,(R (R Z7593 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z980 91),(R Z4949 u12 12),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,Z5718,Z1811,Z1811⟩,⟨Z2753,Z7027,Z2753,Z2753⟩,⟨Z3742,Z7757,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z4194,(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨(R Z1227 u8 8),(R Z5117 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2235 44),Z6094,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2975 121),(R Z7169 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4468,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),Z5320,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2433,Z6472,Z2433,Z2433⟩,⟨Z3251,(R (R Z7497 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z787 16),Z4682,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1584 91),Z5462,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2623,Z6949,Z2623,Z2623⟩,⟨Z3483,(R (R Z7625 u21 21) u85 85),Z3483,Z3483⟩⟩,⟨⟨Z1026,(R Z4990 u12 12),Z1026,Z1026⟩,⟨(R u101 Z1894 101),Z5752,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7062,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3784,(R Z7786 u128 128),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R Z7848 u128 128),(R u1 Z18 1)⟩,⟨Z1115,(R Z5037 u12 12),Z1115,Z1115⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5819 u120 120),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R Z2856 u120 120),(R (R Z7098 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4296,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1329,(R Z5179 u120 120),Z1329,Z1329⟩,⟨Z2329,Z6152,Z2329,Z2329⟩,⟨(R (R Z3099 u108 108) u128 128),Z7333,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u16 Z673 16),Z4544,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1509,(R Z5376 u36 36),Z1509,Z1509⟩,⟨(R u121 Z2529 121),Z6592,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3277,Z7534,Z3277,Z3277⟩⟩,⟨⟨Z906,Z4732,Z906,Z906⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5550 u36 36),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2662,Z6976,Z2662,Z2662⟩,⟨Z3589,Z7674,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4078 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,Z5062,Z1155,Z1155⟩,⟨Z2112,(R Z5864 u120 120),Z2112,Z2112⟩,⟨(R u57 Z2929 57),Z7122,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4346,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1381 91),Z5205,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2376 u102 102),(R (R Z6350 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3150 121),Z7358,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z707,(R Z4584 u36 36),Z707,Z707⟩,⟨Z1531,(R Z5404 u120 120),Z1531,Z1531⟩,⟨Z2567,(R Z6686 u128 128),Z2567,Z2567⟩,⟨Z3352,(R (R (R Z7577 u21 21) u85 85) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z932,(R Z4929 u12 12),Z932,Z932⟩,⟨Z1752,(R Z5648 u120 120),Z1752,Z1752⟩,⟨(R Z2695 u120 120),(R Z7000 u128 128),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3644,Z7718,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4140,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1203,Z5089,Z1203,Z1203⟩,⟨Z2207,Z6062,Z2207,Z2207⟩,⟨(R u121 Z2945 121),Z7143,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z502 74),Z4412,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u27 Z1399 27),(R Z5270 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,(R (R Z6428 u21 21) u85 85),Z2415,Z2415⟩,⟨Z3203,(R Z7391 u128 128),Z3203,Z3203⟩⟩,⟨⟨Z764,(R Z4658 u120 120),Z764,Z764⟩,⟨Z1549,(R Z5433 u36 36),Z1549,Z1549⟩,⟨Z2587,Z6921,Z2587,Z2587⟩,⟨Z3390,(R (R Z7599 u21 21) u85 85),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z995 4),(R Z4955 u12 12),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1815,Z5732,Z1815,Z1815⟩,⟨Z2771,Z7031,Z2771,Z2771⟩,⟨Z3747,Z7761,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4218,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1232,(R Z5128 u36 36),Z1232,Z1232⟩,⟨Z2276,Z6106,Z2276,Z2276⟩,⟨(R u121 Z2979 121),Z7310,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4500 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1476,Z5324,Z1476,Z1476⟩,⟨Z2438,Z6494,Z2438,Z2438⟩,⟨(R Z3259 u128 128),Z7502,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4690,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1591 91),(R Z5472 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2636,Z6955,Z2636,Z2636⟩,⟨Z3496,(R (R Z7630 u21 21) u85 85),Z3496,Z3496⟩⟩,⟨⟨(R Z1036 u68 68),(R Z5005 u12 12),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1898 101),(R Z5771 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2811,Z7066,Z2811,Z2811⟩,⟨Z3810,Z7792,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1136,(R Z5042 u12 12),Z1136,Z1136⟩,⟨(R u101 Z1998 101),Z5844,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2861,(R (R Z7104 u21 21) u85 85),Z2861,Z2861⟩⟩,⟨⟨(R u72 Z331 72),Z4308,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u74 Z1345 74),(R Z5189 u120 120),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2354 u38 38),Z6164,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7339,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z680,(R Z4554 u36 36),Z680,Z680⟩,⟨Z1513,(R Z5381 u36 36),Z1513,Z1513⟩,⟨Z2542,Z6658,Z2542,Z2542⟩,⟨Z3281,Z7555,Z3281,Z3281⟩⟩,⟨⟨Z916,(R Z4907 u12 12),Z916,Z916⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5571,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2673 u36 36),Z6980,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3614,Z7679,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4090 u12 12),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1181,(R Z5069 u120 120),Z1181,Z1181⟩,⟨(R u44 Z2128 44),Z5872,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2933 121),Z7126,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4356 u120 120),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1385 91),Z5215,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2381 u102 102),Z6366,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3172,Z7365,Z3172,Z3172⟩⟩,⟨⟨Z717,Z4596,Z717,Z717⟩,⟨Z1537,(R Z5412 u120 120),Z1537,Z1537⟩,⟨Z2573,Z6885,Z2573,Z2573⟩,⟨Z3359,(R (R Z7583 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u27 Z941 27),(R Z4937 u12 12),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1760 u102 102),(R Z5670 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2700,Z7006,Z2700,Z2700⟩,⟨Z3651,Z7724,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4152 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1212,Z5095,Z1212,Z1212⟩,⟨(R Z2217 u108 108),Z6078,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2949 57),Z7160,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4430 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1422 91),Z5292,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2420,(R (R Z6434 u21 21) u85 85),Z2420,Z2420⟩,⟨(R Z3207 u128 128),Z7395,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z770,Z4664,Z770,Z770⟩,⟨(R u27 Z1554 27),Z5447,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2591,Z6927,Z2591,Z2591⟩,⟨Z3454,(R (R (R Z7604 u21 21) u85 85) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u4 Z1003 4),(R Z4959 u12 12),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u104 Z1850 104),Z5737,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2778 u38 38),(R Z7035 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3753,(R Z7765 u128 128),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4242,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u72 Z1239 72),Z5141,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u37 Z2285 37),(R (R Z6118 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7317,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4514 u36 36),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1496,(R Z5336 u120 120),Z1496,Z1496⟩,⟨(R u16 Z2445 16),Z6546,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3265,Z7509,Z3265,Z3265⟩⟩,⟨⟨(R u1 Z840 1),Z4704,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1598 91),Z5491,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2644,(R (R Z6959 u21 21) u85 85),Z2644,Z2644⟩,⟨Z3545,Z7643,Z3545,Z3545⟩⟩,⟨⟨(R Z1040 u68 68),(R Z5011 u12 12),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1903 101),(R (R Z5775 u36 36) u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2827,Z7084,Z2827,Z2827⟩,⟨Z3816,Z7833,Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,Z7838,(R u1 Z5 1)⟩,⟨Z1108,(R (R Z5019 u12 12) u36 36),Z1108,Z1108⟩,⟨(R u37 Z1971 37),(R Z5782 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2845,Z7091,Z2845,Z2845⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4272,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5155 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2311 101),Z6130,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7323 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z647,Z4528,Z647,Z647⟩,⟨Z1502,Z5365,Z1502,Z1502⟩,⟨(R u104 Z2463 104),Z6560,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3270,Z7522,Z3270,Z3270⟩⟩,⟨⟨Z883,(R Z4716 u120 120),Z883,Z883⟩,⟨(R u16 Z1622 16),Z5507,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2649,(R (R Z6966 u21 21) u85 85),Z2649,Z2649⟩,⟨Z3564,(R Z7651 u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1141,(R (R Z5051 u12 12) u120 120),Z1141,Z1141⟩,⟨(R u104 (R u72 Z2055 72) 104),Z5851,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2870,Z7112,Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4322,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1355,Z5194,Z1355,Z1355⟩,⟨Z2361,Z6250,Z2361,Z2361⟩,⟨(R u121 Z3136 121),Z7347,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z691,(R Z4568 u36 36),Z691,Z691⟩,⟨Z1518,Z5394,Z1518,Z1518⟩,⟨Z2557,Z6668,Z2557,Z2557⟩,⟨Z3317,(R (R Z7568 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z923,(R (R Z4917 u12 12) u120 120),Z923,Z923⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5596,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2682,Z6990,Z2682,Z2682⟩,⟨Z3632,Z7688,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4106 u12 12) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1196 u85 85),Z5077,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2160,Z6048,Z2160,Z2160⟩,⟨(R u121 Z2938 121),Z7134,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4368,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1391 91),Z5228,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,(R Z6400 u128 128),Z2401,Z2401⟩,⟨Z3179,Z7384,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z729 16),Z4624,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1542,Z5417,Z1542,Z1542⟩,⟨Z2580,Z6896,Z2580,Z2580⟩,⟨Z3378,(R (R Z7588 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨(R u91 Z970 91),(R Z4946 u12 12),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1788 u36 36),(R Z5714 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2738 101),Z7024,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3727,Z7754,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4180,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1224 u8 8),(R Z5111 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2224 44),Z6088,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2956 57),(R Z7166 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z512,(R Z4456 u120 120),Z512,Z512⟩,⟨(R u91 Z1427 91),Z5316,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2430,Z6457,Z2430,Z2430⟩,⟨Z3219,(R (R Z7492 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨(R Z775 u80 80),Z4676,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1566 27),Z5457,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2616,(R (R Z6946 u21 21) u85 85),Z2616,Z2616⟩,⟨Z3472,(R (R (R Z7622 u21 21) u85 85) u128 128),Z3472,Z3472⟩⟩,⟨⟨Z1011,(R Z4972 u12 12),Z1011,Z1011⟩,⟨(R u37 Z1883 37),(R Z5749 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2797,Z7057,Z2797,Z2797⟩,⟨Z3776,Z7783,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,Z7843,(R u1 Z11 1)⟩,⟨Z1112,(R Z5026 u12 12),Z1112,Z1112⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5786 u36 36),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2853 u120 120),(R (R Z7095 u21 21) u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u72 Z287 72),Z4288,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5174 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z6136,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u44 Z3069 44),(R (R Z7329 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z669,(R Z4538 u120 120),Z669,Z669⟩,⟨Z1506,Z5371,Z1506,Z1506⟩,⟨(R u121 Z2519 121),Z6580,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3274,Z7529,Z3274,Z3274⟩⟩,⟨⟨Z898,Z4724,Z898,Z898⟩,⟨Z1634,Z5535,Z1634,Z1634⟩,⟨Z2656,(R (R (R Z6970 u21 21) u85 85) u128 128),Z2656,Z2656⟩,⟨Z3572,Z7657,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1145 u85 85),Z5057,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2096 121),(R Z5857 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2882 u40 40),Z7116,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z406,Z4334,Z406,Z406⟩,⟨(R u91 Z1378 91),Z5201,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,Z6278,Z2368,Z2368⟩,⟨(R u121 Z3143 121),Z7353,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4576 u36 36) u120 120),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1528,Z5401,Z1528,Z1528⟩,⟨Z2563,Z6676,Z2563,Z2563⟩,⟨Z3339,(R (R Z7574 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z929,(R Z4926 u12 12),Z929,Z929⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5615 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2689,Z6997,Z2689,Z2689⟩,⟨Z3639,(R Z7696 u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4124,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1200 u85 85),(R Z5084 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2164 u108 108),Z6055,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2942 121),Z7140,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4400,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1395 27),(R Z5258 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2411,(R (R Z6410 u21 21) u85 85),Z2411,Z2411⟩,⟨Z3194,Z7388,Z3194,Z3194⟩⟩,⟨⟨Z739,Z4644,Z739,Z739⟩,⟨Z1546,(R Z5427 u120 120),Z1546,Z1546⟩,⟨Z2584,Z6918,Z2584,Z2584⟩,⟨Z3385,(R (R Z7594 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z982 91),(R Z4951 u12 12),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1812,(R Z5721 u120 120),Z1812,Z1812⟩,⟨Z2764,Z7028,Z2764,Z2764⟩,⟨Z3743,(R Z7758 u128 128),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z165 4) u12 12) u36 36),Z4202,(R (R (R u4 Z165 4) u12 12) u36 36),(R (R (R u4 Z165 4) u12 12) u36 36)⟩,⟨Z1228,Z5120,Z1228,Z1228⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),Z6096,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,⟨(R u121 Z2976 121),(R Z7171 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4472,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1447,Z5321,Z1447,Z1447⟩,⟨Z2434,Z6476,Z2434,Z2434⟩,⟨Z3252,(R (R Z7498 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u16 Z793 16),Z4684,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1585 91),Z5463,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2626,Z6950,Z2626,Z2626⟩,⟨Z3489,(R (R (R Z7626 u21 21) u85 85) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z1028,(R Z4991 u12 12),Z1028,Z1028⟩,⟨(R u101 Z1895 101),(R Z5760 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2804 u102 102),Z7063,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3786,Z7788,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R Z7850 u128 128),(R u65 Z19 65)⟩,⟨Z1132,(R (R Z5038 u12 12) u120 120),Z1132,Z1132⟩,⟨(R u101 Z1995 101),(R Z5839 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2857 u120 120),(R (R Z7101 u21 21) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4300 u120 120),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1330 u10 10),Z5180,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2350 u38 38),Z6154,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3100 u128 128),Z7334,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u16 Z674 16),Z4546,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1510,(R Z5377 u36 36),Z1510,Z1510⟩,⟨(R u121 Z2532 121),(R Z6598 u128 128),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3278,(R Z7538 u128 128),Z3278,Z3278⟩⟩,⟨⟨Z910,(R Z4904 u12 12),Z910,Z910⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5568 u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2665,Z6977,Z2665,Z2665⟩,⟨Z3591,Z7675,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,(R Z4080 u12 12),Z35,Z35⟩,⟨Z1157,(R Z5063 u36 36),Z1157,Z1157⟩,⟨Z2117,(R Z5869 u120 120),Z2117,Z2117⟩,⟨(R u121 Z2930 121),Z7123,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4348,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1382 91),Z5208,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2377 u102 102),(R (R Z6352 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3155,Z7359,Z3155,Z3155⟩⟩,⟨⟨(R u74 Z714 74),(R Z4586 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1533,Z5405,Z1533,Z1533⟩,⟨Z2568,(R Z6698 u128 128),Z2568,Z2568⟩,⟨Z3353,(R (R Z7578 u21 21) u85 85),Z3353,Z3353⟩⟩,⟨⟨Z933,(R Z4930 u12 12),Z933,Z933⟩,⟨Z1753,(R Z5653 u36 36),Z1753,Z1753⟩,⟨(R Z2696 u120 120),Z7003,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3645,Z7719,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4142,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1206,Z5090,Z1206,Z1206⟩,⟨Z2209,Z6064,Z2209,Z2209⟩,⟨Z2946,(R Z7144 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z503 74),Z4416,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u27 Z1401 27),(R Z5271 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2416,(R (R Z6429 u21 21) u85 85),Z2416,Z2416⟩,⟨Z3204,Z7392,Z3204,Z3204⟩⟩,⟨⟨Z765,(R Z4659 u120 120),Z765,Z765⟩,⟨Z1550,Z5441,Z1550,Z1550⟩,⟨Z2588,Z6922,Z2588,Z2588⟩,⟨Z3441,(R (R Z7600 u21 21) u85 85),Z3441,Z3441⟩⟩,⟨⟨(R u4 Z999 4),(R (R Z4956 u12 12) u36 36),(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1817,(R Z5734 u120 120),Z1817,Z1817⟩,⟨(R Z2774 u38 38),Z7032,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3749,(R Z7762 u128 128),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4226,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u72 Z1233 72),Z5131,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u37 Z2278 37),Z6114,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),Z7311,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4504,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1483,Z5325,Z1483,Z1483⟩,⟨(R u16 Z2439 16),Z6510,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R Z3260 u128 128),Z7503,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z4692,(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u91 Z1592 91),Z5481,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z6956,Z2639,Z2639⟩,⟨Z3508,(R (R (R Z7631 u21 21) u85 85) u128 128),Z3508,Z3508⟩⟩,⟨⟨Z1037,(R (R Z5008 u12 12) u120 120),Z1037,Z1037⟩,⟨(R u101 Z1899 101),(R Z5772 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2813,(R Z7067 u128 128),Z2813,Z2813⟩,⟨Z3811,(R Z7793 u128 128),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1137,(R (R Z5043 u12 12) u120 120),Z1137,Z1137⟩,⟨(R u101 Z1999 101),(R Z5847 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2863,(R (R Z7105 u21 21) u85 85),Z2863,Z2863⟩⟩,⟨⟨(R u72 Z332 72),Z4312,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u74 Z1347 74),Z5190,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2355 u38 38),(R Z6165 u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3106 57),Z7340,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z681,(R Z4558 u36 36),Z681,Z681⟩,⟨Z1514,Z5382,Z1514,Z1514⟩,⟨Z2547,Z6660,Z2547,Z2547⟩,⟨Z3282,Z7564,Z3282,Z3282⟩⟩,⟨⟨Z918,(R Z4909 u12 12),Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5582 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2675,Z6982,Z2675,Z2675⟩,⟨Z3615,Z7680,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4094 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1183,Z5070,Z1183,Z1183⟩,⟨(R u44 Z2129 44),Z6030,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2934 121),Z7128,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4358,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1387 91),(R Z5218 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,Z6378,Z2382,Z2382⟩,⟨Z3173,Z7367,Z3173,Z3173⟩⟩,⟨⟨(R Z721 u80 80),Z4598,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1538,(R Z5413 u120 120),Z1538,Z1538⟩,⟨Z2574,(R (R Z6888 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3372,(R (R Z7584 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4942 u12 12) u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1761 u102 102),(R Z5671 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 Z2703 37),Z7007,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3661,Z7736,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4166,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1214,(R Z5098 u120 120),Z1214,Z1214⟩,⟨(R Z2219 u108 108),Z6080,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2950 57),Z7161,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4432 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1423 91),(R Z5294 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2421,(R (R Z6440 u21 21) u85 85),Z2421,Z2421⟩,⟨(R Z3208 u128 128),(R Z7397 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4666,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1558 27),Z5451,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2592,Z6928,Z2592,Z2592⟩,⟨Z3463,(R (R Z7618 u21 21) u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u4 Z1005 4),(R Z4960 u12 12),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u104 Z1856 104),(R Z5739 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2779 u38 38),(R Z7036 u128 128),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3754,Z7766,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4244,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1241 72),(R Z5144 u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z2291 37),(R (R Z6119 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7319 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z618,(R Z4516 u36 36),Z618,Z618⟩,⟨(R Z1498 u85 85),Z5341,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2447 44),Z6550,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3266,Z7510,Z3266,Z3266⟩⟩,⟨⟨(R Z852 u21 21),Z4708,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1606,Z5493,Z1606,Z1606⟩,⟨Z2645,(R (R Z6960 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3546,Z7647,Z3546,Z3546⟩⟩,⟨⟨(R Z1041 u68 68),(R (R Z5012 u12 12) u36 36),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5776 u36 36),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2828,Z7085,Z2828,Z2828⟩,⟨Z3817,Z7834,Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7839 u128 128),(R u1 Z7 1)⟩,⟨Z1109,(R (R Z5020 u12 12) u36 36),Z1109,Z1109⟩,⟨(R u37 Z1972 37),(R (R Z5783 u36 36) u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2847,Z7092,Z2847,Z2847⟩⟩,⟨⟨(R Z272 u38 38),(R Z4276 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5156 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2313 101),Z6131,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7326 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z665,Z4530,Z665,Z665⟩,⟨Z1503,Z5366,Z1503,Z1503⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6564,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3271,Z7525,Z3271,Z3271⟩⟩,⟨⟨Z887,(R Z4718 u120 120),Z887,Z887⟩,⟨(R u16 Z1623 16),(R Z5532 u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2651,(R (R Z6967 u21 21) u85 85),Z2651,Z2651⟩,⟨Z3566,Z7654,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u85 85),(R (R Z5052 u12 12) u120 120),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z5852,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨Z2872,Z7113,Z2872,Z2872⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4324,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u27 Z1364 27),Z5195,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2362,Z6254,Z2362,Z2362⟩,⟨(R u121 Z3137 121),Z7349,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4570 u36 36),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1519,Z5397,Z1519,Z1519⟩,⟨Z2559,(R Z6670 u128 128),Z2559,Z2559⟩,⟨Z3322,(R (R Z7569 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z924,(R Z4922 u12 12),Z924,Z924⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5601,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2683,Z6992,Z2683,Z2683⟩,⟨Z3633,Z7691,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4110 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1197 u85 85),(R Z5078 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u74 Z2161 74),(R (R Z6050 u21 21) u85 85),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2939 121),Z7135,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4380,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1392 91),(R Z5231 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2404,(R (R Z6402 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3181,Z7385,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z732 16),Z4626,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1543,Z5420,Z1543,Z1543⟩,⟨Z2581,Z6897,Z2581,Z2581⟩,⟨Z3380,(R (R Z7591 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u91 Z971 91),(R Z4947 u12 12),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1799,(R Z5715 u36 36),Z1799,Z1799⟩,⟨(R u101 Z2740 101),Z7025,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3729,Z7755,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u8 8) u12 12),Z4182,(R (R (R u4 Z162 4) u8 8) u12 12),(R (R (R u4 Z162 4) u8 8) u12 12)⟩,⟨(R Z1225 u8 8),Z5115,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2226 44),Z6090,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2973 121),Z7167,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4460,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1428 91),(R Z5317 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2431,Z6459,Z2431,Z2431⟩,⟨Z3233,(R (R Z7495 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z780 16),(R Z4678 u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1571 27),(R Z5460 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2618,Z6947,Z2618,Z2618⟩,⟨Z3473,(R (R Z7623 u21 21) u85 85),Z3473,Z3473⟩⟩,⟨⟨Z1019,(R Z4980 u12 12),Z1019,Z1019⟩,⟨(R u37 Z1885 37),Z5750,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7058,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3780,Z7784,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R Z7845 u128 128),(R u1 Z16 1)⟩,⟨Z1113,(R Z5029 u12 12),Z1113,Z1113⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5787 u36 36),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2854 u120 120),(R (R Z7096 u21 21) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4290,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5175,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z6146,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3074,(R (R Z7330 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨Z670,(R Z4540 u120 120),Z670,Z670⟩,⟨Z1507,Z5372,Z1507,Z1507⟩,⟨(R u121 Z2523 121),Z6586,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3275,(R Z7530 u128 128),Z3275,Z3275⟩⟩,⟨⟨Z901,Z4726,Z901,Z901⟩,⟨(R Z1653 u80 80),(R (R Z5547 u36 36) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2658,Z6972,Z2658,Z2658⟩,⟨Z3574,Z7658,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3935 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1146 u85 85),Z5058,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5858 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2915 57),Z7118,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4342,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1379 91),Z5202,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,Z6282,Z2371,Z2371⟩,⟨(R u121 Z3144 121),Z7356,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z705,(R Z4578 u36 36),Z705,Z705⟩,⟨Z1529,Z5402,Z1529,Z1529⟩,⟨Z2564,Z6678,Z2564,Z2564⟩,⟨Z3341,(R (R Z7575 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z930,(R (R Z4927 u12 12) u36 36),Z930,Z930⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5616 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2693,Z6998,Z2693,Z2693⟩,⟨Z3641,Z7701,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z4128,Z88,Z88⟩,⟨Z1201,Z5085,Z1201,Z1201⟩,⟨Z2170,Z6056,Z2170,Z2170⟩,⟨(R u121 Z2943 121),Z7141,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4404,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1396 27),Z5261,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2412,(R (R Z6412 u21 21) u85 85),Z2412,Z2412⟩,⟨Z3201,Z7389,Z3201,Z3201⟩⟩,⟨⟨Z750,Z4650,Z750,Z750⟩,⟨Z1547,Z5431,Z1547,Z1547⟩,⟨Z2585,(R (R Z6919 u21 21) u85 85),Z2585,Z2585⟩,⟨Z3386,(R (R Z7595 u21 21) u85 85),Z3386,Z3386⟩⟩,⟨⟨Z989,(R Z4953 u12 12),Z989,Z989⟩,⟨Z1813,Z5725,Z1813,Z1813⟩,⟨Z2766,Z7029,Z2766,Z2766⟩,⟨Z3745,Z7759,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36),Z4206,(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36),(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36)⟩,⟨Z1229,Z5125,Z1229,Z1229⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),(R Z6098 u128 128),(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,⟨(R u121 Z2977 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4488,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1469 u21 21),Z5322,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2435,Z6480,Z2435,Z2435⟩,⟨Z3257,(R (R Z7499 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z4686,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u91 Z1586 91),(R (R Z5469 u36 36) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2630,Z6953,Z2630,Z2630⟩,⟨Z3491,(R (R Z7627 u21 21) u85 85),Z3491,Z3491⟩⟩,⟨⟨Z1030,(R Z4995 u12 12),Z1030,Z1030⟩,⟨(R u101 Z1896 101),(R (R Z5764 u36 36) u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7064,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3789,Z7789,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R Z7852 u128 128),(R u65 Z20 65)⟩,⟨Z1133,(R Z5039 u12 12),Z1133,Z1133⟩,⟨(R u101 Z1996 101),Z5840,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,(R (R Z7102 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z323 u8 8),Z4302,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1331 u10 10),(R Z5187 u120 120),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2351 u38 38),Z6156,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7337,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u16 Z675 16),Z4548,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1511,(R (R Z5378 u36 36) u120 120),Z1511,Z1511⟩,⟨Z2537,(R Z6600 u128 128),Z2537,Z2537⟩,⟨Z3279,Z7552,Z3279,Z3279⟩⟩,⟨⟨Z913,(R Z4905 u12 12),Z913,Z913⟩,⟨(R (R Z1657 u80 80) u128 128),Z5569,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2668 u36 36),Z6978,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3603,Z7676,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4082 u12 12) u36 36),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1158,Z5065,Z1158,Z1158⟩,⟨(R u44 Z2118 44),(R Z5870 u120 120),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2931 121),Z7124,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4352,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1383 91),Z5211,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2379 u102 102),Z6362,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3158,Z7360,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z715 74),(R Z4588 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1534,(R Z5408 u120 120),Z1534,Z1534⟩,⟨Z2570,(R Z6700 u128 128),Z2570,Z2570⟩,⟨Z3355,(R (R Z7579 u21 21) u85 85),Z3355,Z3355⟩⟩,⟨⟨Z934,(R Z4934 u12 12),Z934,Z934⟩,⟨Z1754,Z5656,Z1754,Z1754⟩,⟨(R Z2698 u120 120),Z7004,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3647,Z7720,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4148,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1208,Z5091,Z1208,Z1208⟩,⟨Z2211,Z6066,Z2211,Z2211⟩,⟨(R u57 Z2947 57),Z7158,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4420,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1403 27),(R Z5272 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2417,(R (R Z6431 u21 21) u85 85),Z2417,Z2417⟩,⟨(R Z3205 u128 128),Z7393,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z766,(R Z4660 u120 120),Z766,Z766⟩,⟨Z1551,Z5443,Z1551,Z1551⟩,⟨Z2589,Z6923,Z2589,Z2589⟩,⟨Z3443,(R (R Z7601 u21 21) u85 85),Z3443,Z3443⟩⟩,⟨⟨(R u4 Z1001 4),(R Z4957 u12 12),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u104 Z1845 104),Z5735,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2776 u38 38),(R Z7033 u128 128),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3750,Z7763,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4234,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u72 Z1235 72),Z5136,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u37 Z2281 37),Z6116,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2981 121),Z7314,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4506,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1494 u85 85),(R Z5330 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2441 44),Z6534,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3262 u128 128),Z7506,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z4696 u120 120),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u91 Z1596 91),Z5487,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2641,Z6957,Z2641,Z2641⟩,⟨Z3512,(R (R (R Z7632 u21 21) u85 85) u128 128),Z3512,Z3512⟩⟩,⟨⟨(R Z1038 u68 68),(R Z5009 u12 12),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1901 101),(R Z5773 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2815,(R (R Z7082 u21 21) u85 85),Z2815,Z2815⟩,⟨Z3813,Z7794,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,(R Z5044 u12 12),Z1138,Z1138⟩,⟨(R u101 Z2000 101),(R Z5848 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2864,(R (R (R Z7106 u21 21) u85 85) u128 128),Z2864,Z2864⟩⟩,⟨⟨(R u72 Z334 72),Z4316,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u74 Z1349 74),Z5191,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2356,(R Z6166 u128 128),Z2356,Z2356⟩,⟨(R u57 Z3112 57),Z7341,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4560 u36 36),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1515,Z5383,Z1515,Z1515⟩,⟨Z2548,Z6662,Z2548,Z2548⟩,⟨Z3283,(R Z7565 u128 128),Z3283,Z3283⟩⟩,⟨⟨Z920,(R Z4910 u12 12),Z920,Z920⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5587,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2676,Z6983,Z2676,Z2676⟩,⟨Z3616,Z7682,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4096 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1184,Z5072,Z1184,Z1184⟩,⟨Z2148,Z6038,Z2148,Z2148⟩,⟨(R u121 Z2935 121),Z7131,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4360,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1388 91),Z5221,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,Z6380,Z2388,Z2388⟩,⟨Z3174,Z7368,Z3174,Z3174⟩⟩,⟨⟨Z724,(R Z4608 u120 120),Z724,Z724⟩,⟨Z1539,(R Z5414 u120 120),Z1539,Z1539⟩,⟨Z2577,Z6890,Z2577,Z2577⟩,⟨Z3373,(R (R Z7585 u21 21) u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u27 Z954 27),(R Z4943 u12 12),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1763 u102 102),(R Z5709 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 Z2729 101),(R Z7008 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3663,Z7738,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4168,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1216,Z5099,Z1216,Z1216⟩,⟨(R Z2220 u108 108),Z6082,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2952 57),(R Z7162 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4444,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1424 91),Z5295,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2424,(R (R (R Z6448 u21 21) u85 85) u128 128),Z2424,Z2424⟩,⟨Z3209,(R (R Z7489 u21 21) u85 85),Z3209,Z3209⟩⟩,⟨⟨(R Z772 u80 80),Z4668,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1559 27),Z5452,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2593,Z6929,Z2593,Z2593⟩,⟨Z3469,(R (R Z7619 u21 21) u85 85),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z1006 4),(R (R Z4962 u12 12) u120 120),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5743 u120 120),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2784,Z7054,Z2784,Z2784⟩,⟨Z3756,(R Z7767 u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z247,Z4254,Z247,Z247⟩,⟨(R u72 Z1244 72),Z5145,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z2304 101),(R (R Z6120 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7320 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z621,Z4520,Z621,Z621⟩,⟨(R Z1499 u85 85),(R Z5348 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6554,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3267,Z7512,Z3267,Z3267⟩⟩,⟨⟨(R u65 Z859 65),(R Z4710 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1614 16),(R Z5503 u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2646,(R (R Z6961 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3547,Z7648,Z3547,Z3547⟩⟩,⟨⟨Z1095,(R (R Z5014 u12 12) u36 36),Z1095,Z1095⟩,⟨Z1958,(R Z5778 u36 36),Z1958,Z1958⟩,⟨Z2829,Z7086,Z2829,Z2829⟩,⟨Z3818,Z7835,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,Z7840,(R u1 Z9 1)⟩,⟨Z1110,(R Z5021 u12 12),Z1110,Z1110⟩,⟨(R u37 Z1973 37),(R (R Z5784 u36 36) u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2850,Z7093,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z284 72),Z4278,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5165,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z6133,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7327 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z666,Z4532,Z666,Z666⟩,⟨Z1504,(R Z5369 u120 120),Z1504,Z1504⟩,⟨(R u57 Z2490 57),(R Z6566 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3272,Z7526,Z3272,Z3272⟩⟩,⟨⟨Z894,(R Z4720 u120 120),Z894,Z894⟩,⟨(R u16 Z1626 16),Z5533,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2652,(R (R Z6968 u21 21) u85 85),Z2652,Z2652⟩,⟨Z3568,Z7655,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u85 85),(R (R Z5053 u12 12) u120 120),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u57 Z2067 57),(R Z5853 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2874,Z7114,Z2874,Z2874⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4328,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u27 Z1371 27),Z5197,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2365,Z6270,Z2365,Z2365⟩,⟨(R u121 Z3138 121),Z7350,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4574 u36 36) u120 120),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1520,(R Z5399 u120 120),Z1520,Z1520⟩,⟨Z2560,(R Z6672 u128 128),Z2560,Z2560⟩,⟨Z3326,(R (R Z7572 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z925,(R Z4924 u12 12),Z925,Z925⟩,⟨Z1712,(R Z5604 u120 120),Z1712,Z1712⟩,⟨Z2687,Z6995,Z2687,Z2687⟩,⟨Z3635,Z7693,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4112 u12 12),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1198 u85 85),Z5081,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u74 Z2162 74),(R (R Z6052 u21 21) u85 85),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2940 121),(R Z7136 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4384 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1393 91),Z5233,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,(R (R Z6404 u21 21) u85 85),Z2406,Z2406⟩,⟨Z3192,Z7386,Z3192,Z3192⟩⟩,⟨⟨(R u16 Z733 16),(R Z4636 u120 120),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1544,(R Z5421 u36 36),Z1544,Z1544⟩,⟨Z2582,Z6898,Z2582,Z2582⟩,⟨Z3382,(R (R Z7592 u21 21) u85 85),Z3382,Z3382⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4948 u12 12) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1801,(R Z5716 u36 36),Z1801,Z1801⟩,⟨(R Z2748 u85 85),(R Z7026 u128 128),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3732,Z7756,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 Z163 4) u8 8) u12 12) u36 36),Z4184,(R (R (R (R u4 Z163 4) u8 8) u12 12) u36 36),(R (R (R (R u4 Z163 4) u8 8) u12 12) u36 36)⟩,⟨(R Z1226 u8 8),Z5116,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 Z2229 44),Z6092,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2974 121),Z7168,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4464,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1429 91),Z5318,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2432,Z6460,Z2432,Z2432⟩,⟨Z3234,(R (R Z7496 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z781 16),(R Z4680 u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1580 91),Z5461,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2621,Z6948,Z2621,Z2621⟩,⟨Z3475,(R (R Z7624 u21 21) u85 85),Z3475,Z3475⟩⟩,⟨⟨Z1022,(R Z4988 u12 12),Z1022,Z1022⟩,⟨(R (R u37 Z1888 37) u38 38),Z5751,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7059,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3783,Z7785,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7846,(R u1 Z17 1)⟩,⟨Z1114,(R Z5033 u12 12),Z1114,Z1114⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5788 u36 36),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2855 u120 120),(R (R Z7097 u21 21) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z300,Z4292,Z300,Z300⟩,⟨Z1307,Z5177,Z1307,Z1307⟩,⟨Z2325,Z6150,Z2325,Z2325⟩,⟨Z3093,(R (R (R Z7331 u21 21) u85 85) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z671,Z4542,Z671,Z671⟩,⟨Z1508,(R Z5375 u36 36),Z1508,Z1508⟩,⟨(R u121 Z2525 121),Z6588,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3276,Z7533,Z3276,Z3276⟩⟩,⟨⟨Z904,Z4728,Z904,Z904⟩,⟨(R Z1654 u128 128),(R Z5548 u36 36),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2660,Z6973,Z2660,Z2660⟩,⟨Z3575,Z7673,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4054 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1148,Z5059,Z1148,Z1148⟩,⟨(R u121 Z2106 121),(R Z5863 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2916 57),Z7119,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4344,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1380 91),(R Z5204 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,(R Z6290 u128 128),Z2374,Z2374⟩,⟨(R u121 Z3149 121),Z7357,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z706,(R Z4580 u36 36),Z706,Z706⟩,⟨Z1530,Z5403,Z1530,Z1530⟩,⟨Z2565,Z6682,Z2565,Z2565⟩,⟨Z3351,(R (R Z7576 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z931,(R Z4928 u12 12),Z931,Z931⟩,⟨(R Z1737 u38 38),(R Z5634 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2694 u120 120),Z6999,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3642,Z7703,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4130,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1202,Z5087,Z1202,Z1202⟩,⟨(R u44 Z2175 44),Z6058,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2944 121),Z7142,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4408 u120 120),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1398 27),(R Z5264 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R (R Z6416 u21 21) u85 85),Z2414,Z2414⟩,⟨Z3202,Z7390,Z3202,Z3202⟩⟩,⟨⟨Z761,Z4652,Z761,Z761⟩,⟨Z1548,Z5432,Z1548,Z1548⟩,⟨Z2586,Z6920,Z2586,Z2586⟩,⟨Z3388,(R (R (R Z7596 u21 21) u85 85) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u4 Z992 4),(R Z4954 u12 12),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1814,(R Z5728 u120 120),Z1814,Z1814⟩,⟨Z2768,(R Z7030 u128 128),Z2768,Z2768⟩,⟨Z3746,Z7760,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 Z167 4) u8 8) u12 12) u36 36),(R Z4214 u36 36),(R (R (R (R u4 Z167 4) u8 8) u12 12) u36 36),(R (R (R (R u4 Z167 4) u8 8) u12 12) u36 36)⟩,⟨(R u72 Z1230 72),Z5127,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),(R Z6100 u128 128),(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,⟨(R u121 Z2978 121),Z7308,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4490,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1470,(R Z5323 u120 120),Z1470,Z1470⟩,⟨(R u44 Z2436 44),Z6484,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3258 u128 128),(R (R (R Z7500 u21 21) u85 85) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4688,(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u91 Z1590 91),(R Z5471 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,Z6954,Z2632,Z2632⟩,⟨Z3495,(R (R (R Z7629 u21 21) u85 85) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z1033,(R (R Z5002 u12 12) u36 36),Z1033,Z1033⟩,⟨(R u101 Z1897 101),(R (R Z5770 u36 36) u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2806,Z7065,Z2806,Z2806⟩,⟨Z3799,Z7791,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R Z5040 u12 12),Z1134,Z1134⟩,⟨(R u101 Z1997 101),(R Z5843 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2860,(R (R Z7103 u21 21) u85 85),Z2860,Z2860⟩⟩,⟨⟨(R Z324 u8 8),Z4304,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1344,(R Z5188 u120 120),Z1344,Z1344⟩,⟨(R Z2353 u38 38),Z6162,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3102 u108 108),Z7338,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z679,Z4552,Z679,Z679⟩,⟨Z1512,(R Z5379 u36 36),Z1512,Z1512⟩,⟨Z2541,Z6654,Z2541,Z2541⟩,⟨Z3280,Z7554,Z3280,Z3280⟩⟩,⟨⟨Z914,(R Z4906 u12 12),Z914,Z914⟩,⟨(R (R Z1658 u80 80) u128 128),Z5570,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2670 u36 36),Z6979,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3613,Z7678,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4088 u12 12),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1167,Z5066,Z1167,Z1167⟩,⟨Z2122,(R Z5871 u120 120),Z2122,Z2122⟩,⟨(R u121 Z2932 121),Z7125,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4354 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1384 91),Z5214,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2380 u102 102),Z6364,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3166,(R Z7361 u128 128),Z3166,Z3166⟩⟩,⟨⟨(R u74 Z716 74),Z4592,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1535,Z5409,Z1535,Z1535⟩,⟨Z2571,(R Z6712 u128 128),Z2571,Z2571⟩,⟨Z3357,(R (R Z7582 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z935,(R Z4935 u12 12),Z935,Z935⟩,⟨(R Z1759 u102 102),Z5661,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2699 u120 120),Z7005,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3649,Z7721,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4150 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1210,(R Z5092 u36 36),Z1210,Z1210⟩,⟨Z2214,Z6068,Z2214,Z2214⟩,⟨(R u57 Z2948 57),Z7159,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4428,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1421 91),(R (R Z5273 u36 36) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2418,(R (R Z6432 u21 21) u85 85),Z2418,Z2418⟩,⟨(R Z3206 u128 128),(R Z7394 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z768,Z4662,Z768,Z768⟩,⟨Z1552,Z5445,Z1552,Z1552⟩,⟨Z2590,Z6926,Z2590,Z2590⟩,⟨Z3446,(R (R Z7603 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨Z1002,(R Z4958 u12 12),Z1002,Z1002⟩,⟨Z1847,Z5736,Z1847,Z1847⟩,⟨(R Z2777 u38 38),Z7034,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3752,Z7764,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4238 u120 120),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1238,(R Z5138 u36 36),Z1238,Z1238⟩,⟨(R u37 Z2284 37),(R (R Z6117 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),Z7315,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4512,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1495 u85 85),Z5333,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6536,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3263,Z7507,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z833 1),Z4700,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1597 91),(R Z5490 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,(R Z6958 u128 128),Z2642,Z2642⟩,⟨Z3515,Z7633,Z3515,Z3515⟩⟩,⟨⟨(R Z1039 u68 68),(R Z5010 u12 12),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1902 101),(R Z5774 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,Z7083,Z2824,Z2824⟩,⟨Z3814,(R Z7795 u128 128),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,(R (R Z5047 u12 12) u120 120),Z1139,Z1139⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z5849 u120 120),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2866,Z7108,Z2866,Z2866⟩⟩,⟨⟨(R u72 Z335 72),Z4318,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u74 Z1350 74),Z5192,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2358,(R Z6167 u128 128),Z2358,Z2358⟩,⟨(R u57 Z3118 57),Z7343,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4564 u36 36),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1516,Z5387,Z1516,Z1516⟩,⟨Z2553,Z6664,Z2553,Z2553⟩,⟨Z3284,(R Z7566 u128 128),Z3284,Z3284⟩⟩,⟨⟨Z921,(R (R Z4911 u12 12) u36 36),Z921,Z921⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5588 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2677,Z6986,Z2677,Z2677⟩,⟨Z3619,Z7683,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4098 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1194,Z5073,Z1194,Z1194⟩,⟨(R u74 Z2150 74),Z6040,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2936 121),Z7132,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4362,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1389 91),Z5224,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,Z6390,Z2389,Z2389⟩,⟨Z3175,(R Z7369 u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u16 Z726 16),Z4612,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1540,Z5415,Z1540,Z1540⟩,⟨Z2578,Z6891,Z2578,Z2578⟩,⟨Z3375,(R (R Z7586 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z964 91),(R Z4944 u12 12),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,(R Z5710 u36 36),Z1765,Z1765⟩,⟨(R u101 Z2732 101),Z7022,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3665,Z7739,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4174 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1219,Z5101,Z1219,Z1219⟩,⟨(R Z2221 u108 108),Z6084,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),Z7163,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z510 74),Z4446,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1425 91),Z5313,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,Z6454,Z2427,Z2427⟩,⟨(R Z3210 u128 128),(R (R Z7490 u21 21) u85 85),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4672,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1560 27),(R Z5454 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,Z6930,Z2594,Z2594⟩,⟨Z3470,(R (R Z7620 u21 21) u85 85),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z1008 4),(R Z4963 u12 12),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u37 Z1879 37),(R Z5747 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2786,(R (R Z7055 u21 21) u85 85),Z2786,Z2786⟩,⟨Z3757,(R Z7768 u128 128),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4256,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1249 u120 120),Z5146,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2307 101),Z6128,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7321 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z640,Z4524,Z640,Z640⟩,⟨Z1500,(R Z5363 u36 36),Z1500,Z1500⟩,⟨(R u16 Z2451 16),Z6556,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3268,Z7516,Z3268,Z3268⟩⟩,⟨⟨(R u65 Z866 65),(R Z4712 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u16 Z1620 16),(R Z5504 u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2647,(R (R Z6962 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3550,Z7649,Z3550,Z3550⟩⟩,⟨⟨Z1106,(R (R (R Z5017 u12 12) u36 36) u120 120),Z1106,Z1106⟩,⟨(R u37 Z1969 37),(R (R Z5779 u36 36) u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2830,Z7089,Z2830,Z2830⟩,⟨Z3823,(R Z7836 u128 128),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34924 ok34924)
