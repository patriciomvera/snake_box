import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s29473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 12416524425) (lf 7895918118056491204636) (lf 12416524425) (lf 12416524425)) (node (lf 16443482325) (lf 76974940848136) (lf 16443482325) (lf 16443482325)) (lf 17248952557)) (node (node (lf 918828892453707914) (lf 131954482839580) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515687) (lf 131954818400286) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 8707583855704349605900) (lf 123709890928797) (lf 123709890928797)) (lf 16980598971)) (node (node (lf 102815008776339) (lf 1144019867797536832) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228243487) (lf 9298167925027583557696) (lf 4228243487) (lf 4228243487)) (node (lf 15504007331) (lf 15570108496) (lf 15504007331) (lf 15504007331)) (lf 141304358969537)) (node (node (lf 106113677910161) (lf 954848892573876252) (lf 106113677910161) (lf 106113677910161)) (node (lf 876623) (lf 13154803780) (lf 876623) (lf 876623)) (node (lf 136904835670185) (lf 1153029265336959044) (lf 136904835670185) (lf 136904835670185)) (lf 3227973))) (node (node (node (lf 1597579) (lf 107214867136570) (lf 1597579) (lf 1597579)) (node (lf 1941677) (lf 8264916049926136627228) (lf 1941677) (lf 1941677)) (node (lf 5839167513) (lf 122054918258696) (lf 5839167513) (lf 5839167513)) (lf 1859763)) (node (node (lf 14295441555) (lf 878300894926897196) (lf 14295441555) (lf 14295441555)) (node (lf 3825541145) (lf 1080990365681238056) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664186958) (lf 1044912086343876620) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139105067180253)) (node (node (lf 6241394717) (lf 963886881576763476) (lf 6241394717) (lf 6241394717)) (node (lf 8657575969) (lf 136355549610104) (lf 8657575969) (lf 8657575969)) (node (lf 130307766132933) (lf 130857722298476) (lf 130307766132933) (lf 130307766132933)) (lf 9482770504547611443392)) (node (node (lf 319523) (lf 1035922481959714860) (lf 319523) (lf 319523)) (node (lf 1925339) (lf 15570108467) (lf 1925339) (lf 1925339)) (node (lf 68726792478821) (lf 8560289158177139441734) (lf 68726792478821) (lf 68726792478821)) (lf 3244369))) (node (node (node (lf 13355786375) (lf 136349106659448) (lf 13355786375) (lf 13355786375)) (node (lf 16174817455) (lf 8265006121918684200988) (lf 16174817455) (lf 16174817455)) (node (lf 6241869851) (lf 8191345235418162102280) (lf 6241869851) (lf 6241869851)) (lf 16443547861)) (node (node (lf 10268893331) (lf 1135014320159031342) (lf 10268893331) (lf 10268893331)) (node (lf 137451705688242) (lf 1035937877001551916) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010329693) (lf 120956614574106) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985951)) (node (node (lf 88521357615255) (lf 131956429316192) (lf 88521357615255) (lf 88521357615255)) (node (lf 1459221260487139394) (lf 1144046261780856928) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407277777095) (lf 8560280126788628873242) (lf 131407277777095) (lf 131407277777095)) (lf 3162395)) (node (node (lf 125356406571170) (lf 1135009370343440442) (lf 125356406571170) (lf 125356406571170)) (node (lf 7449731143) (lf 1112516661644951578) (lf 7449731143) (lf 7449731143)) (node (lf 130307497500845) (lf 8781695135152958406748) (lf 130307497500845) (lf 130307497500845)) (lf 3318163))) (node (node (node (lf 900803498022609030) (lf 756690508633669660) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1080969475229286544) (lf 9150593952646429409308) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 9224371956933029675162) (lf 129751768203276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303956283625)) (node (node (lf 3825410057) (lf 131954483085370) (lf 3825410057) (lf 3825410057)) (node (lf 4362444829) (lf 9298023803242437673012) (lf 4362444829) (lf 4362444829)) (node (lf 8657838113) (lf 13153992772) (lf 8657838113) (lf 8657838113)) (lf 70927023808609)) (node (node (lf 35736342749209) (lf 139654083993726) (lf 35736342749209) (lf 35736342749209)) (node (lf 8486466157489772093634) (lf 16577036300) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621353597059760168) (lf 8707854082677108604960) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3326251)) (node (node (lf 1333122668064743462) (lf 136355549151352) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14295916691) (lf 1112511167039520838) (lf 14295916691) (lf 14295916691)) (lf 140203907735759) (lf 3342701)))) (node (node (node (node (lf 155655) (lf 3277185) (lf 155655) (lf 155655)) (node (lf 3959808045) (lf 900812294920142876) (lf 3959808045) (lf 3959808045)) (node (lf 5839151175) (lf 8117197971152999383048) (lf 5839151175) (lf 5839151175)) (lf 2023669)) (node (node (lf 10805715081) (lf 1135014318951071772) (lf 10805715081) (lf 10805715081)) (node (lf 1564839) (lf 9297996775047603634216) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344076) (lf 8117450174931155845132) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16846250171)) (node (node (lf 8043618172539944263818) (lf 117661167542358) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575583) (lf 9298276011418640646208) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520133) (lf 122060555403356) (lf 59930162520133) (lf 59930162520133)) (lf 141304224751841)) (node (node (lf 106113677893785) (lf 131951865495580) (lf 106113677893785) (lf 106113677893785)) (node (lf 1486246157188972610) (lf 13288529990) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9150666052578913616040) (lf 9445723865418042146884) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162439))) (node (node (node (lf 873787397950750854) (lf 116557897359444) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 7449468967) (lf 9297933718055750565916) (lf 7449468967) (lf 7449468967)) (node (lf 8120967253) (lf 140746616209416) (lf 8120967253) (lf 8120967253)) (lf 8121131093)) (node (node (lf 12147990681) (lf 109962706640940) (lf 12147990681) (lf 12147990681)) (node (lf 12416622745) (lf 900818893063749676) (lf 12416622745) (lf 12416622745)) (node (lf 123710025097375) (lf 8560280119092047478796) (lf 123710025097375) (lf 123710025097375)) (lf 139104664527069)) (node (node (lf 121506840682651) (lf 131955624009812) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526433) (lf 8265105231896812109908) (lf 12953526433) (lf 12953526433)) (node (lf 15638241477) (lf 720660608143589402) (lf 15638241477) (lf 15638241477)) (lf 3383707)) (node (node (lf 12148088995) (lf 837765197866680366) (lf 12148088995) (lf 12148088995)) (node (lf 14832738501) (lf 15838576691) (lf 14832738501) (lf 14832738501)) (node (lf 1639370194860933164) (lf 9445804931310846591046) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3227993))) (node (node (node (lf 1122313) (lf 702645114081869848) (lf 1122313) (lf 1122313)) (node (lf 12953428113) (lf 1008916278163537948) (lf 12953428113) (lf 12953428113)) (node (lf 6107586587) (lf 8781650052977196253192) (lf 6107586587) (lf 6107586587)) (lf 1040503)) (node (node (lf 10671546515) (lf 109964250480692) (lf 10671546515) (lf 10671546515)) (node (lf 4362559533) (lf 8265105209906579554348) (lf 4362559533) (lf 4362559533)) (node (lf 6510338081) (lf 130852219371546) (lf 6510338081) (lf 6510338081)) (lf 140204578824415)) (node (node (lf 122608365609119) (lf 1144037463741677664) (lf 122608365609119) (lf 122608365609119)) (node (lf 125908377215173) (lf 1135043461646352504) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 9445732849527552720922) (lf 131407143297191) (lf 131407143297191)) (lf 3326235)) (node (node (lf 6912598055) (lf 16107765904) (lf 6912598055) (lf 6912598055)) (node (lf 16040845519) (lf 891820490371940420) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007368015970476) (lf 9445777922907221852254) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391845))) (node (node (node (lf 1155211) (lf 878304192388087836) (lf 1155211) (lf 1155211)) (node (lf 417827) (lf 1080989265364287516) (lf 417827) (lf 417827)) (node (lf 53332555767837) (lf 7231817308207136849932) (lf 53332555767837) (lf 53332555767837)) (lf 9445854497302812360888)) (node (node (lf 10805780617) (lf 1144021520219095098) (lf 10805780617) (lf 10805780617)) (node (lf 8389042221) (lf 9298023806540972556346) (lf 8389042221) (lf 8389042221)) (node (lf 141302345490593) (lf 129755526299716) (lf 141302345490593) (lf 141302345490593)) (lf 70926889590849)) (node (node (lf 53330676293657) (lf 1144050654123114616) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466157489704943750) (lf 882803942651101196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 8781650066171335786528) (lf 136905372803303) (lf 136905372803303)) (lf 3408183)) (node (node (lf 1384615) (lf 8264843990133075312664) (lf 1384615) (lf 1384615)) (node (lf 8043744303020015894674) (lf 127555362160720) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9372026984762366017710) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 85771571781660) (lf 548883) (lf 548883)) (node (lf 1342130966965354530) (lf 8486258964412544385052) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 122609976533143) (lf 8781280757807751200776) (lf 122609976533143) (lf 122609976533143)) (lf 2007219)) (node (node (lf 1237139) (lf 878296496611885096) (lf 1237139) (lf 1237139)) (node (lf 2023591) (lf 131954818482216) (lf 2023591) (lf 2023591)) (node (lf 9298154428528259072156) (lf 9445615748240659480588) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8389615725)) (node (node (lf 18143888236557) (lf 126457260564582) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325179) (lf 1117010368754810966) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418583777378) (lf 140752253354076) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304224555201)) (node (node (lf 106113677861009) (lf 837761899331797032) (lf 106113677861009) (lf 106113677861009)) (node (lf 1925325) (lf 974928) (lf 1925325) (lf 1925325)) (node (lf 909419) (lf 9445795923012080205892) (lf 909419) (lf 909419)) (lf 3162443))) (node (node (node (lf 1105927) (lf 123154967126112) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 7084360458003596869660) (lf 16040583343) (lf 16040583343)) (node (lf 1549304248956272724) (lf 8191075019440519381000) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 7852433461)) (node (node (lf 98966516727954) (lf 1116999921515298860) (lf 98966516727954) (lf 98966516727954)) (node (lf 16711622825) (lf 900822191598682156) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 8781650055176219508748) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1153060609606910172)) (node (node (lf 14832378013) (lf 1008923977362178134) (lf 14832378013) (lf 14832378013)) (node (lf 565315) (lf 9298194957620464107604) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 8117450182627737239578) (lf 16443547845) (lf 16443547845)) (lf 3260681)) (node (node (lf 15369412771) (lf 1116988374764159022) (lf 15369412771) (lf 15369412771)) (node (lf 14832738445) (lf 15973376110) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639781) (lf 1071978764487606352) (lf 139104127639781) (lf 139104127639781)) (lf 3195229))) (node (node (node (lf 1188972293469052932) (lf 109964250251288) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16174817449) (lf 8412670146501176623132) (lf 16174817449) (lf 16174817449)) (node (lf 14832853203) (lf 84671790792716) (lf 14832853203) (lf 14832853203)) (lf 2089207)) (node (node (lf 14429642887) (lf 1116999922052169780) (lf 14429642887) (lf 14429642887)) (node (lf 3959857181) (lf 9371954890327439704108) (lf 3959857181) (lf 3959857181)) (node (lf 6510321745) (lf 10738073632) (lf 6510321745) (lf 6510321745)) (lf 9445881521099734106302)) (node (node (lf 999887088878043286) (lf 1135032463510175844) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1026937276964839618) (lf 1112466082901360648) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870068535266164902) (lf 9445615759235775758368) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375401)) (node (node (lf 11745419427) (lf 1008922874427998292) (lf 11745419427) (lf 11745419427)) (node (lf 22549241934) (lf 1112511166905303108) (lf 22549241934) (lf 22549241934)) (lf 69826438324327) (lf 3539303))) (node (node (node (lf 147337511018500) (lf 109964250284060) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466515) (lf 9150620974244193681436) (lf 1466515) (lf 1466515)) (node (lf 12839366271999406669852) (lf 8559982881516640485388) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2056315)) (node (node (lf 828750302635278472) (lf 1008913531800387648) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11658900736126495326236) (lf 8486511182484352008250) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1153045214564941984) (lf 120959567364166) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 14167680482238421270592)) (node (node (lf 10625756967207516225560) (lf 702645114417414168) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 128106595131529) (lf 1112511163147206668) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 9445795903220870905888) (lf 136905372803301) (lf 136905372803301)) (lf 3277117)) (node (node (lf 15637749927) (lf 1117002668952191000) (lf 15637749927) (lf 15637749927)) (node (lf 6241820741) (lf 140749501890640) (lf 6241820741) (lf 6241820741)) (lf 9372022478413690945710) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 107213927612460) (lf 1335431) (lf 1335431)) (node (lf 892973) (lf 6641602571436743295004) (lf 892973) (lf 892973)) (node (lf 1108007568553853078) (lf 107761266884616) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056419)) (node (node (lf 14161207443) (lf 1026913083346157608) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 8265105207707556298792) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 8707754992490189996044) (lf 53332690001951) (lf 53332690001951)) (lf 8389566573)) (node (node (lf 51129237069837) (lf 136352865214584) (lf 51129237069837) (lf 51129237069837)) (node (lf 9371810785588751483038) (lf 131956697792612) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497681093) (lf 140752387571806) (lf 130307497681093) (lf 130307497681093)) (lf 141303419248833)) (node (node (lf 7084274890716363292816) (lf 837764098355052588) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1925327) (lf 14764925020) (lf 1925327) (lf 1925327)) (node (lf 16846266603) (lf 1071965570347958342) (lf 16846266603) (lf 16846266603)) (lf 3293515))) (node (node (node (lf 4764917767) (lf 125357412974692) (lf 4764917767) (lf 4764917767)) (node (lf 11745468561) (lf 8264979100320919928860) (lf 11745468561) (lf 11745468561)) (node (lf 1549304248956256280) (lf 8560181037701221892104) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16712114357)) (node (node (lf 116560313417880) (lf 878307492130979886) (lf 116560313417880) (lf 116560313417880)) (node (lf 516155) (lf 8265006130714777223212) (lf 516155) (lf 516155)) (node (lf 9371950412022486253726) (lf 87971265249306) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023726687)) (node (node (lf 1302559) (lf 1135024766928781398) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 9150621011627589025888) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798886) (lf 990876586591518746) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244301)) (node (node (lf 15369412781) (lf 1008908580776837178) (lf 15369412781) (lf 15369412781)) (node (lf 5436465223) (lf 882790197346467866) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091597) (lf 1153052355081388112) (lf 139104396091597) (lf 139104396091597)) (lf 3162463))) (node (node (node (lf 110511187435657) (lf 1035935126880305176) (lf 110511187435657) (lf 110511187435657)) (node (lf 1080969475363537064) (lf 9150548916650155622428) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 16846151899) (lf 9395896332) (lf 16846151899) (lf 16846151899)) (lf 8121131113)) (node (node (lf 2214797335) (lf 109963646165050) (lf 2214797335) (lf 2214797335)) (node (lf 8389091357) (lf 7084387492795500675124) (lf 8389091357) (lf 8389091357)) (node (lf 53332555735073) (lf 129753110380576) (lf 53332555735073) (lf 53332555735073)) (lf 2105473)) (node (node (lf 1318945) (lf 1144040762276560998) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 98415418146824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498665) (lf 999887084515360800) (lf 57731273498665) (lf 57731273498665)) (lf 3522857)) (node (node (lf 15503515783) (lf 1135030261064368224) (lf 15503515783) (lf 15503515783)) (node (lf 5839167571) (lf 1112519962998456388) (lf 5839167571) (lf 5839167571)) (lf 13503516619794991923246) (lf 3195245))) (node (node (node (lf 112711552868493) (lf 963877533110681628) (lf 112711552868493) (lf 112711552868493)) (node (lf 466983) (lf 9298275991627431346204) (lf 466983) (lf 466983)) (node (lf 123709890978005) (lf 720652911562194956) (lf 123709890978005) (lf 123709890978005)) (lf 8255135803)) (node (node (lf 10404224882845128286226) (lf 1116998270033264704) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592303) (lf 9298276008120105762874) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 130855172161606) (lf 7181475939) (lf 7181475939)) (lf 141304359002337)) (node (node (lf 123705863954589) (lf 774704907478728732) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044945627757707400) (lf 10737836064) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474212521) (lf 990899676335702084) (lf 128108474212521) (lf 128108474212521)) (lf 3440961)) (node (node (lf 1908905) (lf 8265105198911463276568) (lf 1908905) (lf 1908905)) (node (lf 14832804051) (lf 1112518865231642718) (lf 14832804051) (lf 14832804051)) (lf 16175194345) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 15637881001) (lf 8264852999531353325596) (lf 15637881001) (lf 15637881001)) (node (lf 16443416773) (lf 5682227753418909384712) (lf 16443416773) (lf 16443416773)) (lf 17248952553)) (node (node (lf 88520417976457) (lf 1116978478823964700) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515671) (lf 1080987066475216926) (lf 1515671) (lf 1515671)) (node (lf 139103322218701) (lf 8781370831999322030092) (lf 139103322218701) (lf 139103322218701)) (lf 17114816747)) (node (node (lf 120409073901723) (lf 1144021520621748288) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 1117024661869101120) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 15838576720) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358904001)) (node (node (lf 123705863954577) (lf 963856091828633628) (lf 123705863954577) (lf 123705863954577)) (node (lf 745539) (lf 16577495108) (lf 745539) (lf 745539)) (node (lf 9150666052579048063144) (lf 8191345268403510935620) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260741))) (node (node (node (lf 1335443) (lf 107215269789760) (lf 1335443) (lf 1335443)) (node (lf 15906218125) (lf 8412490002516081475612) (lf 15906218125) (lf 15906218125)) (node (lf 8120967255) (lf 127552476479496) (lf 8120967255) (lf 8120967255)) (lf 1728691)) (node (node (lf 12147990675) (lf 837764098019508268) (lf 12147990675) (lf 12147990675)) (node (lf 8120639529) (lf 1117024660258488360) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 1071933684510752780) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224719085)) (node (node (lf 6241361933) (lf 1008922874092453972) (lf 6241361933) (lf 6241361933)) (node (lf 11806492703664705568800) (lf 138554572865660) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906709733) (lf 140753327095916) (lf 15906709733) (lf 15906709733)) (lf 9482761497348356702400)) (node (node (lf 811043) (lf 131952939237420) (lf 811043) (lf 811043)) (node (lf 1794187) (lf 15570722920) (lf 1794187) (lf 1794187)) (node (lf 68726792478765) (lf 8781650087062056714310) (lf 68726792478765) (lf 68726792478765)) (lf 3260753))) (node (node (node (lf 13355901063) (lf 136352529252472) (lf 13355901063) (lf 13355901063)) (node (lf 16174669969) (lf 9298023790048298139676) (lf 16174669969) (lf 16174669969)) (node (lf 6376087635) (lf 8707854069482969071624) (lf 6376087635) (lf 6376087635)) (lf 16443547829)) (node (node (lf 10671562903) (lf 878304193998700596) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998078618) (lf 131954818514988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690051105) (lf 122056126218266) (lf 53332690051105) (lf 53332690051105)) (lf 141304358887647)) (node (node (lf 105014166282395) (lf 1117015865977405536) (lf 105014166282395) (lf 105014166282395)) (node (lf 1459212463387459588) (lf 1080990369707769956) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407277777063) (lf 8707854079378573721626) (lf 131407277777063) (lf 131407277777063)) (lf 3195163)) (node (node (lf 125356406571176) (lf 109964048859200) (lf 125356406571176) (lf 125356406571176)) (node (lf 7449862223) (lf 882803943993278496) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368016167116) (lf 9445777921807710224476) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 774704907143184412) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1466419) (lf 9298167905236374257692) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 130851279847436) (lf 1810525) (lf 1810525)) (lf 136905641238713)) (node (node (lf 10805780631) (lf 1116999922454822970) (lf 10805780631) (lf 10805780631)) (node (lf 8389140525) (lf 9298167918430513791028) (lf 8389140525) (lf 8389140525)) (node (lf 70925010214945) (lf 120959433146436) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808577)) (node (node (lf 53328528793625) (lf 139654084452478) (lf 53328528793625) (lf 53328528793625)) (node (lf 7896134315035445444742) (lf 806229005090111500) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835916005) (lf 8781641058972081029152) (lf 136904835916005) (lf 136904835916005)) (lf 3440943)) (node (node (lf 1333122667058085896) (lf 139654084034686) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14698602707) (lf 1153030368271532102) (lf 14698602707) (lf 14698602707)) (lf 140203907735727) (lf 3211631)))) (node (node (node (node (lf 286727) (lf 3309953) (lf 286727) (lf 286727)) (node (lf 1342104577880981538) (lf 7822176177757792567324) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6376054855) (lf 8190984947447971807240) (lf 6376054855) (lf 6376054855)) (lf 2056437)) (node (node (lf 87970662154376) (lf 1144021518205829148) (lf 87970662154376) (lf 87970662154376)) (node (lf 1564823) (lf 954873083440300072) (lf 1564823) (lf 1564823)) (node (lf 8265136760400524181660) (lf 8191237151226128269324) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 16846119099)) (node (node (lf 8043618171440365453450) (lf 123158724870211) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114341567) (lf 1008922878186094676) (lf 17114341567) (lf 17114341567)) (node (lf 64328745951333) (lf 127558113624156) (lf 64328745951333) (lf 64328745951333)) (lf 141304224751809)) (node (node (lf 106113677893777) (lf 1116978479159509020) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695949) (lf 16577511494) (lf 1695949) (lf 1695949)) (node (lf 1925227) (lf 9445732872617296904260) (lf 1925227) (lf 1925227)) (lf 3211591))) (node (node (node (lf 872488965) (lf 116561319952468) (lf 872488965) (lf 872488965)) (node (lf 7449600047) (lf 900815593455075356) (lf 7449600047) (lf 7449600047)) (node (lf 6510256153) (lf 8117261021547782684680) (lf 6510256153) (lf 6510256153)) (lf 8121131061)) (node (node (lf 14295474329) (lf 109964250415148) (lf 14295474329) (lf 14295474329)) (node (lf 16711622837) (lf 8264952087519248678956) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 8781641047976964751372) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345131228)) (node (node (lf 10537361549) (lf 1117009268907638868) (lf 10537361549) (lf 10537361549)) (node (lf 17248559289) (lf 9150548947436481200212) (lf 17248559289) (lf 17248559289)) (node (lf 134706081079493) (lf 8117288053041151606810) (lf 134706081079493) (lf 134706081079493)) (lf 3178761)) (node (node (lf 15369314467) (lf 109962840899630) (lf 15369314467) (lf 15369314467)) (node (lf 15906480325) (lf 15839158380) (lf 15906480325) (lf 15906480325)) (node (lf 1639378441399517228) (lf 999920069864292432) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3277145))) (node (node (node (lf 1188963496369373188) (lf 878287699444989976) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16174817453) (lf 1035937875927810076) (lf 16174817453) (lf 16174817453)) (node (lf 8255135771) (lf 9445732839631948070920) (lf 8255135771) (lf 8255135771)) (lf 974951)) (node (node (lf 14429642899) (lf 1008913530995081268) (lf 14429642899) (lf 14429642899)) (node (lf 4362559517) (lf 9371909854331165917228) (lf 4362559517) (lf 4362559517)) (node (lf 70925010329681) (lf 140747824168986) (lf 70925010329681) (lf 70925010329681)) (lf 140204578824383)) (node (node (lf 122606218076311) (lf 131956697292900) (lf 122606218076311) (lf 122606218076311)) (node (lf 954875284611965122) (lf 1144050660901109880) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9076870068535266394310) (lf 882793493264105504) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211553)) (node (node (lf 11342766243) (lf 136352864796792) (lf 11342766243) (lf 11342766243)) (node (lf 130856783569094) (lf 1112497972765573188) (lf 130856783569094) (lf 130856783569094)) (node (lf 9298226494919463764140) (lf 9445804944504986124382) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3359079))) (node (node (node (lf 1269899) (lf 864776899690758172) (lf 1269899) (lf 1269899)) (node (lf 1482931) (lf 9150611967044938924060) (lf 1482931) (lf 1482931)) (node (lf 68725987057693) (lf 693631313797922828) (lf 68725987057693) (lf 68725987057693)) (lf 1153058410315284664)) (node (node (lf 12416458905) (lf 109964250579008) (lf 12416458905) (lf 12416458905)) (node (lf 8389042205) (lf 963880283903017018) (lf 8389042205) (lf 8389042205)) (node (lf 141302345474209) (lf 130855037943876) (lf 141302345474209) (lf 141302345474209)) (lf 70926889394241)) (node (node (lf 10625612834976808796184) (lf 1144050657881211000) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 128106595147973) (lf 1112497969007476748) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 9445732852826087604256) (lf 132506789404873) (lf 132506789404873)) (lf 3424567)) (node (node (lf 11342766217) (lf 8265006119719660945432) (lf 11342766217) (lf 11342766217)) (node (lf 1744981) (lf 135805256138832) (lf 1744981) (lf 1744981)) (lf 8855513644349823500462) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 107212853870620) (lf 548899) (lf 548899)) (node (lf 1342130966965370914) (lf 1080956280014962716) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1108007568553951430) (lf 9445363544462503018504) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056439)) (node (node (lf 1269907) (lf 878307491728326696) (lf 1269907) (lf 1269907)) (node (lf 2023575) (lf 1117002670025932840) (lf 2023575) (lf 2023575)) (node (lf 9298167940976408625308) (lf 8117459182130410602508) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889492573)) (node (node (lf 2214830107) (lf 16107765899) (lf 2214830107) (lf 2214830107)) (node (lf 12819226783) (lf 131956429357152) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132963) (lf 127558247841886) (lf 130307766132963) (lf 130307766132963)) (lf 141303956250849)) (node (node (lf 123705863905425) (lf 109962438246440) (lf 123705863905425) (lf 123705863905425)) (node (lf 1679499) (lf 2023504) (lf 1679499) (lf 1679499)) (node (lf 1007723) (lf 9445804930211334963268) (lf 1007723) (lf 1007723)) (lf 3195211))) (node (node (node (lf 1543577607) (lf 123154966773827) (lf 1543577607) (lf 1543577607)) (node (lf 130854635823270) (lf 7084387479601361141788) (lf 130854635823270) (lf 130854635823270)) (node (lf 1549291054145634328) (lf 8707583853505326350344) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16980582645)) (node (node (lf 116558702772370) (lf 1135001673426501676) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622809) (lf 9150422824656682041388) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 9445732841830971326476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1139548161054703836)) (node (node (lf 121506840682637) (lf 1035945575126450262) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 9150593984532266614870) (lf 581699) (lf 581699)) (node (lf 9003074085041039229124) (lf 8191237158922709663770) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326217)) (node (node (lf 12148121769) (lf 109963243552820) (lf 12148121769) (lf 12148121769)) (node (lf 15906480269) (lf 16577839214) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091621) (lf 1153043558988234832) (lf 139104396091621) (lf 139104396091621)) (lf 3244381))) (node (node (node (lf 84122371432583) (lf 954870333587488792) (lf 84122371432583) (lf 84122371432583)) (node (lf 16174620817) (lf 8486457122796149047324) (lf 16174620817) (lf 16174620817)) (node (lf 16846135515) (lf 87970325725196) (lf 16846135515) (lf 16846135515)) (lf 2023655)) (node (node (lf 7895918115861830975622) (lf 1135014320561684532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389091381) (lf 1117024660526923820) (lf 8389091381) (lf 8389091381)) (node (lf 8657838173) (lf 120957017227296) (lf 8657838173) (lf 8657838173)) (lf 9445881521099733975230)) (node (node (lf 999903581619609754) (lf 131956831969382) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1630279) (lf 12013600776) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8560181050895361425440) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408169)) (node (node (lf 15503515811) (lf 1035944472192270420) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 1044942877702815812) (lf 184724396580942) (lf 184724396580942)) (lf 69826438324271) (lf 3228009))) (node (node (node (lf 147337511141389) (lf 954848892238331932) (lf 147337511141389) (lf 147337511141389)) (node (lf 1482805) (lf 1117024659453181980) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861148) (lf 8707556834106585333772) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8523849851)) (node (node (lf 1269787) (lf 1026927930309902400) (lf 1269787) (lf 1269787)) (node (lf 11658900732827557789724) (lf 1080987068354265146) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 140752589668512) (lf 122059079008326) (lf 140752589668512) (lf 140752589668512)) (lf 14167680482238152835136)) (node (node (lf 10625756967207516209176) (lf 109961364504600) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 127556839325892) (lf 1112516660705427468) (lf 127556839325892) (lf 127556839325892)) (node (lf 132506789388489) (lf 8117459212916736180292) (lf 132506789388489) (lf 132506789388489)) (lf 3309885)) (node (node (lf 128104447402121) (lf 7896161310237346398232) (lf 128104447402121) (lf 128104447402121)) (node (lf 7852499029) (lf 1112511168515915868) (lf 7852499029) (lf 7852499029)) (lf 132507192107241) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 107214061830190) (lf 1597575) (lf 1597575)) (node (lf 7315234829) (lf 6862963500321660567580) (lf 7315234829) (lf 7315234829)) (node (lf 9076798001593970114710) (lf 108860778528776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056403)) (node (node (lf 14161240211) (lf 131954482937896) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 1080981569588084776) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 9445624755439914237964) (lf 69825498701855) (lf 69825498701855)) (lf 8389501021)) (node (node (lf 6241361947) (lf 138551888011388) (lf 6241361947) (lf 6241361947)) (node (lf 1581121) (lf 1117018065336205412) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 129757942218856) (lf 15906676963) (lf 15906676963)) (lf 9482770506747171700960)) (node (node (lf 8265006124671624773776) (lf 109962706681900) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1695883) (lf 16577691740) (lf 1695883) (lf 1695883)) (node (lf 16040943843) (lf 1153030364848586822) (lf 16040943843) (lf 16040943843)) (lf 3342667))) (node (node (node (lf 4765048839) (lf 126456924602470) (lf 4765048839) (lf 4765048839)) (node (lf 12953444521) (lf 8412553052910864777244) (lf 12953444521) (lf 12953444521)) (node (lf 1794139) (lf 8781541966586139164680) (lf 1794139) (lf 1794139)) (lf 16980549861)) (node (node (lf 1237015) (lf 109964250431534) (lf 1237015) (lf 1237015)) (node (lf 483355) (lf 9298023798844391161900) (lf 483355) (lf 483355)) (node (lf 1843297) (lf 107762474844186) (lf 1843297) (lf 1843297)) (lf 115457138711704186634616894)) (node (node (lf 18144022454295) (lf 1035951072684589152) (lf 18144022454295) (lf 18144022454295)) (node (lf 1728707) (lf 9298194964217533874272) (lf 1728707) (lf 1728707)) (node (lf 108203214755541699262988326) (lf 1071941381092147226) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260685)) (node (node (lf 98967590600866) (lf 1026922979286351930) (lf 98967590600866) (lf 98967590600866)) (node (lf 6376005711) (lf 1112496870435356698) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091565) (lf 8560289170271767347292) (lf 139104396091565) (lf 139104396091565)) (lf 3211615))) (node (node (node (lf 110512261177481) (lf 131954482806808) (lf 110512261177481) (lf 110512261177481)) (node (lf 1080959579624636560) (lf 9371909845535072895004) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 14967070875) (lf 120955675049996) (lf 14967070875) (lf 14967070875)) (lf 8658034793)) (node (node (lf 31338296188937) (lf 109964250529850) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362510381) (lf 1080966177230372916) (lf 4362510381) (lf 4362510381)) (node (lf 70925010313249) (lf 130852622024736) (lf 70925010313249) (lf 70925010313249)) (lf 70927023841401)) (node (node (lf 18144022470681) (lf 136355549110392) (lf 18144022470681) (lf 18144022470681)) (node (lf 127008023060679) (lf 9395658764) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 1153009474127659040) (lf 66527500754985) (lf 66527500754985)) (lf 3162411)) (node (node (lf 8486285992611741450374) (lf 1144037460319125600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107603027) (lf 108863664291910) (lf 6107603027) (lf 6107603027)) (lf 140203907735787) (lf 3244397))) (node (node (node (lf 774704907479523466) (lf 1008892087766876188) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 93696104730989123072213014) (lf 7895981169550786134046) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218715) (lf 8117288045344570212364) (lf 139103322218715) (lf 139103322218715)) (lf 17114833147)) (node (node (lf 10404368998033204142098) (lf 1116999922857476160) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592287) (lf 131954818678848) (lf 4362592287) (lf 4362592287)) (node (lf 106993846205060452603936802) (lf 140750776959046) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141304359002305)) (node (node (lf 88521357598865) (lf 810733704497758236) (lf 88521357598865) (lf 88521357598865)) (node (lf 127556839325832) (lf 12013797408) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803273) (lf 999906875724660804) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)) (node (node (lf 12416524425) (lf 9150548914451132366872) (lf 12416524425) (lf 12416524425)) (node (lf 14295916741) (lf 1112518865902731368) (lf 14295916741) (lf 14295916741)) (lf 17248952559) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 15637749897) (lf 9371657643955939688476) (lf 15637749897) (lf 15637749897)) (node (lf 1098999269653364932) (lf 5903588682303826657288) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153054011731837160)) (node (node (lf 9731940489) (lf 1116999920441557020) (lf 9731940489) (lf 9731940489)) (node (lf 1564851) (lf 900814494748737576) (lf 1564851) (lf 1564851)) (node (lf 139103322218653) (lf 9445453618654073847820) (lf 139103322218653) (lf 139103322218653)) (lf 17114816731)) (node (node (lf 6862900449933387776138) (lf 116561655455828) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 1135039060378615872) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 15972810832) (lf 1876069) (lf 1876069)) (lf 141304358772929)) (node (node (lf 123708011454623) (lf 1008892088102420508) (lf 123708011454623) (lf 123708011454623)) (node (lf 876611) (lf 13288128563) (lf 876611) (lf 876611)) (node (lf 8855486620552901755048) (lf 8560280149878373056580) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293509))) (node (node (node (lf 1597587) (lf 13422952587) (lf 1597587) (lf 1597587)) (node (lf 15906218125) (lf 8486276978811053899804) (lf 15906218125) (lf 15906218125)) (node (lf 6510272537) (lf 129751499767816) (lf 6510272537) (lf 6510272537)) (lf 9224480056518695862450)) (node (node (lf 14295474323) (lf 878304193461829676) (lf 14295474323) (lf 14295474323)) (node (lf 12953526453) (lf 6862999537914772619308) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 1152998479011381260) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719069)) (node (node (lf 10805813403) (lf 1008922877850550356) (lf 10805813403) (lf 10805813403)) (node (lf 12953575585) (lf 139654084493438) (lf 12953575585) (lf 12953575585)) (node (lf 134705812644037) (lf 140753461313646) (lf 134705812644037) (lf 134705812644037)) (lf 3252619)) (node (node (lf 1368227) (lf 1116987275252531244) (lf 1368227) (lf 1368227)) (node (lf 1925259) (lf 15570231400) (lf 1925259) (lf 1925259)) (node (lf 68726792429613) (lf 9445732873716808532038) (lf 68726792429613) (lf 68726792429613)) (lf 3293521))) (node (node (node (lf 13356032135) (lf 138551552508028) (lf 13356032135) (lf 13356032135)) (node (lf 12953428137) (lf 954873082634993692) (lf 12953428137) (lf 12953428137)) (node (lf 8255168603) (lf 8781641045777941495816) (lf 8255168603) (lf 8255168603)) (lf 16443416757)) (node (node (lf 10268893319) (lf 864790093830291508) (lf 10268893319) (lf 10268893319)) (node (lf 137451504287898) (lf 1117002670294368300) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510338129) (lf 127553684439066) (lf 6510338129) (lf 6510338129)) (lf 141304358887615)) (node (node (lf 122606352326811) (lf 1135030260728823904) (lf 122606352326811) (lf 122606352326811)) (node (lf 1459221259480481796) (lf 1117024664285020260) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608413863) (lf 8781641055673546145818) (lf 128108608413863) (lf 128108608413863)) (lf 3277083)) (node (node (lf 3154452519) (lf 123158725263456) (lf 3154452519) (lf 3154452519)) (node (lf 14966972615) (lf 1112497970349654048) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007368016167084) (lf 8781713149551467921500) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195235))) (node (node (node (lf 900812294652502150) (lf 878300893853155356) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 434227) (lf 9371954881531346681884) (lf 434227) (lf 434227)) (node (lf 68725718605909) (lf 140746884644876) (lf 68725718605909) (lf 68725718605909)) (lf 141303956185273)) (node (node (lf 10268893321) (lf 1135009370007896122) (lf 10268893321) (lf 10268893321)) (node (lf 8389140509) (lf 9298276004821570879540) (lf 8389140509) (lf 8389140509)) (node (lf 141302345490653) (lf 122058944790596) (lf 141302345490653) (lf 141302345490653)) (lf 70927023611969)) (node (node (lf 53330676293663) (lf 1135043454868357240) (lf 53330676293663) (lf 53330676293663)) (node (lf 8486430125394151096454) (lf 1112473779751305228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 9445723845626832846880) (lf 128108608659657) (lf 128108608659657)) (lf 3457327)) (node (node (lf 10920940896786378440712) (lf 1135043455203901560) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14430134419) (lf 1153057307581481030) (lf 14430134419) (lf 14430134419)) (lf 140203773452463) (lf 3244399)))) (node (node (node (node (lf 548871) (lf 83572548526104) (lf 548871) (lf 548871)) (node (lf 1342130966160048162) (lf 8264898035527627112476) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 122609976631495) (lf 8559919828922833928200) (lf 122609976631495) (lf 122609976631495)) (lf 2007267)) (node (node (lf 1204243) (lf 878307491057238046) (lf 1204243) (lf 1204243)) (node (lf 2023615) (lf 1026930677478359080) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344028) (lf 8560172032700990390284) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9372081034554964132026)) (node (node (lf 8043618172539877081226) (lf 123158725681248) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 131955624050772) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971973) (lf 129757136912476) (lf 59930430971973) (lf 59930430971973)) (lf 141304224686305)) (node (node (lf 123705863938193) (lf 1134992877669023772) (lf 123705863938193) (lf 123705863938193)) (node (lf 1679555) (lf 655411) (lf 1679555) (lf 1679555)) (node (lf 7449976939) (lf 8707908145663846449220) (lf 7449976939) (lf 7449976939)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 117657408987222) (lf 4630585349) (lf 4630585349)) (node (lf 1360147564766552102) (lf 8264925057125391384604) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 8120868889) (lf 8191047997842755108872) (lf 8120868889) (lf 8120868889)) (lf 8389566549)) (node (node (lf 14295670937) (lf 1035935128222482476) (lf 14295670937) (lf 14295670937)) (node (lf 12953526425) (lf 9297969755648862617644) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612375) (lf 9445723834631716569100) (lf 140202699612375) (lf 140202699612375)) (lf 1153060609606975724)) (node (node (lf 14832345243) (lf 1135023663659057236) (lf 14832345243) (lf 14832345243)) (node (lf 17248559265) (lf 9150593983432754987092) (lf 17248559265) (lf 17248559265)) (node (lf 16443613413) (lf 8560009910810986151962) (lf 16443613413) (lf 16443613413)) (lf 3211529)) (node (node (lf 12148121763) (lf 1008901983707070510) (lf 12148121763) (lf 12148121763)) (node (lf 13758931085) (lf 15838666860) (lf 13758931085) (lf 13758931085)) (node (lf 13429788191944845590572) (lf 1044956066809086032) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490139))) (node (node (node (lf 1188972292462395396) (lf 878307490654584856) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16174653585) (lf 131954818383900) (lf 16174653585) (lf 16174653585)) (node (lf 104576584825608357357961242) (lf 9445795890026731372552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 974935)) (node (node (lf 10671546503) (lf 1035935128759353396) (lf 10671546503) (lf 10671546503)) (node (lf 8389140539) (lf 1080987067414741036) (lf 8389140539) (lf 8389140539)) (node (lf 53332689952801) (lf 107762877497376) (lf 53332689952801) (lf 53332689952801)) (lf 140203773386943)) (node (node (lf 122608365592731) (lf 131956697751652) (lf 122608365592731) (lf 122608365592731)) (node (lf 1026932878649893058) (lf 1144052859924365436) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266394278) (lf 8117450185926272122912) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277089)) (node (node (lf 11342766215) (lf 138551888052348) (lf 11342766215) (lf 11342766215)) (node (lf 184724396580942) (lf 107764152664132) (lf 184724396580942) (lf 184724396580942)) (lf 9298240007367613317292) (lf 3408231))) (node (node (node (lf 1155085) (lf 878307490923020316) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 9298185919634883772444) (lf 1532083) (lf 1532083)) (node (lf 68725718556701) (lf 8117261023746805940236) (lf 68725718556701) (lf 68725718556701)) (lf 1121531563521933496)) (node (node (lf 12416393353) (lf 954870336271843392) (lf 12416393353) (lf 12416393353)) (node (lf 8388976669) (lf 1035937877941076026) (lf 8388976669) (lf 8388976669)) (node (lf 140752589668572) (lf 140750642741316) (lf 140752589668572) (lf 140752589668572)) (lf 70926620958785)) (node (node (lf 10625756950164884652056) (lf 1144052853146370172) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 110514274869385) (lf 98415686582284) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 8707908125872637149216) (lf 136904835915977) (lf 136904835915977)) (lf 3473719)) (node (node (lf 15637749927) (lf 963880281621315608) (lf 15637749927) (lf 15637749927)) (node (lf 5704933445) (lf 129754385449040) (lf 5704933445) (lf 5704933445)) (lf 9372026984762365821102) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 107212988088350) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 9150341751067296202780) (lf 1417261) (lf 1417261)) (node (lf 1108007568553951382) (lf 84671522357256) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023651)) (node (node (lf 1728659) (lf 109964250382376) (lf 1728659) (lf 1728659)) (node (lf 9076653869361316282518) (lf 7896161319033439420456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 8191246158425383026700) (lf 1826911) (lf 1826911)) (lf 8658067565)) (node (node (lf 51129505521691) (lf 16107765955) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114325167) (lf 1117015866312949856) (lf 17114325167) (lf 17114325167)) (node (lf 128108474425541) (lf 129757271130206) (lf 128108474425541) (lf 128108474425541)) (lf 141303956250817)) (node (node (lf 123708011454617) (lf 131952670801960) (lf 123708011454617) (lf 123708011454617)) (node (lf 1695939) (lf 14764703795) (lf 1695939) (lf 1695939)) (node (lf 16040960235) (lf 999907975236288582) (lf 16040960235) (lf 16040960235)) (lf 3244363))) (node (node (node (lf 2617319431) (lf 123158389719136) (lf 2617319431) (lf 2617319431)) (node (lf 11745468585) (lf 900822190524940316) (lf 11745468585) (lf 11745468585)) (node (lf 12691900407449786155032) (lf 8781370829800298774536) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 16712114405)) (node (node (lf 116560313385106) (lf 1135014320024813612) (lf 116560313385106) (lf 116560313385106)) (node (lf 9150449853405299277976) (lf 9297996777246626889772) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161129118) (lf 9445777877827245113356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153060609204256988)) (node (node (lf 14832345229) (lf 131955758227542) (lf 14832345229) (lf 14832345229)) (node (lf 811075) (lf 1080989269927690336) (lf 811075) (lf 811075)) (node (lf 1892455) (lf 8560172040397571784730) (lf 1892455) (lf 1892455)) (lf 3178765)) (node (node (lf 15369347241) (lf 1008905282241953844) (lf 15369347241) (lf 15369347241)) (node (lf 1062970472097415308) (lf 17181335680) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057823949) (lf 1153049056546455632) (lf 132507057823949) (lf 132507057823949)) (lf 3277149))) (node (node (node (lf 110511187370119) (lf 963877532842246168) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174817425) (lf 9150539909450900865052) (lf 16174817425) (lf 16174817425)) (node (lf 14832853147) (lf 107761535320076) (lf 14832853147) (lf 14832853147)) (lf 2023639)) (node (node (lf 1253401) (lf 864793392365174842) (lf 1253401) (lf 1253401)) (node (lf 3959791645) (lf 1144046258291195948) (lf 3959791645) (lf 3959791645)) (node (lf 6510321697) (lf 122056528871456) (lf 6510321697) (lf 6510321697)) (lf 9445881518900173848766)) (node (node (lf 999903581619609750) (lf 1117019164512288870) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12027736550504854511682) (lf 16577003528) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 9445624766435030515744) (lf 1908841) (lf 1908841)) (lf 3424553)) (node (node (lf 11745419399) (lf 1026943870007279712) (lf 11745419399) (lf 11745419399)) (node (lf 184724396580942) (lf 1112516664463523908) (lf 184724396580942) (lf 184724396580942)) (lf 69826438291503) (lf 3309929))) (node (node (node (lf 1206988891270258692) (lf 954870333855924252) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515701) (lf 1135039057962696732) (lf 1515701) (lf 1515701)) (node (lf 12839492372788973043740) (lf 9445426597056309575692) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389615707)) (node (node (lf 32437673631771) (lf 1035935129564659776) (lf 32437673631771) (lf 32437673631771)) (node (lf 11658900736126092673052) (lf 9298167921729048674362) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 140752589652128) (lf 127556637229126) (lf 140752589652128) (lf 140752589652128)) (lf 14167680481138641207360)) (node (node (lf 88521357631633) (lf 131951597060120) (lf 88521357631633) (lf 88521357631633)) (node (lf 110514207752328) (lf 1071955127001006092) (lf 110514207752328) (lf 110514207752328)) (node (lf 136904835899593) (lf 8560181070686570725444) (lf 136904835899593) (lf 136904835899593)) (lf 3350935)) (node (node (lf 1515689) (lf 8265096191712208519192) (lf 1515689) (lf 1515689)) (node (lf 7852433477) (lf 1112516666074136668) (lf 7852433477) (lf 7852433477)) (lf 141303419363565) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 107214464483380) (lf 1204363) (lf 1204363)) (node (lf 7315234829) (lf 7084324429206577840156) (lf 7315234829) (lf 7315234829)) (node (lf 6510272597) (lf 9127460872) (lf 6510272597) (lf 6510272597)) (lf 2056371)) (node (node (lf 10537345171) (lf 1116999921246863400) (lf 10537345171) (lf 10537345171)) (node (lf 4362543145) (lf 1080987067146305576) (lf 4362543145) (lf 4362543145)) (node (lf 69825364451359) (lf 990868890010124300) (lf 69825364451359) (lf 69825364451359)) (lf 141304224768237)) (node (node (lf 2214830093) (lf 138551888470140) (lf 2214830093) (lf 2214830093)) (node (lf 4362592289) (lf 131956832010342) (lf 4362592289) (lf 4362592289)) (node (lf 15369789637) (lf 130857453863016) (lf 15369789637) (lf 15369789637)) (lf 9482770506747171700928)) (node (node (lf 8265006124671490523280) (lf 1008900884195442732) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1794243) (lf 14899634270) (lf 1794243) (lf 1794243)) (node (lf 16846282987) (lf 8560280150977884684358) (lf 16846282987) (lf 16846282987)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 16107307147) (lf 10134560903) (lf 10134560903)) (node (lf 11745435793) (lf 9150422815860589019164) (lf 11745435793) (lf 11745435793)) (node (lf 6376104027) (lf 1044909887320621064) (lf 6376104027) (lf 6376104027)) (lf 16980549845)) (node (node (lf 2080579607) (lf 131954482987054) (lf 2080579607) (lf 2080579607)) (node (lf 1007675) (lf 954873083708735532) (lf 1007675) (lf 1007675)) (node (lf 6510338141) (lf 108861986488346) (lf 6510338141) (lf 6510338141)) (lf 115457138711701987074490430)) (node (node (lf 34636831121435) (lf 131956428857440) (lf 34636831121435) (lf 34636831121435)) (node (lf 1859779) (lf 1117024664016584800) (lf 1859779) (lf 1859779)) (node (lf 131407277777123) (lf 1153006175592775706) (lf 131407277777123) (lf 131407277777123)) (lf 3293453)) (node (node (lf 125355869667490) (lf 131953878761530) (lf 125355869667490) (lf 125355869667490)) (node (lf 7449747535) (lf 1112510064575086618) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590605) (lf 8781650099156684619868) (lf 139104127590605) (lf 139104127590605)) (lf 3244383))) (node (node (node (lf 110512261243017) (lf 1116999920173121560) (lf 110512261243017) (lf 110512261243017)) (node (lf 1080969475363537040) (lf 8486511165991677591580) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 14698569883) (lf 122055186694156) (lf 14698569883) (lf 14698569883)) (lf 8121032761)) (node (node (lf 2214797321) (lf 1008908580441292858) (lf 2214797321) (lf 2214797321)) (node (lf 4362510365) (lf 9297996781644673400884) (lf 4362510365) (lf 4362510365)) (node (lf 8657838161) (lf 140748226822176) (lf 8657838161) (lf 8657838161)) (lf 70927023841377)) (node (node (lf 35736342749213) (lf 136355549569144) (lf 35736342749213) (lf 35736342749213)) (node (lf 127007083520135) (lf 12013633548) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500738601) (lf 8191345248612301635616) (lf 66527500738601) (lf 66527500738601)) (lf 3195179)) (node (node (lf 1384489) (lf 131956697333860) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 135802974240838) (lf 14430150867) (lf 14430150867)) (lf 140203907735783) (lf 3260781))) (node (node (node (lf 918820095555379338) (lf 1008913529384468508) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1515699) (lf 8264916051025648255006) (lf 1515699) (lf 1515699)) (node (lf 123709890928845) (lf 8191075021639542636556) (lf 123709890928845) (lf 123709890928845)) (lf 16980599019)) (node (node (lf 10404369013426501156891) (lf 1135012668542779456) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523358271) (lf 1117002671636545600) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 14764703824) (lf 15504023779) (lf 15504023779)) (lf 141304358969585)) (node (node (lf 106113677910169) (lf 837755302262030364) (lf 106113677910169) (lf 106113677910169)) (node (lf 127556839309448) (lf 10738393120) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905372803241) (lf 1044942872669454404) (lf 136905372803241) (lf 136905372803241)) (lf 3178821)) (node (node (lf 15637881001) (lf 1080987066072563736) (lf 15637881001) (lf 15637881001)) (node (lf 134705007206597) (lf 1112519965414375528) (lf 134705007206597) (lf 134705007206597)) (lf 141303419347177) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 128105521160329) (lf 6862945485923151052828) (lf 128105521160329) (lf 128105521160329)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (lf 111830139851395718072385586)) (node (node (lf 10805715085) (lf 1134992877333479452) (lf 10805715085) (lf 10805715085)) (node (lf 1466519) (lf 900822191330246696) (lf 1466519) (lf 1466519)) (node (lf 139103053717661) (lf 882782498147827724) (lf 139103053717661) (lf 139103053717661)) (lf 17114816699)) (node (node (lf 8043492070650799079562) (lf 116561655914580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 1144046259633373248) (lf 12953575599) (lf 12953575599)) (node (lf 59930430972003) (lf 17180917840) (lf 59930430972003) (lf 59930430972003)) (lf 141304224751857)) (node (node (lf 88521223381137) (lf 1035913685866692636) (lf 88521223381137) (lf 88521223381137)) (node (lf 876635) (lf 13289021510) (lf 876635) (lf 876635)) (node (lf 9150666052579047833768) (lf 8707854102468317904964) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342661))) (node (node (node (lf 1597603) (lf 13423370384) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 9150359765465805717532) (lf 1433647) (lf 1433647)) (node (lf 8120885273) (lf 130851011411976) (lf 8120885273) (lf 8120885273)) (lf 8389599349)) (node (node (lf 14295670931) (lf 878307491996762156) (lf 14295670931) (lf 14295670931)) (node (lf 12416622761) (lf 7084360466799689891884) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 8191345237617185357836) (lf 123710025162911) (lf 123710025162911)) (lf 141304224653533)) (node (node (lf 88521223397517) (lf 1035944475614822484) (lf 88521223397517) (lf 88521223397517)) (node (lf 17248559295) (lf 1144050658216755320) (lf 17248559295) (lf 17248559295)) (node (lf 16443580645) (lf 7231844337501482516506) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 1859747) (lf 1135001673762045996) (lf 1859747) (lf 1859747)) (node (lf 8634058124478226382986) (lf 16577790056) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1639378441399517284) (lf 9445795924111591833670) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342673))) (node (node (node (lf 891803995751907463) (lf 139651064135806) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 16174653609) (lf 963880281889751068) (lf 16174653609) (lf 16174653609)) (node (lf 6376087579) (lf 9445723832432693313544) (lf 6376087579) (lf 6376087579)) (lf 991351)) (node (node (lf 14429659287) (lf 878307492533633076) (lf 14429659287) (lf 14429659287)) (node (lf 4362559541) (lf 8486457131592242069548) (lf 4362559541) (lf 4362559541)) (node (lf 8657838175) (lf 129752707727386) (lf 8657838175) (lf 8657838175)) (lf 141304358756543)) (node (node (lf 122606352326807) (lf 1135030264486920288) (lf 122606352326807) (lf 122606352326807)) (node (lf 125907840344261) (lf 1117024664419237990) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 9445723842328297963546) (lf 131407143526599) (lf 131407143526599)) (lf 3293467)) (node (node (lf 6912548903) (lf 126457260146790) (lf 6912548903) (lf 6912548903)) (node (lf 16040714439) (lf 1112510064977739808) (lf 16040714439) (lf 16040714439)) (node (lf 8855504637150434525356) (lf 9445804943405474496604) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375461))) (node (node (node (lf 900812294652559497) (lf 837755301926486044) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 483379) (lf 8486529180390187106332) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 5903651734897633214476) (lf 68725987057749) (lf 68725987057749)) (lf 1153058410315284712)) (node (node (lf 88520954929289) (lf 1135014320964337722) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557138461) (lf 1080969476167958586) (lf 3557138461) (lf 3557138461)) (node (lf 123710025212065) (lf 127556503011396) (lf 123710025212065) (lf 123710025212065)) (lf 70926889590881)) (node (node (lf 35736342732825) (lf 1135043458626453624) (lf 35736342732825) (lf 35736342732825)) (node (lf 8486466154191170060422) (lf 1112477078286237708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659625) (lf 8560289137286418513952) (lf 128108608659625) (lf 128108608659625)) (lf 3359031)) (node (node (lf 1333122668064743432) (lf 7084252369413516525592) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 14698569875) (lf 120958292295760) (lf 14698569875) (lf 14698569875)) (lf 9372026984762366017742) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 107212585435160) (lf 286739) (lf 286739)) (node (lf 1342130966965370924) (lf 8412471988117571960860) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 118211661586583) (lf 8707493781512778776584) (lf 118211661586583) (lf 118211661586583)) (lf 2007251)) (node (node (lf 1812127763) (lf 131954482855966) (lf 1812127763) (lf 1812127763)) (node (lf 1368215) (lf 1035937876733116456) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811278492) (lf 8707745985290935238668) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 2072701)) (node (node (lf 1286173) (lf 125357748936804) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 1008923977697722454) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918533) (lf 130856648556636) (lf 64328745918533) (lf 64328745918533)) (lf 141304224686273)) (node (node (lf 123708011454621) (lf 774711504548495400) (lf 123708011454621) (lf 123708011454621)) (node (lf 1794253) (lf 1466448) (lf 1794253) (lf 1794253)) (node (lf 893035) (lf 9445777908613570691140) (lf 893035) (lf 893035)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 117660831580246) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 6862999529118679597084) (lf 16040452263) (lf 16040452263)) (node (lf 8120967193) (lf 8117288043145546956808) (lf 8120967193) (lf 8120967193)) (lf 7852564565)) (node (node (lf 14295670941) (lf 131954482970668) (lf 14295670941) (lf 14295670941)) (node (lf 16711688377) (lf 7084387488397454164012) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194702) (lf 8707863078881247084556) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1153060609606975708)) (node (node (lf 10805813389) (lf 1135023667417153620) (lf 10805813389) (lf 10805813389)) (node (lf 1153027620231119008) (lf 1080990368634028116) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 8707583863400931000346) (lf 15906676933) (lf 15906676933)) (lf 3227913)) (node (node (lf 15369347235) (lf 131953073455150) (lf 15369347235) (lf 15369347235)) (node (lf 15906611405) (lf 16577822828) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091627) (lf 1153042459476590672) (lf 139104396091627) (lf 139104396091627)) (lf 3178845))) (node (node (node (lf 1188972293469052934) (lf 109961364463640) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12953395345) (lf 1135017067730141212) (lf 12953395345) (lf 12953395345)) (node (lf 14967087323) (lf 9445804897225986129928) (lf 14967087323) (lf 14967087323)) (lf 2040055)) (node (node (lf 14429708439) (lf 131954483036212) (lf 14429708439) (lf 14429708439)) (node (lf 3959857197) (lf 9298167914032467279916) (lf 3959857197) (lf 3959857197)) (node (lf 70925010329633) (lf 108862389141536) (lf 70925010329633) (lf 70925010329633)) (lf 9445881521099734106334)) (node (node (lf 855771900802187414) (lf 1117018065000661092) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1026937276696404162) (lf 1466487) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076843046387410583718) (lf 8191237162221244547104) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326241)) (node (node (lf 15503532199) (lf 139651399680126) (lf 15503532199) (lf 15503532199)) (node (lf 184724396580942) (lf 1112510067393658948) (lf 184724396580942) (lf 184724396580942)) (lf 1957999) (lf 3457383))) (node (node (node (lf 147336437276676) (lf 109961632899100) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466531) (lf 1080990364875931676) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861204) (lf 8191048000041778364428) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1153058410315186360)) (node (node (lf 101715631349897) (lf 963877535526600768) (lf 101715631349897) (lf 101715631349897)) (node (lf 11658630516849915559964) (lf 131954818629690) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 123709958095008) (lf 13288210502) (lf 123709958095008) (lf 123709958095008)) (lf 14167680482238421467232)) (node (node (lf 10625756967207516225564) (lf 1144052856904466556) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 128106595147913) (lf 1112510063635562508) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 8781713116566119088160) (lf 128108608430249) (lf 128108608430249)) (lf 3522871)) (node (node (lf 11342766217) (lf 1008916277895102488) (lf 11342766217) (lf 11342766217)) (node (lf 51132995625029) (lf 130853897093200) (lf 51132995625029) (lf 51132995625029)) (lf 9372026984762097385646) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 107213659177000) (lf 1204359) (lf 1204359)) (node (lf 368653) (lf 9297915703657241051164) (lf 368653) (lf 368653)) (node (lf 1108003719927611542) (lf 87970057289736) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023635)) (node (node (lf 10403111059) (lf 954870334661230632) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 8265096200508301541416) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 8560181039900245147660) (lf 69825498701911) (lf 69825498701911)) (lf 8658067549)) (node (node (lf 1946378253) (lf 136352864755832) (lf 1946378253) (lf 1946378253)) (node (lf 17114325151) (lf 1035953272043389028) (lf 17114325151) (lf 17114325151)) (node (lf 15638241507) (lf 130856782774366) (lf 15638241507) (lf 15638241507)) (lf 141303956119745)) (node (node (lf 123708011454609) (lf 783720902826508332) (lf 123708011454609) (lf 123708011454609)) (node (lf 1794255) (lf 14765416540) (lf 1794255) (lf 1794255)) (node (lf 15906726115) (lf 1044943972181082182) (lf 15906726115) (lf 15906726115)) (lf 3260747))) (node (node (node (lf 4764803079) (lf 125353990381668) (lf 4764803079) (lf 4764803079)) (node (lf 12953444525) (lf 7822257242551085383708) (lf 12953444525) (lf 12953444525)) (node (lf 1549304248956272664) (lf 9445615746041636225032) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16712114389)) (node (node (lf 116560313417874) (lf 1144021519279570988) (lf 116560313417874) (lf 116560313417874)) (node (lf 1531963) (lf 900825490133614636) (lf 1531963) (lf 1531963)) (node (lf 9371954918370892693662) (lf 9445804899425009385484) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2089087)) (node (node (lf 990879889489084556) (lf 1117010368419266646) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1614019) (lf 1080990369439334496) (lf 1614019) (lf 1614019)) (node (lf 61029942616135) (lf 8707745992987516633114) (lf 61029942616135) (lf 61029942616135)) (lf 3195149)) (node (node (lf 15369412777) (lf 109963646206010) (lf 15369412777) (lf 15369412777)) (node (lf 1695823) (lf 17181892736) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 1153051255569743952) (lf 132507057823917) (lf 132507057823917)) (lf 3342685))) (node (node (node (lf 92919001391241) (lf 1008913529116033048) (lf 92919001391241) (lf 92919001391241)) (node (lf 864786797510852752) (lf 8265105201110486532124) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 14967070931) (lf 108861046964236) (lf 14967070931) (lf 14967070931)) (lf 2039929)) (node (node (lf 18143619768329) (lf 878307492936286266) (lf 18143619768329) (lf 18143619768329)) (node (lf 8389091373) (lf 1080987067548958766) (lf 8389091373) (lf 8389091373)) (node (lf 70925010313297) (lf 127554087092256) (lf 70925010313297) (lf 70925010313297)) (lf 9408965512754617893054)) (node (node (lf 999903581552459926) (lf 1135033563021803622) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027664488512300269574) (lf 1112497968739041288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500755045) (lf 990879885126402080) (lf 66527500755045) (lf 66527500755045)) (lf 3457321)) (node (node (lf 15503581351) (lf 131956428898400) (lf 15503581351) (lf 15503581351)) (node (lf 22549364817) (lf 1071964475467087940) (lf 22549364817) (lf 22549364817)) (lf 13503584176538450182222) (lf 3178861))) (node (node (node (lf 95118293082253) (lf 963856091493089308) (lf 95118293082253) (lf 95118293082253)) (node (lf 2007221) (lf 1144046257217454108) (lf 2007221) (lf 2007221)) (node (lf 12839492374438441811996) (lf 7231844329804901122060) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8523833435)) (node (node (lf 50031738724379) (lf 131954483134528) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 9298194943326812946490) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 129755660517446) (lf 6913040483) (lf 6913040483)) (lf 141304359002361)) (node (node (lf 106113677910173) (lf 756690508969213980) (lf 106113677910173) (lf 106113677910173)) (node (lf 1044945627757707400) (lf 12013748250) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899561) (lf 9445624786226239815748) (lf 136904835899561) (lf 136904835899561)) (lf 3375425)) (node (node (lf 1384585) (lf 9150539907251877609496) (lf 1384585) (lf 1384585)) (node (lf 121510330785989) (lf 1112516666208354398) (lf 121510330785989) (lf 121510330785989)) (lf 16175194349) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 102264246198330) (lf 1335435) (lf 1335435)) (node (lf 1417357) (lf 900814493943431196) (lf 1417357) (lf 1417357)) (node (lf 8120885333) (lf 120955406614536) (lf 8120885333) (lf 8120885333)) (lf 1859795)) (node (node (lf 12147957907) (lf 1135014319756378152) (lf 12147957907) (lf 12147957907)) (node (lf 8120705081) (lf 1080989266169593896) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 999876089399083020) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768221)) (node (node (lf 51129505521677) (lf 139651400097918) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543137) (lf 1117019164847833190) (lf 4362543137) (lf 4362543137)) (node (lf 134706081112293) (lf 140753058660456) (lf 134706081112293) (lf 134706081112293)) (lf 9482770506746634698944)) (node (node (lf 1335331) (lf 1026915282704957484) (lf 1335331) (lf 1335331)) (node (lf 1925315) (lf 16577708126) (lf 1925315) (lf 1925315)) (node (lf 1941613) (lf 9445723866517553774662) (lf 1941613) (lf 1941613)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 16107724944) (lf 11208302727) (lf 11208302727)) (node (lf 12953444497) (lf 9371783744745506291740) (lf 12953444497) (lf 12953444497)) (node (lf 8255152219) (lf 1152996279988125704) (lf 8255152219) (lf 8255152219)) (lf 16980549813)) (node (node (lf 5838725143) (lf 1116999921649516590) (lf 5838725143) (lf 5838725143)) (node (lf 104466155454618) (lf 963880282963492908) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690051153) (lf 10335420442) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985967)) (node (node (lf 52229017165851) (lf 131956428505155) (lf 52229017165851) (lf 52229017165851)) (node (lf 1613893) (lf 1135039062526099552) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 8191345245313766752282) (lf 128108608643271) (lf 128108608643271)) (lf 3326221)) (node (node (lf 125356406538402) (lf 1116994971833925690) (lf 125356406538402) (lf 125356406538402)) (node (lf 6375989319) (lf 1112511164086730778) (lf 6375989319) (lf 6375989319)) (node (lf 139104127590573) (lf 9445732885811436437596) (lf 139104127590573) (lf 139104127590573)) (lf 3277151))) (node (node (node (lf 756688309946753158) (lf 1135014318682636312) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1080969475363504272) (lf 1080987066340999196) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 16846119067) (lf 127552744914956) (lf 16846119067) (lf 16846119067)) (lf 113643749955258445950943288)) (node (node (lf 3825475609) (lf 1035935129162006586) (lf 3825475609) (lf 3825475609)) (node (lf 8389140533) (lf 8265006135112823734324) (lf 8389140533) (lf 8389140533)) (node (lf 6510223393) (lf 108864805060676) (lf 6510223393) (lf 6510223393)) (lf 70927023841345)) (node (node (lf 53328528793629) (lf 138554572824700) (lf 53328528793629) (lf 53328528793629)) (node (lf 127008023044231) (lf 9396215820) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621361843598311524) (lf 8560280130087163756576) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3309867)) (node (node (lf 57728185999369) (lf 131956831551590) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698586323) (lf 1112510067527876678) (lf 14698586323) (lf 14698586323)) (lf 132507192058031) (lf 3309933))) (node (node (node (lf 918828891648401546) (lf 131951865454620) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1564857) (lf 9371720695450234617886) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 8560009903114404757516) (lf 139103322218709) (lf 139103322218709)) (lf 16980599003)) (node (node (lf 10404369013426366930962) (lf 1135014321366990912) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228341807) (lf 1080987068756918336) (lf 4228341807) (lf 4228341807)) (node (lf 15369789603) (lf 14898937936) (lf 15369789603) (lf 15369789603)) (lf 141304358969569)) (node (node (lf 123705863954585) (lf 109961632940060) (lf 123705863954585) (lf 123705863954585)) (node (lf 745551) (lf 16577200160) (lf 745551) (lf 745551)) (node (lf 132506789159081) (lf 1071964470836330564) (lf 132506789159081) (lf 132506789159081)) (lf 3195205)) (node (node (lf 15637749897) (lf 9150593950447406153752) (lf 15637749897) (lf 15637749897)) (node (lf 14832804037) (lf 1153057309863182440) (lf 14832804037) (lf 14832804037)) (lf 16175177961) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p29473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x344278fc27503753c761ee86248fbb1f742d547ef8fde181a78acf1501fd3c6e0958093016d3c6600c81bc9e2f0ffc29483509e2b003c1084f13800a0842788c11318d53c3e19b83711d0d3bee19b8efa9e1b00bc28687249e1713542384f0981ba013a783c13f099203740b64f0586fe0fc41eb84711e071ec43cf4f018f3e3a0a3ecc7d90ffe1e7a75ac4d9023e3ad277fc02f00a33acc038404f80a200040274efd87e239423b5c0690ed5396e701850d1cb53bee1ff83509df30ff41fb8eee9def0cdc1a84e138186384a77ac73b0e9a05ca72bc6551cad0b0613682c09cff113c73f4ef38f4e1d3e3ba874e9cab195472a4ef19c3a1a32777c59d0b3618926ccc3bb19e536566d18d99078636526d1c3bd0776368a776c13109153bae034807d876201f2774c0d501653b9e36684b49dcb1b0c2f64ee389ce386e1d48e1a9dc31a041604edf867a189276ec4c91db703740b94ed9898211ca76bc0ed05293b5607480609da7089c10647718fce1dc239fc7750e7d3b460b7874d8fce1d323d8c7ff0f61105e32a84169d9f1e7c766c4df07ad1f763ee8dfd08e53b2e1c082270576083a763c44f0d863b1a764c44f1d8f139425a4ec589ae0f5a761c4e307ad3b0631e86ac9d7f04842394ebd80d6024c7124ebb80563aba75cc4dd07ad3ade08e80729d6b01cc759c73f0eea1e9c1eb4eb1805601c2757c3811d353ab632a865109713aae1c7838b1d53195432884ae9d4f07ec032474180de1cd439b87fd0ffe1d0439680fb00120132331c6630c493a96015804c8e8b1f9c3a24ea38bf617b2750c4df18ed3a7e2688c5a9d3b01041b683649d373a440384e998d36087409185ab1d2f378c0394e95871a0e4c749c27104de00a2748cde30b553a3e26884df1ab93a3634785aa9d170aec4cc4e898f4e1edc1e7837f08e1131e2638e89098a13446df4e89898e36bc25e8db2898f131c26e84d31b553a1e1d483ff06953a160e38dcc9d0713641eb4e819bc616a23efc7c10fbd12de1d68080896712dc1cb84b292db032c20a47f78ca20c443fb46d38ca21b4a480c6810d590afe13682bf035a23f6049802891f323e44b688fd0db624024b6c6e30dd225b273fc4e7091d39f60388e7b8e7e1dd43d383d08f371e6c1c44e79866200bc1e783431cef1dfc3cf4e75805e39ce0388e71879e39be39f87750f4d39b615580b08cd7193c33545db8c9e176a735c0710e720134397c7f50e5d19be32782af0af619ba734c64f0cdd399e733886705ae218a733c2d905da228a732c7ff0fb137ce3278df29cc70acc6f94e6180d60c24067814e9cbf0a0c13f814e9cbb193c15886688eff1ffc3bf4e5b9c1e0d1272ccde50e693946198802f1ca201ba2edc5810bb5395e0678e5587ba105a729c33100e239461a18e4f8e7e1dd43c34e4d8c7e02da725c1cf0a9d38c632782b11c6115de32785770cd139263278e309c8f186c3574961862a17aa0a9c63b02a524f649e86e112c137be0f0827b1bde1d42721c3111c853916328867b0d9d1fae2d986b08eaf1fac3ab4e4380d637661368dd89c8316ec3584e3f8c761aba71ec06b1c6709b47194e3b8cf61ab20a9c5b30d5905460a8828b02a538e631d85b30a6618643554e378c7e1aba71ac63f0cf61aba719c305057d1f3e3f587ce8fdb193c31c82ab0cd11ca639487ed0c0d200e27e854e8fef1a1c36947678e521d9c13d47798ef21d563fb87548f97200c3e54e318c6619a2717c61d052938b633d86249bb708bc14a496984da376a4b2c26d0ca21a1c31248f992ca25a436f88f89c571f2c40187509c53086c2c785aa9c4f06940ed4e2588aa041a711c1430282042c35ac26d0582184c14a46b18d6a182c3584e2184da1a041624e1f8caa031c1ee84149c3b09b415f4b4b8c7a1aca3bbc2f9064609ec6f78776952b193c54a4b498ca6074c280854c96072c0c5a486df1695386e09883ff091501f6099807c9c331c1418586d29c2f04bc70ac06900f9384e156817d01e11f56195832705291c9e39387d49c2301a411283b300fd383e3ed87818fea1e023b5c3b1026a01f23b1c2af0cdd08b6116827b0ec61fdc3b5436586720d92706c64f0bb52a6603483ad00fd176e158866e895b19542ed83a707c612b4342841505161b4a403c60b0c3610123b2c21f00fd1af632483030d7a08b440387eb0ec927fe06380f093f7073c2a849f7856219b24fac9f513ee27ec20e89fe952f0acc3374a95856619b24fcc9f91532107c54b49f9884610a454a49f593e627e420f89f493e7108c21489f29c17075c27e854c9c1318d4333475b8ffa1d6a703c3310e6a1df41a183eb00ea043c2484e058662143401683448e4b01c439c87250f020d12701c50d0b513806152832e9bff1cec6fec7e70f691d7e393875e9bf703a40584df988ae18923aec7ff0eb937de22d83a69beb00dc0264df38c6619aa6f8c8010fdd1e263fe87889bdf200c3b34ded860e08ca6f5c1f700c537a63ad87fd0e69378618b867b1bc1379e07382949bcb1ff43a04de38fbe1f0439e4de18ca212ac37c86d2813b02740144ddf879217ba6eec653039e0a526edc3111bb31a1c1614dd7835600a26eac3ad0699374e156819101e12d1e0eb855295472d1c2ac8aa29ba3073c2a64b35966a155c59b4dcf818e10520f8c20303e20a526e6c4f70a71) (ReplayFast.packedGroup 6 0x2ca808c4eb091d403e1e0853706a940367278344a0171664804c5970c49401e044852f044207dc0de80191df540162058356a0071cfc3cd50019e2218942cc83a69fff14847734ffd866e0eac1d34ffb900617aa7fcc6b90ddf196c3774ee98686012c1f58ee89fef07740264ff5875614847934fd787563f5a742c595078e17cc7424ff3855619aa7f8c09507d13fbe01181bc9fdb08841304feb88ba18927f4c3af0b863ca635486a11e223ca43124fe7844207e47f2c1bd004602ca7f1c5910ed93efe2ca82211f7d3f862978ee69fbf002c1ac4fdd8d4618927edc3af0d4e170a7ecc3ab06da3f5e2978f269fab02247e9c0e91f59379e1108de69fa33cac0394fcf810e2a661118a989f9b1cd403a4fcb8a5e3bda36bc3110d0e1b5a7e4c6f70d5d3f1e1c583990b8d3f161ee84149f8702bc0e14fc18b2a3efe2fb85c69cc716542f985c69bcf17dc04481f704b63d54130822f1cc603be0778de69f7b10440694fbb8e7e01ba7dcc5ff1f6f148c2e34f67833e3d9a7dac1f7037a070c00c80a900bd3ece31e86ae9f630eac2ff85210b8d3ebe0ff805e9f5b0db402080609f571b0c25742c38d160b0a7d4c0c9019a00a27d3c68f0b5914e629c850f1f313e962a083609bef0f246fb4fa39c3e0d8a7b6cf6d06891cae395878906ad3e867a9805e9f3f087c03d4f9d875a385229ec1a70a793e6e00b80191ea609d40df834901693e663e487cc9f2f04947a34f958c36105a21ac65701aa10d27c9c089040a097a7c8c02f1f1f0fc41a14f8d834a00a27c5c44101f93e261fd86249f0f0cb42fd825e9f0b16ac7c1c38708e53e060928da29eff147429886249efb1b0c38f4f7b81ce07ba7bccde5088203fc008876c9eef14dc1ac4f59856e08427a3c093020d3c361928f589e0b00ac0374efb81d2017a773c3a91df53b8601783429d8f163c3b64ea586d63d12742c5410bd5398e7ac805e9c47038c07582949b9b0f1c1b1453d8a2e14f42814da3812602ca6cac3ff0752386c1a88ef708a2114c28e862493e71a1c18882c0840315041b241ef83de080414a480b87523c9a404c02b1d4917860358e22895b1784256480189a23c123ffc3b91e8d1ff61dc83d08feb0cc478647f387923b9a3f8c64b1d091d9603487648fdf10bc4f947e78c96373229dc64b0a7514e6325853886870cc41a1434186620d021a2c3310689197e323865e8d77192435d435586660d521acc33306b11f4e2ab8b2086af0ccc1ab47c384da3b823bdcd950772368a3bac3c91d8d1d663bd87588ec31dd43b047498eea1d2227dc7ff09f51e4e3ff8792889b1f0c22647c990021fba3e2c8010f911f063e0880a8ee71f043b947b98fce20223d5c7e70f551eb63fa87d28f531fd43d4478d8fea1e323b6c7fd0ed91e663fe87b88c0f1fcc30347978fe2181a27dc7c509f511363d6844c87131e5c1c447958f2a0e223c9c79307111e463cc83888edb1e441c4427b8eda09ea3b4c76904f5392e3278e62896f01a425b466f8e2a19ba4b6c6531c9515de1f2896c85630ac42bb48038ca6200a70cc6511c3138960358e24952f193c54b4e098c9e38223b1c64f0ec527de32789f69c17194c70549fb8ca627ea084c06b021104160358104821701ac085410d80d604321b4c33906d10d8619c83608d9f194436742c584da0b1236bc6510dad1b4632886d0820f01ac08343e986760fa2040c069010101ee034807a8cdb193c33646698c9e19a2333c64f0ccd0d2e19b834a8dab194436a454f8ca6153a5a3c653168d154e32985528a97194c2a54dd18ca637422a6c6530a991546329855086cf0ce41b3436386720d8a281c33d0a050d3e19b834e80ff01a403f4dcf8caa373a209c6550825106e32a841a882b195420a44198caa10621a8c33706a1375619b8dd49eeb0fac24547bf8fce1efa7b9c54903b53dc614a80eb1edf09d40584f6d8efe1cb27b5c1f903790d461d483fd0a620d427b4c3c7074d3c462298f109ecf14140de4f65811201047b1c0e91ec307dc02f47e987160e5c24545258f821fa228ac5150a4a18927afc3a9069b0cdc1bd834c9e2f0ea419b83531e2e3a1e19b8e869ebb02247adc13101d2067239bc7ff0e6d3d260748f489eb30ca47a947378e6e3d5a7a9c03d1ea53d5e10d80709d0f0dec7434f55864a08c412f4f4f81123d3a775c0831dd53d4e01f82949e933d24059407d80d2021c03e4ea59d4a012c1508dee9ea3086c03a4f4f826203a41ff80b303ee3d227a6c79f0ffe1cdc7a5c21b00e53d2600b805e9c5738ac0f04f43805e3d0a7a3c02b1e853d1619b8e868e671dd43994f439cf601ba7a0c20500cd3cfe31d86ac9e7b1a6c2394f3b806e3a9279cc03718d937c613d86071be21da279bc2ad01613c4622886249b63003c07f4725805e1c926cacd95077e0f046d84207840e0a52694cd29023a3c42694cc79022e34a279ac75f0e8d1dbe13d877b0edd1d0e3ff87429e67008c05a4f318cc21c8a797c3750b093cb63968f2b8ffe1cda794c33b074d3c9e19b834c9e4b23c448186e111f51ed63da87e70f0534fe69f8ca7023631ba69fc117024634fa791c6850da534ae34d85aa8e8300ac3a042c384da0c3c1614c6d81ba012a633cc67023a044c0908c6c98cf34ac091811b18cd34ae63d81171a551f761c0837f0d361f72790c6950d36)) (q (ReplayFast.packedGroup 6 0xd43b3515f9e6607028aec05901e1456e160810aa2b3138c759910c9ce339c40375157822244327d2c3c71f494556156832ea2a7031c20b5151851609fc07849839316260420f89829f573eac025502f821640bc083514f8772453626f83cea29702d48a4c023037d451e26683cea117422c02f514587523bda523c41f148d02860508028a28701742bf837aa28310543f74aa5834a0e741d1803f0051287617082e705aa2b6250ccaa5227e28641638a1ca27f2a9416582d1154d44f611090fc955f340c67b90a518492a9650d8aa505ba2aba798c6a51e613db67b68abb155a0b1c55a4f6d9eda2abc1698aa69edb0b3416f8aa4818b00b47b69138818303140608028a27704c41ff80b6a27300b40255137805e01c289ac7450f45407e2868344962317d487e45138a263c424f8c02f203d27be065802893db27b458889ef084627c2588c427084a2c524f6cb0f13da10bc5884777838a1dda899c4c522630eec1ea50759cee0f42729c3a1071e17d42e1462b8c5641d2537c55b14dd2cce0178e52965b0e841cb8b2b8ca619442f34b29898a3452540c04306c929362b6866c93eb2bbc52680f515011fbe4fa87ef165210942108b2c96532cac2158b328fdf10b43f78427165144be2b28802a13302e4059826b213144b65488b190aba2c82895c58d077a1db2894c58d1d313a8e3618ea2a17742ec1e95127888211ca892c3bb2242448e3cf911ea24310f41dd879289271ce479587810f3e0d0c1e783eb09761236246838f0925447e26883cea23b00bc866511b9bfa11da748ce9100e944660948e2488eb1ed423a511786861ed423851158b1e0842889c03706ad444626883f1079e443e73b8342a21b00bc037510b9e060f4a836c3b320d944260dd81bd0ae21fb22e6c6d50d9e09fc305866a8b0316044fb45c58b8a0e442e64e1983ae15323bcc67b094a38620e8c0291d26074414a43238ef20c8a883c67d0cfe0e9a882c2b301e1440e2da8573068e14ca880c5570fcd43fe00c81c096370dbc0208200962f0ec4099848a95271c8438f863313ed1c9619887248d5719ec37c86aa951f063c1974a8d962e2a4c547855715192c5e58d855d0ab62c5a58dcb1f0ab22c6a87ec5950b9143ee33d86d29db310f476c472d8e723cac3c0872d068943e622783c9074d43de1de83d09bbf1b0c6ef50f5806e43ce7bb90f1a15e1ff2877c21f010143b608f90ad216d43ae26b83cca1d31a3c244503b8b161a3c2e4478b834606843a9472d806e1cb43c5804b009a0d64150903aa05b165481683a6a0df41bc7a3475383c21d4c28850e78742171a3e2c12908aa122a3a9c7c50ea543961d0848aa1c713947ac50e1826a020286fc5990b2e43762018f88a1b7110484150d982563d1a86bc52903f23bdc10f81c3015e020286ac4df1f5631b2869d0cf1cde42da868c73f1d11433e01590cd823e01ba865c3b909be3ce47d5d0b5079d3d661e48faa9e271d74795858f04361e4c038843b000a3d6408540f78eba3cac2c7821b0f2601cc03880f71e25432609281451e8d3f9e2918fe6a18f193c2c150098b9a171c33e90089fdb07e47f650c58d4e13ac24790c38742170a860cf2b21821e7c1e743fd8b32165c1fe83f70c49430601b87350e721e24397804b084a0d5a85fc32d04c142f63ef85a8a1771db43ce50b9810e385a85bc4d9079d42d639987a69beb37d41ac50b38d4e122281fc52f207d3d7e2978f5ea1631f0c08650af8f1a1e82856ce6f00dd42ae7818476a153163c853c5a90fb21ff2852c02b21471ff47378070a14311043c94df58ab237d2753c0ed1d4d396e1988e5aa13f116c0aa509d810a3e7a7c7c02d1f1d426e2ca85eca10f3d148438ee6a133024414a5097801231b284ac2270bd5424e1bd8dd4a1230b0434483a6a11f1a3c2e5508d8052028c0e0508b802e02d2844c4fd0c49421e294837aa10b116422b90689e1711047854ee9805a3ba278dcf1b037212da841c58f0f253fd61b88ff4a10304ac83e507f826a41f610f84b6a0f7000c79c50798b1e083283bc10b204a041a83ac29b0cbd41ce247848b0c7a19f431243118d0e0c4436850718636097a837c30f021541b6042822300fd41ae042876488bb117c22e90698a3214ac3125067883a0d5a832c529037d3c2e1f88f0aa0c70db47a25061819e1062103c1f3040d3dbe0768f6ea0bf111c82ec3c30ed940368068074a0b70fe48055059884205b21f2c3e5082d415e09690558126042a395cf39006e0efc205872aa0a70e9c0858689058141463c3821b0e7e01c2827c095209b10341f4504b843616a2824c44f074d411e0d88028a08b04fc22380faa0470eac8115043871e117c22e90419efe3bda7bbc3c11eed40fe11081c2a07b402c1d3503b838e38ac3f8503981da3d4a81bc019037d07963b3875103c937a62c7821b042237a40394f2d9e5a3ce27b4c3391ed1368e0968da2a06b07dc032503381ca0a52818c045052940be18782c09bef01ac1d785950be60f246fb902d867a3fa2815c58d0b5140a61d786a908021242813c5951bef01ac6fb5025861e1f0a811c52f1f7d408615480f0a03f4034037501d805e3d5a80dc21b0fe908061e38200a0330ecc11280809ed316547b44ff38c723fca80bc10b0306123c0a187c29e8302247a050158816403a809c0b10c8a) (ReplayFast.packedGroup 6 0x389279ed1e50f5e3cf2945c45509214a262a18e26894704fc22384a2a50f044c1c45285812604ac059528388aa0422940c45b23b545fe8bf9146a4ff04740b7505788aa415a93ec4db064205ba93dc26b04de070293cc1f504ea070a93bc0311fee3c6293ad1db026d49ce19c8377104d49c61c783a10b91351608b81231a8945ee1d785c522f6172a937c1231ac549b61ee8404a4d70ef41ea4e4f80ea393c1a15191805e045c15d919100e930b6220843d185936f61de83bb1b7930ee1de83b9187549a625f84d7189535ae25f84d71ad5499e3298368a4cb0dcc0315001875e4002931c3af0b860e84244522d871648b2930c3b91beb00dc6fa5227a44e451a92fc3bb24bb111c3b6505d887a164482e51758bfe45d292dc0371eed4966223813f01f9495e8f98472a4ab09c4136810a8193032406180b0a4a713342718dbea4a300bc73e524f87e22cca3b8c0750ee20bba7f5c45f1fd549361a18e779cee0f5a925c38f0742172a400d11d023e3cac3cf8801216d49261f88476a48f050c7c68f70a48b0ef49035243834a06f2920c377151948fe01381baa47b0e2c1cc85caa47719540678294a18f194c8634f43877a3d0a89fc537227d48e608e8f42a46f47943ce5235868a39dc8985199819646627bdc0891ef5461610b82f29ef3046c7bc5167843a46123bbc29d0eed44fe1e19166943b287489f5223877242da862c3af21893c6e78d9230a1d70ef487551bb805a31b28c7c2212445435e220918e88d3043c234438389d246ea009c01307053fb62ff8fec951f0a945474fbd875a435a7dcc0431f7913ee1108fb8866b0cd427d45ef861217ba526c6371499441606391048fe315643f850e187624382919c7091c9548c61d68ef6a45f031c72a453d8b3614f22bbc6550aed0ac631a82b0a45b0e642e4522b8b220842914c3d1244f39dc1a251918e7a16448c85223875e08142ff852303863efc0de81a5034e171435392270032488a913c36f0aa648967f98582a44701947258588a4430d1473b90f688cb11942d3521f887a128a90dc3eb24354666063840f233148763218532a43703a47c0496192c2179a90cc4fd0ace374290bc4e709154856294834e9eeb3b847ba910ca42702148f74ebd825a3af2908c36d1e4d483e01b9138a2f30ee48bc4f7ba41e01847bd8062a41f00fc01e80ef03de019a906c4c908160efc251520b856619aa737d0b71cde46d2904c53713bd481e0179110a11f402c8475205878a0e9a901c3cf2403420c3cf51ff813e00a223dc47b074d451e1dd9146a3fb0da432b8407086d47ee21e8472a3f3047c77e4edf86763b7a8fbc02d22213ba60188ee8a3eb08942e551f386fe0f3a8f8d1d70b5147be1d68764a3db18dc33351eb877a47a61e887378e6e1e7a8f3c21b21494796199843d077e1db2864c45b2191478e1d58ef6a3c300dc80251df8f1240128eec4710776442a891cf051e56448a7e5c3ab1f950b0e1b6834a8207040c16151db812604328ecc43d20b9475e2828ee68bdf05f48aa45e98bde0e642f451d5876602028e8c09302093e3619c80451f1940161df90049d2f021c708494b80d601a46334157819e055a44cce970b5920de41b894b23a222624a5c94b003e07740de51d38afa06fa4a5c837049a252a8e8c2531295473e0358e1d058a09fc305866ca39b15f470651cb8e160abc6f951c9890a13d28e3c06b057632e28e2c01f238707dc0de513d8c66199a730c3150da936c618685ec84171d6c6f2820f04160e1c6d8495b80d605441d1839b1cc21c4437d84ae927b24f44ad49458bee44f2496c50513e1248e31c892286470a7419181e092470aac33642f3822e0aec03a82f30ee31dc439d446d874a0e4c11085c888d70da41b9446988d22514236892288d3470c234846b1259470e4398467110d1e563c08794a3830ce419d9152906320d44188028a37f1bdc6f951bd8c6e2a528ddc6c7029212d28dcd16900e546de3cf87fca36b047c039519da33a10ca8d9c0610afe017a8d8c1ed235f151471351ad805646ae0388f2b0f3e43da8b0c03322c146a60958e14a34f1894777833d21f13b363d08ecc9e7700dc79d87fca34b010403151a3857608427bcc2bb0b223de28d0c3bd09ae1a5c875919f9e0611ca8cec7a90f41466e54b89ca991f085c6475199a0261014059519780322d241b2519580820d928c9c4fd0a9542d632d89ca9e7742d402643858ffa42d479d4383870600441c2918f05761d1c8c8c75f0421463e15d811b01fd050604b8141020d46360f581a50375462e04880e5016946260fb808904c1459e2c89166a30f14b428d8624a26312fc89850e7871e439a8c2c69b0b1a3a428c1c1a51ee114ee27b853a9beb00b43cf879d0f421dfc3c4872f1bea0d1283ac3bd07a53c8e2ca83af21f23c8c1d34e63a0ea407a3c8c5230766089473143898b1e086415d83890f221d143af80ff001e44528c0c441022a03ea79ec121098610f479e517f8fb216a28bec02d068545ee1d783a10b5e12428bcc03706b145de34785a69eeb043c7ba51758a4617128b9c4731f773eec3db517188b6103404d83e8a2df1ecc3c083409cb3396403750b3889e1394859516d86d63f5a818c043206145ae1d6834aa2d339bc3fe51678d72175a1eac4dd07a9459622783c5095d458e0428374a2c3))) (q (q (ReplayFast.packedGroup 6 0x163c946524788aa050492352258fbe38a2828c725166614141f59225229536b6757833f06ea09a40178d0720a236b42fc8d05266b16345c98b8f01c6459c9978cfd197e491e09892469b5b09a4683802f0d2a2e4c5c780e31b5a34142c691671d2233f40878117197e491e03584551f2e024c9234dad81c603ac0fc8f550a8236b471190311c4d414682885f91a0a1634946c2691a0e4cd43c287df25194cd6017834307d63e0465f932f8d2a045c748505184d2341c34a802f20a234142c685ab1d221f6c08b8781197e0d0c1f58f80a0a307e401785410b1e383c28285831fe64afc0df878700461cfc82880b09d5f09a4599932f07d60fc49988eaea6671e7c73292b6a663137477f4eaf805e344492893050d1e3aba997c4bb1dfd4cb61ad87eea34b15142c15185808237aa828c10f00e930f632786510e4109a661e8269203f0cfc80ec0e9011207dc746cf6100ce01041b94ddb84363ac261ec269203a406c10d924f187936b67aa8dda987b30f46d68eb10e7a2ccc3ef83eb09d604c42c78e8d09194076134932d203a46948288269005e407c1a183eb043a13ac0178131260a1a3c99780b91f0209cc8c28cc4a65f05ec3ba930d1a25469613491a5265b086c98e51a5a0a2469480ec7870e7e4072995c58f1cb546962fd8269065a00bc80f834307d6086c2758131260a0674352930d152a4a94689505184d200bc82891a4a64f43dc687531d8fea00bc8d58d1ca6030df44e451a5805e407c6118f8f1a15443e044836f00823b52100c603078e15041008a81264607c2100c60304013e4e7f5810c9ebb443c1e84f31850208ca1c1c36f234909a610d930109d609a419683831e623d7460e4f3189d60cb4134802f1eba4c9a1c1d30109d607e41348603065a00bc1c18b8f172630740448f931eaa089c117820b01de32fc094819c870714f427581f904d2180c196872516664c3428283eb218e0e0c0448f931eaa08bc98e86651e614ca60778fa09e6303a40989098870713ac301832d1e622d4c6108f1102621dd495283c91eb20e0c245866524760e442a1822f0bd54c0610d82690c060cb49809324a64f46ac6135325a49e4c928b3c12322cd4c960178c1f1a1e3e4c2c682270416330490d83430f0a1e1c3ef875f0e7e38a410782d900e94c06134860303f21c945998505218e0fc415ec3eb183e2e5c0448f5501d2452c13a8fa084d3086c992930116664c9c2aa802f00e2173c39687390e5e1cf43af87250a12143c59986030b1e4ca4113820d04d20af2994cb3307e233c498685411bbe342215ec20d041e002c0d082bd0096013415081e10ea20fc45cc83ed0e514c9e1f88cfca64b086c99245278a4e18fc0e15325a60200bc99291ab16660fc46875325a602493c67e530184364c02100c3c70a8208042c38a81008a199414a932384621b142f453218a0a4c7e0fc85888e5b00bc396530196660fac01780710e7a1f7c275930126094c7697c8720a63700bc0388f2b0f3e1cf43af931921ee163c107820b056e415c6645319805e34142c6820f04163f3615b9057197d082e15d811704163f327bacf2b0efe3dd20e8c1d503a14c5e0178489091e0fac0878e4ea62b192432585d6a51704b494552bf805e0d147708505257d428e01790a29dd3005c774531387d64c462739304a5f74bec6365059883a4162954c489091a0e34954520d877e48328fdc4c323f54c3e215804ea61b0eec2628e74a61700bc984c0711d9f3cac767528382524a0a983c3050f854c16098848ca5470efc92e5045844e4a8a72cc1111cb24112981c33d034e00a2534c55d14d141160889044a6031a3c71452f7877a4bda97fc3bd24a11cb61dc872ca5fb0a9414a447587e211d47c752fb801641e23f9c4e7089e1fca97cc5e30bca160a97bc58d0bb14bd613a80b8a4070cc49015201887a480489852f3a26642bc80252f18fb20f3291bd23722614bbe32a865109654bb629b8952840f081c07780668ac314dc2b04663852a07c43318582a5d71a6c08d84728b430fc4268833122661e7c2d09120a5d31e8489952e78c7e1232972c2b720ad4b8e3e4831f0ed1383e1a28e0f0b594b8609c8ebca5bf14140e0476d8b1a0f043b652dd8016445296dc30b0da94b66890879ea5af0aec96ac44d0f2d38ae3f881c701b638aa8d3c69f0d4a469a88dd11b0f054b4e34482c4a5a30d8c1b4854106f94b3e0d68028a59b044c965c2bb24b14b261f884d124994b1e3fe92c58f3e1dfc8be87a10e5e1e743c483b92226108490752c3a5761e7c3bf8f8e93ff15dc05b80b3055227fa960c1a70a054afe1f5914aa57b0aec0898a32a57713441eb52b9897e30c295bc58d0b553e160908f848b430e1c3bf87b10682168423752b58d921a32959c3b1026a1242958c023016d4abe01181c0a0ab04ac82a52ad8f921f343f850cb805a432a955c6b30e394aa60518028a54f109c49a52a58d86139439052a3833e41e2950c26b04de06fa94fc27104d602d294ec37313914836906840b088a3e661aa8357000200ec1a283430fce18bc1f68f98a537030c14a52998f123dda94bc0e50122034a94aceef0be10e26220811b07114a1e220928693a30fc44e85293899a3a3a766d01f0f023b32948c19f037d3c7e0fd8f1ea51f008c0dd528d8d2a16aa8f2c441022a11c204bc0c3012e) (ReplayFast.packedGroup 6 0xf0401780710e761d3439a8789023a2ccc02c85850a6a0d641aa800b2322493c82c8cbf25c233f2076cd05040a4a8401780710e7a1f7c9958d070c0633bc8b883f101da33f28b8c36f008240d2076d0c7005e01c439e87df2656341c39a8de50ebe047407280ed00b216146778545052a45c465f8ebd061e415a8b8c6bd259604e467f83c50d8e3b22822c2951bde097c7ccc30b0bd92df633c817b19a119e610d930b0cf12de615b92dd200919e605d904504362c6c2e7855502f600bc03887390f021cd43c4873d0ebe1c94284873f16660cc45bc8b7d199e0ee42c78e750f3610748338f99001619e41085045843605ec01791ab19b537be1178deea04b17e402c8ac29ec7194c32785869db709ac13781ba9bdf08c414a4dad84b641140de472da18e1cb25d2cdf30cd618dc24849ab9d7a415c812928a8e5b06fc06bc26b25f902ee80d80d70176340206bc0bb01ae086c3fa8c2281af035c05d821b005e01c4795879f0e7637f439a8de50e7a1d7c97f87f50e5a2ccc1f5817b00da022c18e8ec3228e347c6898f6317462e9c67a85fb0d860f242f683a507220e842ce811d135645c45c28d0b09ca2e868d39316970b136434d9256935701b466282c513560aec09c897d0eea49d218ec7f502f6335a06bc0bb043600bc3fa817b044e01c439c872f0e7a1d7c5d08ba501ae335a0b5c11d01ba46ec784816b006600d414e831d1bdd273e22387409357045c35e4809886e195c2c146bd8576445400780f885731c247f940bb8d7a307435e82b900da05ec045817b005e334410d80710e721cbc05d8f3919dd02ee0bd802f043601c439c872f0e4a14142c781f917262e445c78b8d0aaa4cc430192fb04be0cac1938dad206234148d7822b04521f5405d88090016464465f8cd1023a3a644c4812d19f91af60bd89ab057201b4045802f067e305c0fc821b23561c940388c270a0a3cac2fc879f04be3b0c8a38c29184236b435e49ab857201b40bd808b0aaa00bc19f821b235601c4795872d0f3e2e146678cf903f2451c7618cf319f61af63618375132626ac4e781c50d792e16017821b00e21cec3a687250a0a46ac0bd81f9170a180c12f831b1b5a3b6c66d4dad8a8217a43808582970b086c0fc802f00e23cac3cf873b0e9a05ec5c28dad04be0c6c76dc11d09be3b6a6d6c0711e561e7c2fc83d709c636b25c2ceb919b90ae615c931b18390bd634a832105e90ae690d82b9170a306a5c4c4df1ce92e161dc802f23d10ae690d822702f61554017821b235601c439e87390e5a1d7c3978ccf17122e1406bc58f20f2083c00581a10096035c15c8808a437486c60e921b2637089c97dc21d02f600bc03887390e5e1cf43af92fb19a1486e90d931b02f6180c0178c1716aa2d4c0fc821d23561c940388c270a0a3cac118822f0a821e7c2c18665078e451c14a8e2518414c6e036817b0116486c11386030aaa00bc10d91ab0e4a01c439e87390ebe1cbc98d854120f2002c0d0804b1cd60a840f087510f961f9c4ef531b805e01c4795879f16660fc498d9326a66f0f5c26e8d24a437486c60e821b266305ec0178cd11a0e01c427080dd0e761d34190811d02e5486e998821b24354cc6113817b04364cc401780710e721cbc39e875f25f6337299ac1f724c94aae30486130ca24aaa997c37d133534e609181171a713dc60928f70a4c349843fe532b8d2a4ada97bd2f70a4a1e9487b53218a823e9454085e712c2105430d86d2a63b1a4c95b52bf8fda06fa958c04106cd4a360448dea9ec74c746824e25a06210441b4426981123d8a0bdc21b005e4cac0bd821b04d2347c712858f0d2a00bc0878e909c4b05ec10d82691a3e163c34a802f1c523a4499787db024633143c08d0b0126415c712834302860fac3e180b302fe4c12828cf0d1ec10bce32885e8857b10f4237417b8436155401782bd03f205ec8d582690112486c038872d1e561e7c39c878116660fac3928505261a3e3c75c8dad1a2233ec68c85f90a824c442c18e4b20a105ee1348089243600bc03887390f021cbc39e875f1a0e163c7c78cfd0d2a0bcc06a817b00963af400591a3197d486e60e9331185134ee75e8d3a9ee3024c7b850719fe606fa7a4c1311e913abe08b8eae9e8303a47a04eaf80ea1cf43b9820b0576089c83882f09c1f43ec2f64dada3563492179c02f06864afc1f582731f020bcc65f4cbd84ea40c215ec21b1b5a0814074805f0062006c00a801707063d04134802f057a17e42b98f19049632f40988f5b016612ec273847908fa0fac1e5877b06860e9c3c0858b0f420f349464cbd805e32f47578342997b00bc1f88e0f243633042c7932e857b36b410280e900be00f401f8017070609a401782bd026202cc1f583430f0e1e0439f87a100ea03a409880b104d6045c9589321197e32f426e932587720f32990c0e9026202c413a84550bc23af2958c131176e332c7b881431d790af6018802f057a3abe3be87870f121cfc03a81170246330467890c9200a342215ec0e9040a0124017834506864afc28283f104d6431c15e8f0d2649383e1f88d109b5b086c7578dad04d200bc60e8d070b1e4cdc70785f91a0a4cd46778695265e16ac65f87d721921e248f08cfe9c1f4cdc075858f04d2341c0fc802f0d2a493c7078cfd0a0a4c840988ff30cd606fc31b92b0a66f)) (q (ReplayFast.packedGroup 6 0xfbc01780710e721e041a2862f0e5e1cd46f2873d0ebe082c86b82bb001e00240478f8b0422012c73583010b2613e415081c51be1080e1d790571d7a0c3c101423582960a52101c2c10f8616642e140eb970e2e2c31240e181d605ac2ff8217005e01c4599873d0e720fc43af872f01c2307c67e8c6d1e722e240058cf107020edc1de82031a1d0386017821700e21ce43c083450a0a1cbc39e875f16660fd403680eb02b2022c0b585ff01760cfc1d7847d183a03746368f3901c200c46778e4b067234142ca8541078e3f0411a92d10b8625842f391050d4e2034791447d82d60ebc03680eb02b2022c10b833f261a2e241db83bd077211f41ba8cf919e6209c4128595209111f610b80eb17120ef4986816b075e00bc03887390f020d142828b3307d601b40ac808b0bfe11f45aa8b531842309c227853f0b2a3f0411a8f6905560acc00e80b488fb085c5c4838109be00bc038816b0bfe1ce439d874d0e5e1cf43af80dd18da3c2400581dd023a05cc18d8ed304bd080e2ca8541212a0832075c16b0bfe085c05d802f00da01c4599873d0e720fd41f8875f0e5e1e041a2850501d62dfc6688cd30116305c5bd930d0e4a0ebc66a8ccf089e0f14070820319b616546fb902d0b8638848e3881e8407464491592e5197103ae017821700e21ce43c083450a0a1cbc39e875f16660fc41fa83eb02d617fc05d833f0406307467e83af01d603847258d050b2a3f0411a837508f908d62a083c70bd608d42c140e18016012c02680e10f15392e8c88fcd2455080e01780710e721e041a2850516660fc419f820306ea11f460f8cf10e4b0ee4860447d87d617fc98f80eb8bfe04c486283af1fce03ac72590c31749080e986802f00e21ce43978b3307e211f460f8b971736342439281dd0406013c29f842b1a1e0ef473a472588fa2ccc1f8930d1a12432466083c517362e5c60f802f00e21ce43c083450a0a3cac3cf872f07d617fc76587251f2214fc68783bd079e10ac89c800b232114fe1e285ff0b2a150429f89611c491c962c18f490a8213a43924f91805e01c4795879f0bfe199439285950a8217ac113820a9e93160c99685889d97432466083c517362e5c60f802f00e21ce439780d501d6038c89c800b0a7e4644687453f8bfe16542a08def0bd511f60fc802f00e21ce43c083450a0a17fc09890c5261a1cf43af8b3307d63d24075853f08fa12ec0bf84e7032a39d475e8cc31d96097a23ed0c7075e11f27a4c13116660fac7f34e07877a345a29fd0c7026243141d780eb032611f693187e9091637cc1d183a1089e160c5ce853f1fd111e6074905085f70c1412f416b82d6085c05d8d1b1a0602ec17d8205175e2eac0178b8919b20224134910f00623c3467b924f1a1a3a347ad84e708f211f423f8e069d1b02247a44e079c0e477c68a42fb877a0ee46908b1b19ed05ae05d8d1b017630940fc82171a0600bc038873b0e9a1ce43c0872f16662ea45d68f8f261a343468a8e8d19b20374636811d1e12137c0b5803502e60a740f082fb22c21d42746c0710e721cbc39e877307d6056409884e7262243243478cc71c42045c10582bb14723a3417881c509ba0be41914eaf87e23432746d30f141939de66390c91a2937a63cf914c8bc317847a34dad8d2e11da496c10f1259347e09280b09743439c83b85c4970b0dbc1b14b7d81d23a323fac5f7079a0ef468e47999cee0d123b6c5f721ee347230bc61708091c96687926b1a2119e62ff8fc6863b102496a40eda5321df205dc21b01da00bc18e80bb023a01d439c8781068a143468040bb863a086c07687f5005e01c4795879f0176453c67a40bb8e4a00bc038873b1bfa3cac3cf850501da1fd48d5811d170a3b0c8a3873d0ebe347405d81f7254203b45d38d131a3e342c36185fb089e13948b286790822089c6f7907904ea4a4235ec0632072019a18ec21b01da0c7233cc3c70d8612bc2f6840d074a0e445d0450f9db6096c13083070faa455217ad32b0fb249aa076cb7d0cf2086c3b680bb040a143c07685f9005e086c5be8679023a01d439c8781068a141486392a106860fac28487350f321e2439e87730ebe2c6c2e7855517222e346778dad0d7a32fc0358093025a3af482b8455016e04e413981ad241a0c3c3e1827505ea33fc7a992a909ca341a35ec02f023a01d439a8de50e7a1d7c35e92cb1d5e04e467f86950eea341a287c21b16fa19e4287876d805e047403a87390f023e42287c02f04362df433c811d00ea1ce43c0834307d60d1428287351bca1cf43b9875f01da02ec102850f023a32fc35e82bb259604e46f48cff033e1dd40df8d0704e60bd2287c09300d6368c0968ebd20ae014c02c902510e202dc18782be85df3fcc3358635037d03b633c8d05043619e45be80bb040a03b41c1802f023a01d439c8781068a141467783c10e7a1f7c99592a106861cd43c4875f1726341c301924f19fa4c64113825f064e0cac7a98fa100c603943ea81a51c4e06fc29a856d01520d5420f8a7281db2df433c821b01761c94599850501da341405d820504361c94282802f00e21ce43c087351bca1cf43b9875f0fbe2ccc1f585090a1e19e45be83310eda4cac1ed8d070c0641648a5827317222e341778cbf1b463e467c88cfc85df0474017820b045608a435e82bb089604ec97182eea0b3) (ReplayFast.packedGroup 6 0x441289cc595075e43e2869c6110c4609ac13880e901624a7c09884049c2f020c1d98e169ddb0eb485c4e9593be156c4ca4a41a2722eaa4f5c1450219124e01789f100e2043c24949e787e247920b1c3ab0a42170a0afc37f222d056e0af816302b629020afc9eb02be279a749c6210c2209bc135821f23de477c088c533038103ae5bd8e9321a603ac9068b5c81d7188431186110c3a434c08880eb236e434c795921682232eac0888b811d02012c5ae4e8180d24592088c0411dda494c1b68e9500d62d747938b770a0a163c10d81111d01494e0348eeca1a7434c5d551df843e477a869d25316ba434c137826b043e070492bc50524ad434e3ef87a51d06434c5cb52578b1e495610c85a8a4a72d4c015924784364c2290dc02b1cf9485e8d582151d6d483610f91aaa1a7434c895c0850ed5434e13e828704d609c48954e9396f63a4c8698b5d022246bc5a98ecf1e0947861ff929ea273088489c50d39d26434c5bd51af844246aa869d0d304da415c5bb50d3a1a62d4c5bb8b9716ba01ac8b28b87077242dc3cf8f2b235e46d289cc26f04d614bc0e050d3a1a6088489c50d397022ddc5cb8b5d066e0eac86983bd07762ec48138b9ca27309bc1358b9716ba047c96f89f09d272dec111906d23c22d4c74990e1172d3a4e8ea84d9005a0ecc034810f02562ddc220911707d64a7c06a8e93241a1e7c3d087430e5e435c0049138a41b1364310861d0c22188c91183cf01d60ef47b48bb09d270e74749803122721cbc3d08e82a3c32e048f083bd20462ec28f0d06d044612dc087812b16ee478409a8b96a3c309f414384d9216e11043cf87b108e20fac078929ea3bf07e476d512b826a44aa8e3c21f21c146be10a91aaa0cb09bc1359064a35707dc76d51a78d1e11ca8bdc3af1ed145de1f58fcaa2cb0ce40208e92a2c33994714512b81e202c2882c45524a943ae6f290d6a1d302cc15480b6a1870ebc80486a90b8943061de9058a17b378c8155003877a3b9c28283d10f3e3994801400d801a44aa853c02b23d53e9e2828fa709112d1e39e8b471dcd412e26a87e382421f8a801c58d209539662238e59078601bc00890029f8b1c8c38f86650d8e0a526d9cfc50921202e6d784c31b65147e294880a8a27147c2894f2f8a46165c0de81a50aa63cba740ce8100e5427e4fd91931a5d42562c690a69dd33ba485b5079a18e402a833c4071fe13cb61cb84908f7300ac7968f568deb1bd43dc87a2a0b3086482c505f83f2148c3b6505989b21a6c99983cca0a3085c03a4fe78c023f9a824c2210a5e18042e250398f4642da816c3a906a24514282851d0b4e3c44874502586f63f5a80fc50522ed3fa687587d926393b4e76991e09fcf1a9c2e24fdf856e04327e6c6710c492e2634a8b888fcb0a8c0f047e38d3611da3c6c58d078217643f187e50eba1e347ef90789e27024c7894f919f9608842978f8b815a070a7a4c12b1f393c8e795879f229d3bb619b8e929dd33de43ce4ed9a02a3b4e3c692e89bd300048794b478a0a42f23dec0c708311eee7958de885eb086417a44a38fb240aa07dc40b027e128c22381130f761ef43a1878d168e03ea5b2c59120bd2d8e5b28b63052931fe0898c7e9c8f183c7234b8b805e3cac3bf806f068a0d0c0878b8a9d9747042574eaf89b2494a73bc4db1b5538be3098e2e9ceb048c08e8cd29cd70fe404a80b29c972c8458e855b1521350e1d78eec9a5f2d240de40fd81f203f400783870421138619084e102dd2eb608b81231a852ea608b811d1a5d2e2619082f0809702ec10b802f00e21ce43c083431d5e02ec0178217009601c4795879f0e7a1d7c6818bad19b21ff467b811d067201045d48cc7171201ac0499057070200a415b8df7833e08425d6c04b005e085c03887390f0207dc1a183eb1d19012e07080bb0096336410b8b3300da022c757802f00e2340c08e85550e721e043978b331752331c035833f24e60fac612932f025a024c77492cf016d2ea601780711e561e7c39a8de50e7a1d7c6fb4aaf930e3fba025c0bb184a2ea45d68217005e2abc68180711e561e7c7258d0d2262012c73b4e4b805e01c4795879f0e6a379439e875f175e2eac6b08cc7022e37de15d83f507a13586098924694a7427c08540ed81da0d12505ca0b14a6156c52a498783ea07a414a497792ee15644c34cf5823a048c6b04c41868a0d0c5c5c50507d645ea5a3c009200924b61dd8d088a7f0964140853e8feb0ebc2e29271125a123a3c5c78b049a092c4e1478b9336095455b476d8bfe17142e38fc104c2096c2cb91cb168e160a29fc27f046513e612c819704b511f6049812502150ede9348c410996311a0b5c0231e66061c05b40e1842e05ac07083b708fa493c685447d82d6085c07083b7005e340480f8cd7023a01c44f8873d0e6a3cac282875f1bca1e7c3b68203198a0aec5c483f586fe0e0478a43ef852208ca1dbd18f16660fc467e83ef19a62e241db83b91a1e2c6c67843ef96660fc401780710e6a1e24102808901d20e0c02f8cf100620ee48338e74876f0ef45c440e1805e085c0708c231a0201c439c8781068a1414795879f16660fac5d38ba302d60cfc0368f8f261a1c941be8d0b1a2633d41d7844f078a082c66b808b09be2e2441287f5077a40b468e420b889e04c490b408f8d2e3b62025c1191666)))) (q (q (q (ReplayFast.packedGroup 6 0x127e654804b1b09040e5488559163904060818e3d05520c141608e2f093e02a424d8e1d02023e341358613130e1a2430c89f30f86455435a91ff03b6129c2b1c24b0c0617ec8c981bc894f0aa41ca826b22aa02b42f6854b0ac61c6c0aa84a712ba24d420f89288ac7261c2b6856301e206f412486bc82070aa418282c11c5e127c4f980a90936040c8aa86b51c7a02b411f81d5048247fc0aa83951d961c5c253884312522d3620f882e94cb2fd45b98a5717f5296e029825a94af087434d8a28940b28045b88bf317f2087434d8b96940328045b3812116dd2806091811d178d127e0be818909370c1424d8f471c39126e1cb839d16991266500849914ae127c53244998936126452d4a019406280424b8a04a4c71074417508b86b6105a35ac1a50d69072e154826b052a07340e591fe9f5b248c70691ed21153e0e7c18faca33b0fc48ce911e8947128c87b51f18b16172a832c79f1cca47c279fc44f066e0ec403481351dce0ffc832848b256613948838f3e969b0e3c5a646678cce382431985c29deb433c08f8ef4a2df0dcc03344ff89fe00a2341c6830d9d057e1f8815f22212b2e1d7844f0d4e2e7424783eb15954396198905ca17b13ac353848ca157136485590b6a12342f403950858d8e0c4c25a4f35872243921dfcf35222903ee1df80faa0c30ce41bcc33706f140f615d8d349f57100c9184b87894e41825a1c7b11cca2e1a550c3f122de11da549c61f0c1a101212fca9304bd2a7e5a18a9f0aae2a825a1c55d0ab62d0a1afc57700520d7c068841885f7387418682fa969b3874160809308be414a583c337210a40f2582c75b0f6d2b6622d90d920aa05348484ad187f6100c8044acb821e3942564d26317552aee08a8f06955b0eac1614aa7a0d23c9a3c6c4a320e90f8601b8faa85d73bbc3c642e787c20f7c08542dd85ba0bac17682e715c10bae16e8abb05d62a9a16ec2e105ca0b745564a7f838a0782153c26b054e0a5253ec2e905ae2b6253dca7b159229f424f8ad094f72b2c53d849714fd2b2e24c849b15952b7616482e305b62b72581cb0516062d34583529185020a3c0784fad80820db47d680631c3e48649584b058d6e2c12808c3af20214a2619992a283db07b4944528b82b24a4a6b5c4d91ad53c6e0958f1a962f139c58b48c58a362312837c09320dd3a4e7088e92a09f115c82747f382921fca8bac03d252d41ce31b926c87cb08848ba40cb81960f925f6c07117d9414e03590529f030e848394617812641bc30b4e1b8a5207fc1a781c3015a01920bfc45507fe3af470d817f1f012c5e2278b16a4d7021c0938f9ea277021c89d4ea387923a8a931cf2b0f3e4aea929c6cd064a0c62885d10b08e1485e1b6804103fe14a40328fa3a4220d3c1c58fa2a40b1e7487b51dd825601ea8d6c22521c11ed61a287b508e523160d38547118946167958f00a2b718043539271202108061b58200a27704bc7cf4fab87723eaa88cc2250b8d2afe70491ed1ded2af655e8ac5083e2afa368cff30161176629b858d0782176218ac5e3062a1b42878c01900c52c165818b05169b1b8c5a64b058db62c125a6c6e9169940463539010a16712fc21e91dca11314149185065a46212dc2df84908fb716641cc804105861f6c1ee83629f37116c035833924093b8e2278ee29f070f147bec04106ca4864031479b8eb61e6a7bdc14522313c5631b866c9df30aec4de4eb389d23df2746c45708b20e841e486c30bea2c442e385e70d46422272bc339066e0dcc4134bb59df21e325d8c4d91d66433a5d5c1191e092e8e1de911e973b0ebc859450183a614042a74b9780e61cf439d87df1bfa2e1e7c185ac97030ffc7464b539ef603a413481f71f352d3e09780831f3929de063835b01e20f942a7805503a600a2520c2af0c6a28ce38b866a946306548aa830722a2016412d4a2f8c9613dc9564a1da45a17b230bc0931ede01ac30b8623100e3d4c50e80ad01ca0a540f781a5037e00a43208ede943b024c4039013080a0f7c8ad46178c12185a311c6230c22101250cca7714e61b8452f49eb943228744f58a2f059228c24f5c2db059e28ca462c5970a051f6e83492108faf1a4c74d47ad889e3d6472b87748f1b0cdc1d490f88eef0ebc3538b108ec318dc335475b8e921d8478a456181d62f32168d0f122f1098e075807102f627ac5c08bb104c60b448538b5285a32eac5d1807101d602248d58b77042a2e1c29b878c84c703ac038817b17022eac5d1833713d62ec42c78b4f02b2098c137826b04e2290410d86d9065a46b45a9808903ee06fc28285a90fae1f6c3f0875b0f121eb439f8b77170e15847bb800b0062000401c911500523d443bb82d111892dde1b6918493d727ac520c0eb00e205ec13582711702163c5da86951482048c89d8b96948301c471487e10e7e1d8410d80eb1d223c140028b53222a0aec5208b7693d703ac038832d0bf6163c4f58b77043609b413582bb022e2b9c56d82df1c523a443eb80050eb644524f5c07101d644144f58b97173a347e898879f1cca1a6c7144bab83f2419207bcf2b1eae001c07b4a4184d609c40748d1e80e301c45208b8080e32eac038826f04d608840e040719756141490b802f068a1e1c39f821700e127ae22d826d04e227aa90bc0eb1d2e2d728dbc22103f2148c0e151058252) (ReplayFast.packedGroup 6 0xaa48ae44fd8aaa02b489689131c9613f429983370696126c1c5839113ca17b42a647eb854e09542a882a90c3e44b44898e4b0a3609dc04f8255047e1554056826b0fd620dc7c6854c906f15242ca83c713ca17b23f5c6530a36095411f82490322427c4018595051245547518dd30f7a2a941f486250d3a1afc50e461f832245722f8ca7314de284a2b1c30914d90a9e2a88101015a26944ee88370c8602a47cf85f10c3e0a9c2f791d10ac6054c4598fcb0aaa1fac1be80e918cd22ce05689dd106e190c05485f10c3e0a9c0a989a50ac63e7c1548101137e092c2a8826b11ca1ac43f58a531166035c2ad865513f1054e24681530c32114c881848a91cb155414882891c4e3d4c818837a916722cc2148ac705da2cc2459cb3b05b22bc23f5ca0b085229742ad8a0c8ac7190c05482a90496155408080ad0ca613f48818563064a03a406b906109360e8c24587eb110f399c45988e505aa221a2b1c4fd22aa0a242a6854f0bee246a153c61f106e06c432189dd0aa21554154832d0c020a9c27e856312372a3429942a7815217c405689dd0e1e12343818601065a0c9c30f8f9f0552027c4df89a50aa20a9c08080f100aa28ec7138c67029e035c505865525de12642148a048c3f02a408089dd049626942a8861f106e155427e89d31bd6246c1929150923702b42aa85f1106e13f44e98deb0ca60aa4321809f015206c44ee824b020203c4196891b208e1ad419b909f0bee14ca48dc55507260e8c1a5848b1c72399c48d49d38ca6076406b854f064a01048a8461f8c3e274c16a8a090ab6292a4e9caed0ab62a1a30fca850ab62b022f8c8370c8602a41548101137e27744d28551015a17c430f89bb80aa281a30fc719032a4554144855501e2010440189bb082e186c30f83e302a613d47a284910b6a14ca4ddc24b137627544e9855b1515275620f8aeb05aa2af24ddca471415181624884f48be31c640ca915506160a242f782a9013e02a42aa80ad01e237ac27a84f3089e17c41b98339078a411c25c8393074a0d6c24885b314e117c6154809f015a0cdc7e58a8d208e1814897839b074a17c241bc10113ba092c4d28551054e155405682a904d620dc78c8fef015209dc0de9303004e06944f289bb032a1c648aa85ef13aa28948a284f493ab37ac8a849bb93aa26ec54f842914a12a7e12582d5133d2796328830b01ad27764df855104b60a9c0dc89dc937f26942a882411d2a26c6183865303ae035a4d2c9a5048227824d2c101137e27944d889a494db28ec0a74a5386120c948e88c66936308244d84a07832a03c24f2c551054e06b40dc824b106e253c8968a91093647fc02a835d008d15460db824f04a22774153c101015a0aa413585050aa20944127824503ee07a45038195064a06241968ddd054e38bc4bb860913ca155c59a8429165d27962aa837d13ca3f2c3564a0790c215424bbc7d3163921860fb90208aa314142aa80ad055209ac4308a5314da2a2450383371dee0e2c1c88a8d12ee194c28081bd0496126c822855092ef14140548a91049625da546c36d01e125de52980ad0a0a29b45448a07246245140808ef7071e3fbc085897694e30904185832714e12a2602c8dd2940f29b443085050aaa281c0d6824b152229dc8ff805506ba0dda53bca9f12b9281e2828fef1e3229b452988610aaa02b4154826b037a4c0c0138a0704ee29dc38c9155061617bc5124a77837a069454886530a1d2896120871922aa13d42798373051a3c4482783c5200212e43028a772529281e28281bd034a29b452988610202281c2f79155051a0c2c183850f0152141478c8fef260606f405682a904d63e7c0828a2512ee4b9c5444a25804e15545a48a770bee12cc5128aa3151a29ec57b850d168b31cc0898c8095ef08646744aa38966012c5d48aa3043629ea551c11d1a9d28962598499151a012c6c58a251a652a36645850d195d2a262aa89770fd23cd4788848b075e29c62f8860492ef319c4bb4a258576285a503ca530a0a0404056826b0faa194c54880a90e1e3e7c2468a01140e2892536c505225a09545444a5390c21414192819114a60e345388a6d151129c61258a910ca6126c06b4a6d83220c9428282a904d629c453692431c5d29c6548825b0ca6075c6f7823294db141478c8a53071a0c94430824114da195406b849b1c4d29b6529838b0a0a3c647f7838f10c21554056826b07d209dc074930306f6499c3124a53864a218428280ad1dee294c1258a6d14e127964f28a8d05b226fa546ca2705ae28f2544c9cb0aba264a538cf190aaa03a40de81a501ae19543298369248129b61258f19015a3bdc1928555072a03a48ff837d034a035c3298a8c94a7141489680ad1dee155451f48618a0a02b400f8393015221840de8ef704920884125912d1522194c05483a507460e4c1cd8555015a0aa41358277147e252c24584910e22455435682890c3241142a64a3f81d20df2430c8830aba2182512ca270aae289250aca710ab2285250bca39147a1b8451f4a07942e0b5c1768a070aba28f250bca5305aa285c2ae8a7894a72bdc2ac8a889477294c0824a2394da28ec16b8a228937074c24d4a9f8aba226a548ca9f15462d1235ac2a904d60ce481891fe894f012c673449b83b247fa080c305055209ac054849b0582184c0808f531c25)) (q (ReplayFast.packedGroup 6 0x15cc0fc83a318ce0c9492180d68523043c7cf91d10522048c08b8bbc8a0707e4087805302020aa435e8643036215d429185290a2e0a3430986510c3e140c359871b0bde45548e881911f3e0a443c5817b17591e2e0918bce85230a441468b6f02362d8a281c2a903f21af40d886430a2e187c309809f0a4600540878053015a1234356832d0f16140c823478b871a0e74245461f851a00540878053015a0aa40ca8a071376455484e91ff0e2228041c6839d0921145e0fc86bd0c86145c0d883a3002a043c02980ad04d61e2c788861f04b60c1c06b81d523fe0e3476f848b09221a7c518461f8552187c029483797522d123c5c2a903f21af429481b100a6187c04f83a3002a043c029810104b60c1c35a883701d20dd235ec3a304d6431c35e8583037a3fcc396c1a50fa91af61d1805313622a2412d43a3821e014c0568249048a092c1d18195064a06e47cf86bd091a3b9c51f80e92396431c1ba91a501ad1af60dc8101054e014c12583a3064a05f419686bd048a00540748ff30e5a1e2c08d8b6f10c232a23c5c2a918e21e2c5b1486181ae1e2e2c1849b0a8a1dc619b83748e5b048c1d1810102fa1af408b8cc08d7b043c8e843a387460e3400a8053055206b48ff850380aa03c2234c053055211a21d1c249021e02b41d183a51c2a319c248839d074600540878053015a0aa42468469937606b48ff43a5821e040404f84fc8747043c080863f0442027c1d190570216117c35943a3821e09247cf81ad074608840dc863f0496091400a82a7015a09ac4df8c67218e122c79a839d0cfe3c44356850309361f521d1c01500a60aa44dd871123fe17bc8aa8395073a470418589d4802b043c02982a7020202b400e839b00d201ac1c983a3074a06cc1258015032a158c4a589bf092218fc9198711037208848aa84f30b061ab418584b90c36422a00ac3a507460e4c0358069021e02b42458c67065a005411086b0802b01ac03483a3072602b4087848b18ce0e940d9801f002a0a9c2348d0b064a092c11b8053015a03a435e8375037246c439646bd83723bda1d2c10f0202221c15480ad00a60e941d1839300d601a415386bd032a281c38889bf00ba47142b98a308d7b043c2458c67065a1ac47e584fb147d014e02986bd04aa244a35ec82500a7040402980a904aa0c6c4bf878b05aa26da30ac9a905aa265a2c3c98f05aa26422a8c117024635022a6c9e501ae19549778bf716e6085c53d44fda3a2129e0be8562893f119c4e082d5134d119e17682d9133111463b5824921c1014e13b80ad04d6027c0298195064a064419684510caa47044c380d7034a3e348ff915303aa186c12d822108ce1ab4982445180a606441968ff309fa02a47cf819501d205f4192809f054e0404056826b093e088425393051a861a8422890e7230e2dcc10b8abc894f3f2c11084fd23a23e7c25381a524e607a40de904703aa096a253c9e501ae2ffc5fa8bc116e6046450c449f80a606441968ff309fa0404054817d23a23e7c192809f054e161c3588467046e08ec24f80d717ea2f045b9811914c9127e0d281d5037a4c0c2a8904688cf014c19686b103223fcc27e8101015205f48e88195064a0a9c05684670c2a194c06b849b0a9a0e541cf85ec88cf3e7c1358651130e096c0dc834f094e127c638811b08cd185627e85e90a9b3e7c135854d042e18544c3825b03720d3c253461597fe2fd45fe8beb1fd22fea2c3c2a900a606441968ff309fa0404054817d23a23e7c0ca80e9064a0a9c056831b04e609ac9828f450d5a184c30c8e2f130e14cc0d281bd184608542a680e10056269481e87708a9b27d463840538552014c07844fd83f216242c381b91362096a029c4fd0202415c04f80a9054e02b484e856300a626fc2a6824912fd1536153810109fa415c054909d015a027c2b18053137e21847a281f70a9a07dc04f80a90a66239430a930304b6075428740538552274c0fb809f04d63d8c35e85890b0e145c4d88f1104b6014c8238395071a3b7c8e0848b09221c4433d89d5897213ca4e9c66b23961c5c24646bd83ee3d8c135824903721af42c483270cd52186154810109fa415c05482a7203203c48c78861137f26fc63f8c70937f045c08e8d2c934b34d408b8c8c90c3088404f80a903ee2184472825b1bd60c1c0ea91550eee08ca472c05310e2411a430c1f7044215368e190f1047e28d45158209143d13f604f80a9054e040405684fd0bde4554185830710c2408484e8ff314a626fc2a6822104b6014c27a88e510e2411c2e290e71f8e1abc25a861b1b9e126468948e58a4616222a6c1010152455484e8a531fe6218418582a70a9a269447249bf866e0d3c0dc8a5b208d23964728d8f037216222a6c1010152455484e8a531fe6218418582a70a9a269627a8a188a9b1ac47f9909d0a9a08540dc85891b86493c65a48e58d62239453a891b8d2e1a546c348e58d6236246c88a571921119e5228a4f08ce2922459c8b31a5a046c6af44fd855213f40fb80f089fb0a9c27e8f63174d13f627e826b0faa069419380a920421af4029887123fd13f61548327013e02a4080883701e2021427e48b38242044c6a048379f3e13f2153c55512460a9a3f5c94b10dd154619b85328a9b293c51a82d7143d13f651d8c66854f0a9c0c8855104aa08fc3f5827709fa) (ReplayFast.packedGroup 6 0x163c091869b1131015619b845304de09ac1388f4507fe478405b805900aa20f404e45178a1e098c5c7450f971e03ac7768b5c89fb0dc47a044a788d22d72229c4a708a50446137826b0221114e5f6821908a5129e2cf8466893701c45ed4499a41a2db2229cb8f08a601c424c850509451266950824724f5114e2298bef0932098c5ba449988a62fbc23480ea891b09ac1388dfa88d7163c74c445388a63a4c10f82531db511a60438e9288cf01c45c7445388a617dc2fd8b5d17da098c5f88b590b1e00ac34a8e9a88a717dc5ae85f904fa18442fd866904c62fa45f88bed0c3a1844136826b2356092c35686950cb62b9457c82c716110f761b58fa5072216741a58f2707ba145205ec301017a1d9a228c52b160d0ed626b84db1a950e8e3468ede868f0c2c36941eb83d6490a154c02f25910a9e26c8dba85230e341cf85ca846f21bc438802883ab075450a8a6a83ab07545078557142107562ad855d14cd07361518a7e839725dc58c41ad87163cb20bec4c51d1d04060808d4d022634c2080c1210236349a078cc2b022e302206bc38b071e12d2029c30703aa035a00ac4510152014c15382a9151206b402a8e1301e20c9400a8245039a01ec0fc854c802b014c054823708a22a240e581ad068e0aa402a80f1065a3fcc1928e130522027c1c7838d07260e2c00a82a7020202b41d181b902fa19543288eab0a1e126415d8bbe8747384c22989e501ae12d432a849909350d1e02a824b04a20df42b98f18835b072c0298a890522027c228823707220e3c1c68393071602a400a82a7020202b413591ff04ee3e7c23381ad034a27941a3866f094e0e8c25a848d075e1c3c356861b1b9e126428b84fc87470ed42ff81d0868f2794544825b060e26c42f382328397027c1d182370726014c1a38a89015211441c68015055209ac02a80f1064a0cb47f984690396035c81881d906f6160c1258f1888d30ea475584c713090e8e11b8393071e0e2c1c88ffd00a60d1c1d48a8901523e74228838d002a0a9c08080ad005211a430486130c9e1acc0d6846714ca0e8c8634469846e014c1c9838d00520aa4234846b151911a611b8393071a00a4234846b864a069406b4469846e0e3c0298393071a00a423484510716040405482a904d6129c25883911ffa005415380f106e2248c28081a513ca1f5406b849914e228646e4446988a208dc1c7838b04d61ef40d289e50faa17bc25a4451846e0e3c1c68393071602a40298101015a0aa41358195137647fc04f8563208e1144234914509de3ab4396446988a21c641938237071a0e4c15480531376027c8238a0700ba2a241c5846904b605f44d88655218e11aa234c237071a0e4c2344451846e0e341c982a900a626ec0ca809f208e04040548a0700ba2a2400a84f508a20ebc241861508d228c230ac24b0a2e288c4bc898d0b4a318228bc21712f10e9667680e118c90e8e287824b04820e8c510820914590e8e4c584290a2d08de00a80a9046e3fcc30a83a3074918560298a890152005405689808a2f09544c043a3802a02a41d180530852145c1d180150152374c4c2451780b22612287ca37147a10a451c43a3846e3fcc2f782a9015a005405482770a2e027c029826b032a281c4dd915500b20174146830b10224c0c8ff9047035a143c77b8a2509ea0e0c82f8f1109221ab430d8417130508de15480ad002a02a413b8517013e014c19680f100b2017402a823707461c64287887f0051143e05681ad034a143c32a89828747185415480ad002a02a413b851700a60cb407880550202027c2b1805d064e0e8c153826b0c3e47fc82381ad034a27943ea865525de12642a686030935187e439842910f5185602982a9065a03c402e8055046e02b400a80a904ee145c30a861e846f09ac32789230aea1f542b681a5046e490a30fc2a904ee145c1358a55110629848ff841d034a296432a87d48c2b014c154832d01e20154054801502021c5c3888883147a29e48ff81ad05ae289a28bc875238221e420f841d110a28cc43e450383f20dda27ecc6f16e20aec3ea8a171965126e8638bf688cf07e402e81a920c247fa229c09f1f1a126c2c1837a846f08dc0ed43a580a60e940c8898a874b0aa4078805913150e8e70a824901010a46080809f015213f20e8cc5f02a703846734015874a114c1d1810f054e005403d819108a222ca00ac4530746005402982a7137e0c940c8809f01d241840a9817d1782045c5b9417d8552035c0e581d104b5054e1538453137e0654074832d02fa06441928015021e014c08080ad0552119c32181b102a60a4435a837a893f31c408d8ca888cf0a9c22989bf065a06441d18053020202b44df8a3f228a3bdc1d586b1093d114e1d18015021e014c08080ad0552140c12a85ff0ae6180c2f7807b23a2145c04f8ee708a6065419280e9091a0dd431f86ad1f1a38ba229c10f0746140c12a807b0202014c2b986030bde474428b8ee70bfe02b48aa830b08ce12343f4863f0d5a186c22984b51b9e2a8c41b821914f631bc0898c7c88cf140c301810f0746095403d810103f2014c2b985ef23a217fc2b58241054e0aa425d8a070092119a2c3c11d022e349a233cd29106e086430a858708ce0f5c0e281e30f3e1d4473287cb256e26843f8899e8a2f0aa4080850304aa180c2f7829100a6))) (q (q (ReplayFast.packedGroup 6 0x108c4844a7590a210bc48c4a7180362a5c706806494df0cec19c8843085e108c4079153105d29ae0e28c6494cf0714632833919f6085452e91371e561e7c3fe8d0694cb03846c74a578c7e06fa0e2c1c51a0d156646382d385a6235a0e2c33719da295c111906d0672071467d8c29005a15643c087a124464384688455994ae41b41118e11038a0ce42cf839f071a0cf419b8345068614143178fc10b8e17fc12982550a960ddc475889512220c7c0e384f70ab21d4a52bc38d21de071419c8a571a2213640878d2319f63c84911812b0f3e332c3d8912694af0e34450c13521dd0b5e16b82c9059a22d216bc8a705ae23fa40ec81d114e0b3c463481d85920b1c4504751815220720e2ccdd010f299452b808718c902f60e280bd0ea20782532ca57067202246148d0719f6298610b90a494bb0cdc6764a5b8ae6209a52bca5714b30cdc19c8375104d295e72b801b01d23eba52ac339066e0dca529c8ff11a60b1c4734a5192124704428492b924a24ac527c33b067210bc211885322a62482525c63b0a65292620f842d10a9291e43688d705b223fa522c08523b928f60728fb8947701045c24a3780d611548bd4a3589ce3d6a264c4d71b5909c6138902e81f7132407d4a33891202bc2474a318a46317a047c121011d28b6239879e84e309c404d9186882b10547cd84169457075c40185e6944f194c3278e4a944b1c2c35e4a23992230dc3ff8d7694432b4c56a86e1159913fe19e84fe943f0884299410382062c6250ec04103b2153a50bc36b1f49285633d86330dee1ab2508c4871f6507362ae81cc941f098c08885171785230634086b2917f230437488be89733c7c0118f6e818f0ab4183868d052a031c25c4a0d890a1c347204a0b9cf601ca504d03106d1038e0718014940f15cc1b941d78bce075c2f64a05875614bc2e34a0195f62c8c1668aee85f30eac553429d8a02153c19e802883cb0be40e2829d03c927e62ca85f30bcd27d626d8dac93df2cf459f86e915fd27968b0879e8a2740442fe851293ab38248f691448a27144c86249c18caa194c1b049bb87d610e24cfc5f721f926662a392c08b6316c42de83a6870b113c27287ad09110a461c28505052233644cf8337199a0ce4667839f071a0e544dd899918a601fc042823f04aa305c668802d0772398c10c8cd7115642542b285eb19b50a4619b8ccd1382314c0178339199e33441dc89d50a0a279414882151cf927964f28505133e009c2dd825103792796282839f071a277611085c693ab0cdc66689c118a600bc1a287810f420ce466787fd19a12706112838d00fe267c19b8ccd0672333c1cf906d04aa305c66885c7005a0ee43f4499f933e088410f89bb18a5267e1c28505066e333419c8ccf1382314c01783450f0e1ccc4cf8c17006e3fdc2828337199a2704629802f068a1e1c39f877d0f120ce4667838d067a009c19d8b7f16f606ec32186251376038492d8cdb128a1a844d4ce7520a1267e1c28505066e33344d489c118a600bc1a287810f421e1c39f839f071a0cf4013833b16fe2dec0fb81bb0c86334431289bb133e17243508e752219267e19c8ccf077218042d983cd19ba1bac4cf49d3810a305a4e0c38d00fe141419c8ccf066e33340428cd1182e0ee44dfc02d2451140e6f49220870b0e1462989bf066e009c19c821f238622ac28181bc937f0e14629838d066e009c19c821500fe06f40fc91c304a626c61bb8914870b0ce46678027136208540de81dd2386305c1c28cd093770cdc0258ccc93630cdc6668339199e428c66849a9935233644d88999866e266466649b19352336410c88a693530e7c1c689a909f6335a4d4c9a90bee23da4d4c5550672333c19e8cdb0a9626924d3c69d0d463b7a4d2c53711e926861828e00933f0ce4667839f071a0cf42e485f70bfe336c66b854b0a6e255a4ccc0bb043e314a4cbc3870b4d26460959018931f441c76047b58b92171c34785050f69262e0e485d50fcd260e3c187811bfa1e848f9846e88e71ec43c9903b08e526060fb90f100ce02a40dd403f8bf208140448f55007d25fe096845512ef3af48378154929714148e148e580820dbc03248b3812641da44cc40d06d115262728aca808b01142a48364910f134488548738d363e3c1f8911a90e314147ed4861842e39f241bc58f043234aa3f8c3bd23ed1fa6282922881db141401780ec8f9714bc5688fca88a30eac8f1904f08a11ef634d917280a300ac028478b8b2a13bc27a8767879217d477244838442417a23dc48308f51cb637b90fa8d7b0abc33446b5855e1c5c3b0468d86264a6a310c6372415187e06889ee8c3b030400a45d18d0639142e444a1800a01d21c1c2050705081e1f5908883e704dc059406188160e1c1c084c500c21efc25085d1226642bc1aa40618f4644ca01fc061007e00f4103406180c2018c0f980ee8c2b0ef463144699d7639f2131c1110a2e2f34234826316d118461968eb28bdf01c45e6456382721382287c47f080904460888466894f07e40e141118b3e129c28b86210c22087c8ef8110894f129c05d8b6c894f03ac0bd84a68933145c24c920d0a1e2da224cc499235e2fb22a6c55501c112662a680eb017612622a6c51721a5143e28b8263179909be34d8aa080ab143c131850f00aa2f9c8d791ab03ee4a845f682150a0a) (ReplayFast.packedGroup 6 0x121c47888ed11ee01fc01381e7085223ec71892be83cf01fc0f3842911f51ab60ca80bd00fe0714043833d066e212c242863b0d5a23c4299867b12061b8447b857111f5212e03f81c5010e23fc40cc337102b1a546744195866e021c0e2891b0329203e2ed89148f730cec19c89dc832b0714358819500fe021c3c386d18d56190e0e2833719d2086445a42d7810e259c371896f00fe0cf4013833b037a06ec321896505ae239a355c24d1089065607a819484e718dc2024195838a0cf419b81950c6a2a842994195804e3fcc0df85db123903d60e286b0817b02f444280f51fe6219207ac02504e602c405e8885004e2a5c905863523a6220205ec0bd00fe21b40e280870dd21bb4371888910fa222c355863d10ea10b442584f510fa064c40940bd80fe21b4043839d004a02f407a88850dda1b8c43e888b110219446f0867b08a6041c76f89690c7e21a4163886481eb01fc43680bd038a021c07a887d0dca285444540f580fe21b405e9233109611fc43a839d071a0cec19c8ba50506105c2108878817b021c1ce838d004a222424886e9110a1884368407f80fe1ee4447818f11021ee4447818f004a0e740c2810715a225a41c681971c2a06544d88555038a0cdc5658abd1032208440d8815101e091413380f5102e2ee415080bc95a31ee4447819500fe071419d833915a21ac4273847f082624a442d842112692b463dc888f00fe0714043833715a2063c1c6839d09221ad4569c95d12c61b6c4af488f911e01fc0e28087066e1ac4568c91b12bd223e3dc813100fe20fc3dc807f038a021c1ce8337004a06040c88f970162404c1358e3312822204470888f01ea34dc5dd8edf0d2a257c33d8ff312c62b1e370895c8f7301fc4d887b9115e2b2c45e8ac7054a0cbc182820911c12b2e03f823f107d1ee603f87b885df009c15782ee94af009c31d8a56958f07e491f424b860e3e6203fc24b04aa01fa125c1c5066e092c12a8ac680ff0e34125807e958312ac3fb49b1866e2b041c689b1049601fc0e28ac7957a206252ec33d06722972560c83f1363092412a81c5066e0ce44578abd010a26c255ec219191d2a9e457894d0b4a257a53bca7712992a962bd882684f3216c216892883cf15ec47541e383ce09e40f14aa3804e06f2550c57512390a465478290953f29c44f988e2951f15cc2b88a2285230a443c346eb8dd6259c37689469513009405a4a87883e24c2287c63d0a1d29c64b586df12cd29ae3c3857f14450ac61588a6a8dd71ba4375894294cf107c4774a5d8bba152a4eec4a508252696544895c917f194433d8ede9173016405a48a7866e0ce402d8376913f0cdc19c8bcb0a6e2f62448c8bf1171071652e81c5134a16cc53381c5134a16cc2db8a5d150e021c535889105ae227c4ee88a70dd222d24eec33d067629c447388ff05b61b8c46989dd12dd29c619e833b05d20b8c36d88c711ae240c4eec64312c9227e4ee88b09127224c44f49dd92ce0b8c47d48918b6e0ce419e854b04aa38444ee8891042e29c2535c0272211269619c8a5d067a2a1c2a589dd134a0cdc19c83731221287e12681bc93bb0cdc67349a5873e0e344d282210b95269652e81c50b760cdc0138339238606f41bb8e31121e155c48c41c594ba2a1c4d2839f071a07144ee49a586720cf42a58087066e09f41428263141e2f245e98bd7065e0c844d241c5873e0e340438a5d150e287c2e48a8f0676461c53581c4951f0ce419e854b066e2f2c5ea92ed17b1071652e8087150e287c547839f071a172435081c4951f009c3f68a8d856206ea0e2c08714ba2a1c50f88af073e0e342e4868106720cf42a5895d12a6258c47086e30dc223dc4a08209117a0c1c11d823f247e226c03f8a8f0ab628c40e28880943f0ce419e854b066e287c2df86350f0e09146738a8b92ba254c544c55b11352a1e52e85f7066e0ce41b9891494d70e7c1c6833d00420e54794867b1c7d255e535895694e30cdc62a4891916222b42ad88909127224c374889c94d7255437488f494cf021c19b833903ee0ac41288377144723ac48c86e91239267e4b1895d0dc623da3dcc249107d0ed61da8d7909c635323c3c95f12ba1ba447b47339282257c373895c8ac3098c2b0437992c61b7c4af42918aea24520e2c39d066e00940878123022e41dc6984087866e07141bc8c910522021c6a88339023a288c6c0437985221ccc1bc899f010e1e1a1bcc3790bfe0de41cf8a67071a3eda1bcc291038a0de46098cb5133e498465247879b6e31348658d7086f31e1c1bc89148f0f0de4070833905221ccc4cf833d0f0e17dc2a589110a6e36e49308c4e8f0f36dc9308c4c86f30ce414883788e671ccc4cf8291010e0cdc3c38d510f7230da3c3c0bb0e67299c0e28337004e324439985050a1a3dac65a4733866e07146488291182600b41a287870e660cdc0e28c91133e0a44609802d010e3ce4642499f838a0cdc19c8c9b1aee267c05d8da6933f0ce419b8d77038a326c01780871aaa2f945f1839f071a0cf40108395133e3ca46cf90cd230a366a52ec39f071a13ea4cfc339038a326c19b8d77005e299c1cf838d0b96267c2828da92442366a148c33919f6341c52e808714d60cdc19c80e10aaa0dcc538891905220ee4017914f09be1e7c3ce8e790efe1e2420f83450aae0d52542c91914f7)) (q (ReplayFast.packedGroup 6 0x48493e4245842e46420edd1af1bcd072642280bf817e021c0e481db0e660954013801b004a210c373883083b7099405f824505360ab412082470672450c00d8027066e0dcc2b581db06ea0164279833b22a6114c13988470ca20c2c255917505290a6e05f8265048e0cdc00d833906ea0dcc12a91b284cb091c19b833906ea099442d824700b220fa132c26504e6258c3dc92a684f7109c42d426583922572123c915048e02fa0e4c0bf03921ab4123c255104d072605f89150bb60bba05fc247010e079c12288fb0dce23c427981e7010e23ec37388f10566231c14d826504e6240c25284ab11de223416980bf03ce23ec32380870f0e09cc481833d06761a1c4b28311062a173c2ee889112ae0c040e4827b0f9e440420f88f30c8223b2159c33b067a09cc0f38903059625947f988fb010e1b9c47882b305b10b2e0f382451fe623ec04386e711e20acc1ce838d0c8a1812159c1e704e6240c05788ed11f61ee4533424583ce0b2c12282d711e223dc1d182b311d615ec73443a391ee21341d1842b11d90e8e14888ea85af09140f382cb05ae09cc48187b911de190c47684211099091616583a3048a0bba1d1c2cb1fe621e2165c08707461b9c13981e70596240c47883d90fee129447784270c8621321ecc1e70596021c1d186e711e20b640c6882285b3079c52342cb810e0e8c3738273004e006c01282cb0e66095441842cb810e1b9c1ec810f073a00940c28197020e211c16c82cb10410f661ec818f032e204a1ecc0270036009443e818b10610e8e0f388fb010e0e8c240873285970c2c6ec427383ce021c35b827315a60b2c36d83d911f512060cb884287b3021c36d83a384aa210a1bcc42d10bd0b2e13981e711fe021c35b8ad304aa211214cc39f073a0a3418283a284e7021c123827305320b5c4948ff306f2234c318876314821554165891c86f3021c139829905ae24a431682470ec629042aa8915059715b4043895f0c9219cc467894d12a6099427b82cb238224d41ec87290f8e1a5428842cb87d62a2214cc95f0dba2502139c273102a091c3378298853f243416b89068533091c3b185550ad215f448888951fe6232414c81c7053e1d640f0429f8fa2262c12088ba848f079c47b86ad11d5079e04381e70d6e1b7c12383790d5a24720f3c31b010e079c4b782cb0f0e259c2408951053e15542ab8a5d12ad0a7e0f3896f010e0b2c18d8967053e12044a88a230f0e0cdc19c85870bc615c444887d10eb20dcc2bf8a7f1125161e0f3896f010e0b2c37589670f7224e418888e7084e107c42f892f015a0b1c46945718f0e173c2f185dd1122255c0e487e68903021c18d82cb14460b2c043831b0f0e0cdc19c8a068597079c165891d0aea2952165c1e70596257a16bc0250c421d841218e6c8597079c165857b12390b2e0f387ed123a176c158c027037d0a462bd91ec84e709cc15841e783ce0b8c14841e783ce3fcc16f88ce8523079c35688ab049a209a139c5b70ae1090e19b833b090209ca0f3c0870dd22a7c04386e9010e079c043831b0f0e090c42141e786361e1c4488843049a082445841c58842242205ec84b11ed01fe0e2807f017a043c01280b70c4202c20e2cff300fd03d64328f2480ff01fc0f3808701ea23fc0e2881883cf02f4087808701ea1bac123829112d202f404380f505961ba40f342cb8596239a148c39d004a042c5608106848f29c437486e312dd03d607a8291038a091c05e807f010e1ac4135863f117e0094087839d02160b5c48186e111e211fc05988f1021e0e3487783370c86161c63b811318d1190e0c9882285af09ac31f88bf0dc60b2c4744291817a043c03f8087004a0ce405b80b10c7a48bc148847f05ae1bb443289410c6b194433d84531dbd0b5e477842311e10a4605e810f004a02dc0cac63d066e0cec20240f5817a043c03f8087004a23ec0ca80f508fe02dc05e807f11f607140f382478c7e24020f3c2cb11c50656087802510ca250c328867b10d2114c76f863d1c9902f603f8087017a06540f3829105ae091c31a848510ca194433d8643128621a42298edf03f2295a321c08700fe02f40ca81e705220b5c1238635090a219433d86510dda25042298edf14ae15fc4864635804e1e1c5358a8f037d091e16b829103ce071419e8337048e14cc31d863511a20b7c4b34635838a0cdc043829100fe091c19e85330c761e1c0f386e90da1091e16b829103ce065405e807f010e009c0df81c10c8618d43768485048e2502321c2d7004e07040df829103ce065405e80870c8612144a1824710d1190e16b8027037e0a440e0807f010e18d6123878685af0714043833719d21a5416b45a5867a0cdc90e42d7810e0a4403f81c5017a06540f388750b4a1e1c35582d68b4b071419b8087052202f40ca81e710ea33a40db81b30c861ba44a785a511610a460e28027101e0a448388571867a0cdc31a85710a650a460f38195017a07140438291090a28544254291901e01fc0e28087067a0cdc0138ff3052206fa407d1cd101d0a4631a82910a6521e60138a8d038121d604384850c7e38ec432486d928221a6376895c90cb21944a486e31285219637686e512d5212e4b186e51281205648786ad866e0ce42bd8372890f10b442641e780fe0714043833703ce205447f41e78d5a065405e807f090a) (ReplayFast.packedGroup 6 0x21e2ba801a80ef018c19b80250672006c23f8077021a065404380f5017a15ec14883770fda22e20cac07708fe006c03186db00b2065435381cc832b006c23f80770366043421480630db6016c31982e525421b7434f819485cb0cf419b85750a6508de13686810db906ce00d8337067206cc1ba41e38c7608da0d9c01b00ee018c02c870709090436031825500ee11fc0868087239610aa086c0630222006c19b833922c60e5423f8077073a0b943858063260e06cc0c5807700360e74012808b00b2078c086841b0bb5078e03180590e16062c09b869f0d4a078c76f41b3803600940d986d1095e193c058829f0d3e3fca257c07700361b44242c47f0c09078e32a85da8367006c03183370672169403b847f0399065602c81cc80ef006c01286d10a1e02cc03181950572078c03b8485021e12bc38681b30a1e11fc347839f072a06e411c85ed14ee12ec070856b0afe32742c3c3f1125115fe30a83ce8ad71e7c3d8924918b512be0ca801b0572078c28786d108fe018c012808701662834124899e890f121c03141e3804a078c00d86d10a1e02ca243c57f114d08de19e83370dd9078e0ca801b0da202bc11b87110e12121c11b87090e1a1b640ca863f015e1214031818d021e006c368847f066e0ce425788c10d6619c41b9837509de155402d84950092161c031818d073a0ce40429275170e078c40286bb0c69078e3aa81e3113a292444b44af84d6006c031839f071a0cdc19c85c70a0a27c429181b706ee15ac0428a30832b12bc242801b0da200940ca80b4890f23b424388fa8dbf018c19b833906e60dd402d85828dbb193c3198ede846f08dc03146ad903a235c37488c2895f006c01286d1016111fe00d8337067212bc356828704fa395436891bf0c4611fc2ed46db86721dc2368c0630ce70cdc19c85a4895f006c0318337067212bc2d2c05906e912be328867b053e2a22229ca5500350a662d2923e850b0a1414c442b8dba258a214c6df0e42021a172c5e3095d0a7e19e833b0dd508de0c691c8838b18ec45f401b922a114c14f81c5003608dc37e86db03cd08de0e282371219006e475890d123e006c11bc91914ea243419c8429120e48bc53d401b8dca021c013801b004a1c1c48e82e505be08dc46480a910a202bc2158906853f0a7c031823f049222ec45593070412236a14fc91d017e0a7c3818914853f247405f81c5121a178c54287151229071648a81c5053e143c48e429f804e006c01280bf0e3223ac16f88c9015e0b9411b41c5838a2464483841f085a29420e2c4bb06760ce4389829f017e24749198df310a20a0c20b81c480c720fc33980630dce209a031c6d100c51b9e41f833706720dcc00d83752366470437346ed8b6615cc299456f867a0ce42b746eb84d618fc31246e985b62292246c67b0c663f220e6c5e3032a16da031c83f039a021c031870709191b9e4218b4d105518d647482c9116d161e17e82f711d107360e686351046161c41a46df90da23da31ac0630c6618d441a46b78afa24ac8e08429150d18d60e6882300c61b9441f8635108d161e3768842839b018c0e6870f107d0736031807f0222073431e88bf108e161c35b88348dbb2b1c4a046db8c6622fa368c0630a1f0cdc19d850e8d6f018c19b833b0a1e07360e6882a8d5b18f445f456b867a0cec5458a770ca6094431d8e2c84a30cf419c80210a950736013801b004a07341288831107e018c33d8651067a0cec22986250c6629ba128c063039a1de4417883f0ce6107c42141cd908e20fc031833d066e073431d85b314b614ca0e6c6731086094419b83391072209c2ae8241103607344c5856b10750736120881b0ce6210c12888390fa21d640e646738d5a209a2c3c08700c61b84421883f154a11e2128c81704a220fa0e4c9630baa254a031c8450392161c00d8a5900be018c41f91c10ce61c4c38a857b12461adc93188cb05be23c235bc5870036296402f8063107e19cc2bd91bd105519ce33988428d570cdc19c856b8ad60dca343c337067217f41b946738ce6161c52c8027004a006c418805f2382108c4174673839220fc38c8823108a161c00d8a5900be0b9416f8751102519be19b833b0c8a1012324c39f071a170c0dc85c88c8f071c3f24643805e4032166c2cd14a500861cf802100360e54012833903ae0a742f34559915e0ba446742cd859a1562318c64f0ca21c72316c27b126918864ae89530aae25322c3c587107d15be0e7856f0a9d15f6495857d085a10ac4a1457d90ae15f442e45b78c4221542db88528c4318842db842512491886498842b1241184638a87030c0b178c2edc6050bb624c421789368c0b215c42e842310a9178e1ce833b072a0ce42098417019e12d220dc33b0672033c20d45db884e10944a145b78842107442b45878b0e395a246c0270036009424645878afe209a246ca6f1061079e0f380bf11fd09ce05f827312dd0b3616f82cd11850bbe24682ee85b30a1c16c429986160a622bec429149d15c60488a3c8ad317ec3084561876647d2288c2e314f912ae0178344890304442b044798c662892022c3c7008902fe34780be87b330f47e243a3878e4c8218ac3910fb50c061c78e8c85df022423c42d98506389216bc3911f010b4e1b88e1a85970ebc8ad42b389ca1eb214dd1051ac1099632792aa848f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e010801b004a01fc3858633010e160495080210036009403f87090dee178c3278063066e0ce408685a50b6d021e0108633046e193c00d802500fe0b9434e85bf053e1ab2010c01b073e0e3419b8339010e03d401080bd0b8615941b940bd8042021c012807f067a0ce42fa85fd0a95008607a80bd010e006c012807f00421a1c3914021810e006c012807f0d0e008400d86d110b2255405e80f5004a01fc38e87b9084e24ca07ac0bd004203d447a811104d609b446682c711bd044601080f5022224ec043802500fe1a8c1ce8337072a269c45f86551d522564499849717a1044601080f512aa021c012807f0b3e0cdc28785ef124e269c32a841f126503d6043802500fe167c19b86530bde269a05ec087004a01fc05e87110d4e044432980f48223009403f80bd0df6021c35387110e1e018c11f8167022207844d340f58222269a05ec1cd010f006c04386ab010e018c01080bd049a22b205ec01b090e009c10a82730379021e010801b010e15bc4a9408781ea008400d80bd010e2a8a07ac087004a01fc19e83370672079c14c8a7701ea06545ea923f154e152c12886bf053d06560108952810f006c19b833906e6018c010819500b6021c15880bd8aca254a043c2790372006c19b83390dbe0dd43298025066e0ce466f83b90036018c02c8021017a12ec1e7879d0f12021c1aa40bd84d60e741c680bd021a06ca07ac025066e03d46c64111866e078a010c01b066e0ce40e48a070a6a07244ae8021115e06e40da89a5119e009403f86d90c561fe43ab81108393072400d848700c6009c50f4279804a0cdc67041c98a6a07220f3c01b114e018a086c02500fe0cdc19d863d021a10120f1c62301790786012839f066e0e545958bd883931b7c00d41c5804a0cdc6744021804214d40e281c903f2160a0e4c021042a006c01384870379071610a801b066e009c19c91c306ed008610a801b004a01fc1cf838d038a07240e2802103ba085400d802500fe0cdc19d81e30d3a269476d852317aa461a0e4c6870b9107160e2821504e625720e2c2150042077491f8edb04e607240e3802500fe1b6415181e10eb21fec32f86290c4e079c0e28929015a143c30241e7842a009419b892f0cde438455e4021842a00840f382738036121c2b9829883cf006c031889b0af2229a010c021042a006c012807f073e0e3419b81e70b92226c2bc8bd317aa269a0f3c01b004a1a1c03f4021842a006c012807f03921a1c2aa802500fe0e7c1c6833d067626942e4863b036e079c01086fb12ca1ab20f3c02500fe018c44f89a704da093c35641c98aaa085400d8063066e0a6402d837c82d304747a54167839222f2086c69f1dbd021e13d895c804b009403bc063032a016c00d402586f2009403b827303ce05a438f816708a609e4330838d073e021c2e1863106760ce45f68edf0d82104c2db833d00ee00940f3845304f2198419d827302d21c7c4b2838d073a0cdc2028a33021905a60b3845300ee00940f382790cc2195c1c6839f010e09cc2e1833706760e5419c84bb0dfe05a41f5840509ca006c2b685e70ef6340c1e787a10f5210c467b840b1a2905a61bc827310b609cc494842102d1090e3608417050e3b7a0b4c077004a079c0b3838d073e021c13985c306760ce41f8816908261394686416984e624d20b3c37904e601dc229802503ce09e4330863100c60cdc19d83950672059c2098417050e033c76f86c11d92101400d86db017602142c38c5a82cf05a41218167038e09e4229827305ee254a121c273004a23da0b3c16900ee00940f3845304f2198413982cd02cd05a6139889a82cf09cc42d827908a615541398077004a079c36c8323126a05a40b3842112820a14121892885ef15b400d42cd867a0cec17e82f712c6259447042af87724c94857835884f309cc03b802503ce09e438e4285910209ce19b833900360dcc03b80250c06079a043c453010e15cc00d408788a609cc043827980ee00940f3801b0e46257436887b90c5909ce2298077004a079c043871c8223226c3238952821b009403b82cc817f44c4872879c804b009413c80bf003604343688610804b01dc01281110c820434139802703820924031411180ee00940868279017e0a1438d8651073a0e3419b833b0672101424780ab02223b7c36084130bb50a1613c80bf021a009403b839f073a0e3419b833b0c9e18dc3808285080a123c09681111de23b7a13cc07704f2259c4af8025055e1c543b0427980ee04344a3833b0672106c49c915304f1106e08680770846251a13cc42f10bd09ce1ce838d036702bc247866e821b009403b833b06721ad400d86d1036619bc086896710be109c49c87b908261394139410d804a1ad4086895d004a006c19d8339036619bc05f84e508260434368862c836701dc031810d036609242ac41b392be043612a8062804b0434012807706f206cc13c80be86f31b4400d410d804a04341bc41b38366259a1bcc30b055e1c0419742798e0a15f20e6c063073e0e3412a82490b910096012807704e61c5c00d86d10e3209e44ae41b386f224ba0cac6db0035009600d80630ce615f403b82730e2a018c0138025016a18e432482e5049e09240de410d80c600940c8818b016503d619e83390c4225b453b40bd86760ce435b892b0afa250c20e9153126d) (ReplayFast.packedGroup 6 0x3542498172807b006401e8053037500de10f83b9066600dc25b8fbd2446163c3cf90a10256331201bc4d90b9e0ee40b690b70f3e1e743d0877f0f121cbc6738037184505b691185cf0b1e17e426c806907720ccc3cf879d0f421e9c3d8877f2106428489087890e5e1d3c21d816d006e45e465d8ce50a6a41541e483750a1f0e444f985e682db05b460c4423877242dc3cf87b109b2279a0f1c1e31a16059c0dc8423043e13dc1188085148a330470e82191d15108e2118ce289ef07fc10f85f9010a096a214c4590b3a0b320b3c3b90372059c27b8fbd1a36165480c852f1f9610a42b044f78372059c27b8d1b19ce4064911810f0f3e04ac3d88f0b198913de26c85cf0f2233a4911879f0f62143c27b8c248a1f488c3d0872f0f3a1e243cf877f09b200da0b3cd0d0f22342a024c1b90092059c1dc819518b5059e0dc81670a1d12b626c90b70f3e1ec47328207895a081c3f1450f87720654685416783723ef40b34417a16e1e7c3d887e282cf059c1dc819482db13648658c15025643bc1c790d9027204843f1841702d9059e6718d0f21ee1e7c7328423043e021484e81670a0a12be10c902a82cf07fc2538f1901523eba024c049095e317c6308ff50116059a257c04918c2317c02481b918b6136462a92230f3e1ec41f2868f02424922024c1b901d601242578fbd1a360ee480c852f1f96043c1f590ab0d1e15842cb8599174e0f82257c04903c73ef46854049809212bc0f18d1b20da308a0f1c1b903c6309467484d924461e7c3d884f7843e29144f38cc6895f342c68681e3a0da078a024c1b90092432c67481e319cd10fe016922687e7420c34d81210fc6086421f8b4307e628ba256c69b132e11ea149c293051a053c75644979e8a3ffc1bd44938e9a40e2243c69b09b242dc3cf87b11cca3e120cac195216d12161f887e288ff021c25b447b8d363afa230c64b0c9a0d52229c12b0863024c217d06f05ed10ae1e48b2d1d510f869188fab1f1101362c98792806f00dc01683e122f201347158344882f035420b4429821e0e9e1f583a6884b264460a4423a196307a210c3c906220f5220bc3eb25090ff609090aa87ef04844fa43d587922cac6fc82cc874f1a3c85542d39e320b4a0dcc1b9199d0a661ea869513c909ee0fb83f683730e9c14c827b037207dc62983fd2046105a20ec21700e5105e1dc8333082e33621feccd701d62dfc66d90f721e61e7c00083fd07ee47ac66c43fd9e56336c879800113510fde1d482211f9614bc1fb83fd0b961a840ae441b8116272220bc7fd0436282c3cf810f01ee3c4c65c43e7a1a201ca1d3c29903720dc41d3851f077206cc66943a79fea336200dc01b0b610e7e00d898e873b006c23d439580363ea21c6c01b0c390de600d861e86eb006c56c40c1803603021afc01b23fd0cf600d835e8677006c8134339803644e219bc01b208d0c8e00d90008143006c05043118036441a17ec01b21f10bde00d905285e7006c84642e5803612b2168c01b1bad0b3600d83a6813b006c04e4029803600a215fc6c309dd0ac66b58d6485333334151829881db00c40768f188547085c85142a18442148c1f28fef21ce41da14fc1f7044217fc2918fed04b607ac6f6429984f6314a142c3f1068109ee13d876b05090a1e10f8a44850b333c66983b9050a06cc66c428584f638420dcc1b9182d09ee0dc89d284f31a2c162427380260e22136c3f109a2445a128c3e7230d090e72d85390689079e32982f2839f33542658cdc8373094466781b90486079c0e780491d0d073e3fe879f1e5609b40e78c5284db376c63d42518372090c0f38ccf009209447af8a61190109460dc81e7199e09448118c8119ea1ffa128c24303ce333c01b804919ae43cc8128d6e8373079c10f83ad010206e409a8cd28373333c19983b903ce06e43fe879f075a087c040812b21b632e20dcc1e70372408c66c41b9999e090c0dc82510ffa1e7c73292570486079c024909284a300dc6b690f31add06e612181b903cd090e0f38ccf048609448118cd923ce314a128c1e7048601240458cdb02ce33648538c5284873ef40f342378d8628aa0f3cccf258e33320e3c3b924523d743fe926105a23cec27b862f0f42071c39787530542483a0f1c3b3044617fc27d81f90f223cba0f0c44f21c5074e0ca87fc839f00ac39281cd82463c120e4c69b0b561f7497841c58c1e11820dcc049204906ce1e881958f3e399441b416784420eac297834d03f21db20b0c08b12f105760de81c3034e1914312415b803623f2088c1cf0ace200a086c6a7075e1fd410a931709260e8443841078b2e3ff454940f582b605940b0815d13d103363208f1c817b04d4870806908aa021e00d809320aa041c83781550186033415f80b080ff0ebc4d5407780360c4489c87f680c7006c0e981d90051009e7258e0b2259009689688031c9500861dc81dd2266102c262879d0f421e243d4900506aa00c42ad805f01aa10da00dc02500fe00840138713073e006c19b833906e60e3404385750b860714012807f0042009c389839f0dfe0e5400d83370672018c1b9856d0bce15d40438aa70472059c675402780ee008400d802500fe114c2bd8661017a009c49a8941084a107442d80ad125102f6010864f004a01fc19d83390826090c2f140278042006c0138575037d)) (q (ReplayFast.packedGroup 6 0x1e247538f5d201e0fac20f8b9d1cd22c7c110909e811b00dc046835302ba3c3c843415d8092057462f408d8092023462a40cf806e01840248c5d228e163c3cf879d04321d743c4928918a22de482b408d811a033c1dc83d10f3a1e24230879f0efe173c030804906662d6c62e858f009a420c10c840b200a110c8bf8355000200ec2848242819f0234024858f02ba317c2fc8b61092a00dc231806102b203ac1dc83d10f3e1e747328789043216ac347869518ca10e43ba86c309ca101c067871b0e3e0d5c33287d5006237bc0f6408d811a15f20aec08d006e012463087fd0b1e1e7c3ce8e6508ca31541d4815d18ba4a2462883ff1355057601b8049011a31843fe879f1cca119462a83a90b1e0d4c10c85ab0d1e1a541c2408d806e0ebc030815901d601241dc902304423efc4a287770a0a14b428d86a116c2315463291871e223b0c271879f0f3a1e643bf878900020d041ab83eb20cd00de03080490772316c01b819518c100de024806118b60d4c0ac8037055e318c8798001077242dc3cf911118aa43d46008ed918ba1d0c3d884df16c203ac2978fcb075608840fb8fef07f6100c81f8f9102ba402c057808d08b241dc2e542af8772012462d82af03663182157c06106a6056401b83b90092316c85b879f0efe137c2aa85f7204608841b98c55082e0fc40008341055e14143e992791e2a1112242c5950bea179a222cb0b161a17d427a408d98b6056462891e507d607cc04690d6809b1114026406180c21ff21f9c7f3065a30f40f08775254a051c3328def2476150c1f9406186660ee402483530372018424284a90a6a283c62e8b610afe139c6ca44a99da6121625483530372012460081f7090912a6254806106a606e402483b9066614d662d8c5d0b1e134429a83ce8953018402483b9066612a22bdc6c91c6d071e11085f70b2a076c04481f70c12184c59590bf0d5e48b2030c06106a606e4024857d0af62d840ed81c7180115ee8118c54857b12fc15e456788824baa030c04918c60d4c0dc857b00c207e42b38485811201245b0831d0909159e87b8f170ace15fe02492c518a915f60248c608af70d4c0dc804918be15ec879803104d115ee02490f5180115e61d58fcb07f640222bac049038e31522b7d18f1801071e01681c680c30d4c03081b88adb022414f4539a18e437a030c04918b6018429c8c5c8ad7012462f4567809230020b1c59902c515962cb92c0853b018c14e443998ba316c0f08c6481bf1f241f5876901be10e21cac65d0cb237c21c2c38518c90d6615d88a2863b02241ca426787720ccc3fe821b0b1e1e7c3ce8e7d0f2639943ae80f70f1200140008e290b5244541ac83570cea142c28382670c960c722adc11f215515660258ce88a970fac6a1453980920ee41998c5b223e164429ac79f21424324628451f817e32b2254d20118b5124e2ea86f2890b012462e92f300623bea1cac13105de28d20aac39502a900fe2fc8263040a3d8c01f4423a22232aa20bd11118b5018603083b909a20f3c3ce833323b10ff62ca876683a710f425f919f226104d626c81b8817b3c6493240539d7a04d422a906f20ae0ec403481d3017a0dd43e1805283a73af40498455026a1dac1d890168093471c02440538952123a024c053082e01240e983fd010a47bc67143fd80a60ff41d68353069a141420b804903a6108c29a8d0c8847147c1fec053082e012467181d387fa02148f7906d03a50ff61fe842306a60eb485c81b921de04ac1dc90b70f3e1e843978e650f62124c6128485198d0ff61dc83fd036633a21fec3b906660d4c1d99019044642e4087812b037232ec60c84d9216e110487a879f07fa33aa29ac2192151147e029842386a6108a249c4d9040d12163a1907b21ad108e1d6842283a7074c6744423a0323844112852f1fae3f2c1a6805b1f850f861d680691dee0f841f5859b08e210ec166441780a6105c2498d0d090a342a024c06d06a6012220bc41707720ccc1a98493010a44ec10f909d0372291485b8fb50f3e14143a1877f068a0d04001842309ef435c6634493a0da105e0368353227600dc20b84858ffa11ce3cf8e6508cb163c214c2191c05105e214806d06a644ec01b841724c2310a214c06d06a644ec01b81b9082e0ee485b879f0efe0a1421444239cca108a214c06d06a600dc0dc83b9216e37d46124425a5ea4262211c58f08ca420a142c50d0509105e03683531d2e00dc20b9261183d08de1e48236882f01b41a98e97006e06e41dc90b71bea108c21243fd8bee11ca1c8c1411ee1059e1e4842882c71164166405380da0d4c2aa8049a27600de0dc8049006e014c0b1839102cd0fce2fd8dde8723317c29483711fea0d3c1f584d90772105c63041678372014c024803702ce317a0f1c651012627cc7c941678772059c85b416d862e426a0b3c79f0f62059c62a84d90909059e1dc8c6107ca315434783f107f9058e024803718be06e402983b9216e06e402984d9009200dc2e783b906661e7c3ce87a10f621e24397816316b63004889917901ba10241f9804e82c7014c0248037077206e46008c61219616542f98c5502c63f2c34783eb07f9014e0248c5b006f078c0b383b9066606e410f803700a629149438cc480a702143b283910716427408781f7043e13642fc84f704c22cac18d803d1ec2) (ReplayFast.packedGroup 6 0xa841108421016e02c41be8e1f06c60064021898703750d6e03580931f1a010415082210bee0f1c2ca8275015202bc19b8923206a1fbc1ad89612476099a22ed09b06160962222ccbd066d10e62fb823121360c2c12e416d878e16542fb8b2b087208c40b64439a47640c46e64421812601ac13b82751fd641bc83b9031066e1712158ceaf056110268a391352599100634582c087ab0ecc2ca806907920b340b385f704462cac1ea4303860644c2076c5f501d90f9e4f98db105810f5618083958b8e38fc93843858f3212fc26b8d1886b304ac8ea42f189b24ae2123c697048e0c8409c8fdf05e10d5e08c84410e8109b6220811904d90d567ac84b10ac6324206fc3ab01be48421a9c1471f710d3608d844107e2221a19ace1d06b1095e08d82568667200c2f4431383ee00f499a425f84621b14193825e861b08c4192825c84af11041f884d104da095c23843038f3e1ec415e43018b2a0f2418082cc81333d4c04c802885a70c4471b42678b8a439c858403b84ce088c3c890e10075099e0008c590002088481185f706a61654133803b06e6085c1d7877703d6199c56241e5842e0792133c55504cd0ae61e4845b213627cc8ed42a38cf63eca150c5170901099e62c80e119c1095e3d7800321d5090e08d8c6a83d7340432d8d0683cb46d489b8d4a838b059c1ea419d8982329201dc001007633f2024c0e11af900ee81180011a02167c01d81230bee167c01d83530442012411085f70b3e00ec2ca800106a607dc67089f10a0a3f1c2e291c30a02179c2468a9082b713b44e2410180d604dc3f540f780d6056a07ac6f921f500ee0008d032046000401d40ed86220714357403b844200ea06fc06b08ba0b32067c63d06221aba01dc5f70b2a3164034906d076644ec8ea8cfd19c22e3c60e8fbf128a33444c8810f005a14b428d8421197e33fc22084c30f690036144880312c100060068a61019e00ec0008f16819f1ff43cf8f2b019e000400683b906a6307c10d858f01ee46d491b8c150372432461040cf80023094110803b07563f2c2978517019e07e42ff85391f61033e01d800106a60d32046cc15023203c201dc00d007600ac392803b001a02347584049842e0ddc561403b80760122046c217001901260008c188073047c7a64001801a0d4c0fb8039000213f40dc8101042a3adc01c800106a613f479181b88003003400080bb06a601240dc826901d20874121810f0062022424c8b831e1a048c979819d19c6139c6724039801a0d4c19a808d007207dc08e812303722e046854039811a0004006812300710236000800d043646e2024c00100920032033c7bb02d101268b4816880731ff43cf8f2b001a099c0678f56800300341a98039009207dc06f800104ae02340dc808901d209a4033803106e243cc076400181be01241a980011e1e0dc42948f41069e06e41f580f4820314a416940f5801a343426c821707cd000601c800101db012468d40df801a1564024c04906a6463c0fb8fe1055e06e4006811d0092463c7f082a0809308840fb80390b9e01c4006804906a6037c2aa8ff50a4617fc8db83e5053e15b433c80e1238649e47f781eb218e439c13b81b9034e154c2c2858300b20ae433591cb04b208cc189830d210a3e4c93a928b020203d450140df801a03b48038e7501bd03b601c800d01da0a8415190f300620792151c1231b090a8601c804900020742076c22103ee0034070800101da07961348e748003003487990f7000242b201cc071001a0d4c150804b00720794674825783ee2e04199408d82b233d201cc071054234840fb800d07720d4c0468303170206e426f8039079d023603882a1001a0ee41a98303054606e45d781f7011209a45a98f0d0462023412b42a3854601c41508d0c860701c4150855900190a8618181f704420a842978f19001a0d4c134833286070a847f081f7054240fc7fa892320460d4c110909f1f9619141f5852f1e320eac00683b907f602bc13481d5037237045fe908f0ab50a860fb800d06a6037c1aa80df0606043c0fb800d066a17fc1508d44866b037c0fb800d06a60cd2181c1f7001a0d4c1818355a31e0cd61578333823a06e2181c00d038e39d2157c08901d245ba151c00d077242dc01cc0390f3d090e8dc800c83cb048c68640df801a0ee401b40d9879e1e7c79581230839033e00092f2811b0854505406187f2122a01dc2a3001900e610b8fd0806f085c505400d806e0124067800d18be3c3c78b400d8092023463180d921ee1e843d4879d0f121e9439385250f3e018426f858d16b62d7c0678037077214dc2ec90f3201e175c181800b007600e400684090cee057428285070a1645141ca80de82bb157c19a839481b300dc06780491fc23182067c0d9019e01240468c6318aa00dc630815d04423f9c024808d18c6318403080d918ba451c3d28525006e31942ba8c01231e44fc62f415d809214142818a3081b3023401b8061009205742aa824316be2d6c62a8c6309be432c60081ff05ea3194272860313ae2c4c54e805913fa03640f282191599079611c824915ae079457f424382ba00dc030804918c23154865856e83db100482d415d8092317c0ae8049011a0ee462a8c631bd2398a0aec56b06a60dcc024808d006e0ee46308c5518c643dc6fa853721e61e7460080310002))) (q (q (ReplayFast.packedGroup 6 0x219c43182c910d6380437d895b03ae0b3a05bc22105420f1c2ca85f71656005c05880b70972463481940b784420a841e385950bee2cac00b80b7018614b402f9023100e10141f382e71a520582061c22105420f1c2ca85f71656005c02f90231f7e2e8493c83931a5240c41aa8f8d005205440a780c302da109416c80c9149a05260d483b500930124650405f878e16542fb8b2b0542088481181f3038e0524296805f0312028c05781b7015209d422e903106bb0cdc1be866d122e213c21689048313017c0a4852d03e60f1c2ca85f716560a8411088c5031209fc118830d12c2117484d8187031a06ac36286cb0cd2461c71f809508da02d401480cd06ba27b20c4c05f029207cc0e383c70b2a17dc59582a10442408c462801709c20ca40c490310871138611082a1078e16542fb8b2b00be005c81181490a5a07cc0e388c502d607d40f490311c4610e605a8807056b03340a5416b85420f1c1308259037605d40c3801902d6051c15a82a39bde060e93680d2828f41cc0a5405f829207cc1e385950bee2cac150822120460a8c0d881b704ea11748188017005211b402f814721360ff42bd414785420f1c1178def028e0b3a02fc5f7029207cc15181b104420a841e38595165606dc22e801704ea40c4014846d2046017c19680e31c6e201c059405f8bee05240f982a30362088415083c70b2a2cac0db845d002e09d4818802908da1a3c81181c700be098412c822f1bde388c1679199084a05b40c1836907d629342f2872110fe10e469f4353803e06ea151c1c7078e16542fb8b2b0442408c0ad823121360c944f989ea82b70a8400b80b106fa05360228e22829307cc02f83c70b2a17dc59582a104423efc2e283931c42053493c8149002e3e340ad8294829308c40a49252838307a44c3815b9c460d4a0a6c5f7044217140f983c7029a056c118830d084e426c0c381c11e661b14151415b829a088493c8fbf072617dc2e281f3038e017c1e3859516560a8481188c5002e40c47c682f3052a388c27080d3081e0df42838f3304ee189434e84c702b6063458945078c7a49b2270c3c70b2a17dc5958e232062043c0e38221204604e40ba817902ee055c0b6826104ba0da40ee81a90bca3ccc1f58a4d0e4212a427084cb09ae329c7288d8289c30edc27084bf1a8e273c65644e19a9232cc1ab8dbe883b2d0459e86e315fd053611085f70b8a0f1c811814d084e1072222c11b18e910e61dd830301e210e41e784cb1a8e045c65644398f3e1dfc8be8ce2884f17dc118909b0d8a38d220ec3c72046088493c85f71f7e0e4c0f981c70b2a2cac150801706aa3e3428343b5942629a4539414da55e05321adc16d03ee0df20f9c05f078e0cec70e813718ce16542fb8b2b05420884811835b002e10740f983b5008207dc25c857106aa0b3c6f7801f1ee507ce11082a1078e16542fb8b2b0676005c72f8a6d20620a3c20882d9018603240b681f3066e29344418877084e212220ec1510839005e00b80230122261c0dd8275052a37bc7b9441d85420ed425c835502fa13bc43d43b58542022c408835505d209d479b826086b70f1c19d805f026e319c2ca85f716560a8411090231f7e49e42e290e707261a3c1ad8f8d06aa0a5409c81512476030c0f983eb100e3ecc7ac84bb076a316c62a8e8913061d241a1800318a6460462843b59ca20ed47448ce2876b1cfc20e435b81222aba1aacf8d059d0cee110843908ba07dc04542cf852a40c48cc836322ea0df20a6c0b121fe070c05b81f71c3e052e1be836280bf0d6c864835b029a01ac1e385950bee2cac15080931f1a08d422282a1078e16542fb8b2b00d60d6c0a680931f1a08d417488c52046088422d82b9021e0cec2de852d0a0a06ec00c80c70a6a201c93683eb01560f9c02f8f930272052c230831b047e1f543c582cf076a3a8463b8c8906aa1d3c74443b586821e0c3c0874d0f420ed463d84e119590ed67628c8509b205ba167c9f119c633b41da8697159e2bd41678ae288c314e47b6851115c20b3c57440c781260a84045826104b6031c8aa80b506fa49b46e640c788b60f1c36187d5018e052c7dc42b9812610841388807016d08d6049822124f208d20a6c5f70462053415c4235846a099a1adc35b038e1182285ca651969140e0db85c485d307d481882d085bf0b7c1748ae305b62c02174c2e905c62b7a16fcaab159e0b7c55c4461878e16542fb8b2b0542088481188c5012604942308ba10462050c29681e321350586110808b02c210e44bd82e9059e26343e1897c86b70f1c2ca85f716560a8411088c50a0613bc285835b0841142e1e3822103ee117402080f700d6024c7c685950bee2cac150850b0a6911762fb823108b9142e81181f7118a0a841e385950bee2cac11081c30a5a3fac285810f00d6006c28280930a2d14d6799918b1dad145e0be8b2b07d6201c1f38f93027214e428b83bb21660f3c3cf87a70efe1d3c1a0816f1a99145e28b853502dd14e618d8add1ed914d63a5874f0efe3a241a08d828a2f31f44f88d4e8a17024c30b80b68a0701ac0498f8d078e16542fb8b2b05420884811808b0872142c1e38221011610e481185028a1709d4818833704ce141e1be816c8a070df424044a9936a267417482cf13b21f0c4dc4481933626cc17482cf139a1f0c4db44618126) (ReplayFast.packedGroup 6 0x1afc8c3800d072606240ce832b02f23d4c2f581e5812a0a720cec017002a17d42e28b1102a227cc2ca922d1656062435f9187001a0e4c230809504ea06720f1c2ab012a06767a98336831300542fa8595002e2c441d98a05031206361bb841a8313005c00a85f50b8a2c440a889f30b2a2814196818386ee28020a8c595071616d4515414f89da053a0a3cb6b17962f745ef801d17c101160c689ec802b005c01d85950bee408c1108945245a17141d983af1656141428d852d14561fdc0a381f703b613c400d804502a205e42f585010a9e28740dd828f06e6005481a41798442408c00b823f062505464f78d9b0297367c64d8d77003a36920a3c2210bee48b400b85950b8a28ac00686d30c3625141d7902306ee13b47048807098e104c5858b15083e2c3a02bcc9701c235d2022c7ed0d7a118200ec02f2469005e00b801d008a09ac8db4045878e15044fc867b0be616544b08b2b0a46231402282d90d8607c42c18ff30c6640dc44c8624808b17cc1e385950a8225844fc8b2b0a463a1446290fb01ea1cb437d92f9028e07f40f8840f141100761f280178b3e119c00b8057067201140a583c70d421aa400e844f0082055c462862507f241320a5c017075e2512069c18b032e123a02bc3c7008a01040ab8017146e0ebc46285950bee08840fb91af03b63efc4a2805704b2054429686a11e52189400e814b1bde0394069414b803e3c7a02bc3af078e16542fb82211f7e2cac12587770a5a0cbc0fa8056808b011400b8149875e3efa02bc8c504fa0a94788835322f501162978017008a0df41d788c5078e16542fb89450542244c7944045878e16542fb8b2a8037015c00d80451cee3562077cce501db333409f8cba81cf33b44f88c6481072bcc1048ad680b7039c00a918d01dd01663f68e0d0385015e158880b1ab5011626784c11aad006e2718d6b0996357200cc7ed1cba070a00bc8c5078e165400b8069076638441128f6900320104740815700360c0422b8167072a461c312856104ee18f40bc805722bd006e00b80191c22020c7408041076601a47b4822520320f1c1ac827902a203b400d90fd1622060c12a84f1008a016c05184c7066e0b7a022c3c70082055c8ca80451d4e177c18c90330311006e1e3804102ae3da4188819d230e06c400d83e300b23732076c225076601a42ca856101da171a021c14915f500660f1852d002e0ecc03488c5078e16542fb894505422cac18886251c7e025400c8275066e109c818401980d214b41d983c7128a0c4415088c50b2a17dc59586251ed20f8c297814b078e16542fb8b2b044a384400c80430376261c11e86c52135078e00b81c187663efa0d4cab715520b1c558419d878e01040ab9165005209447b44189878e01040ab80651b9a06ac1bc81ee80370104296852f012a02d41ef926d00360d8c00f805b0375061e39182bf0e39034e20780d28147028c947418380820f1c2ee82e506d105e62dd85b905a6070a0bbc9f31b6238720bac0930bc105b6053914082d700bc727416188b24ad20adc0232305055e32a9266829b05f44eb414985b60b2456d41478e461afc7ee40c78aa2127a05bc0b7088a32b205bc123022e351a00bc3c70bee0884063801708ba109c281405f86fa392a00bc0c7016e071c02f83c70b2a17dc59582a10442408c00b814d04ee09d48188147015e0d7415083c70b2a17dc59582752062408c1108fbf07260bcc0d4837d124644b4024414785420f1c2ca85f71656031c13a9031204602dc0a68221002e071c02f88c5084202cc0a380c9029221fc19b414985420f1c2ca85f7165609d48188221002e408c7df8393029200a2064cd3904863272063c0b7078e17dc11080c704620c34192909b0d8a27cc36586cd13d6061c0c680c91c7e053e26382de81931714508915e818f02dc0e3822100be0f1c2ca85f716560a8481188c5002e056c09280c70a5a03240a680b5029e07740fa898705d240c42368147056a060c34e867b027205e449e8ca51b5e34f41ab8c3e829f02d415081bb02d6096c00c832902ee0a8a0a6ca3f029903260ad82a1002e062c0ba818702d602d40fa89872062060a063c0b7204608841e385950bee2cac0e3815b024a043c150801700be171487f81c303d2261c0e08e2322be0fac31e8147030605d40bc817702ae09741b485e50e4233842548e51029d02de1e385950bee2cac1508221118a032405b813700d6024c7c680c7015e02a413b82751fd640c419b85c504ce08d491d8ff10c4a1a743f684f10fdd031e05b813700d6024c7c6810f0192017c1e385950bee2cac1508221204623140b085050a5a0ba47f581bb0036031c29a880707d60f9c7c98539027205b46438d791a96079426a873b0e9a49fa0b6c9f10682327463c878309aa3b42063c0b704420a841e385950bee2cac09b8093019201ac0b082e903760064462852d1fd6006c7c690230116031c130825b02da3ccc15691550d1a2a5427781e30e3505b611085f705420f1c2ca8b2b016e04dc04980c900d6058417490230376006446282b52046201a0b0c0b7026e01ac0498f8d019217dc1508221204649e40e1835b04cd053e64e819d193d03261e3833a8187022c13040b7878e0cec02f83c70b2a17dc59582a10442408c4628017018602dc21082751a523874818833708da)) (q (ReplayFast.packedGroup 6 0x1a7435385f50b2a408c012806901963a5c83683d50a0a0ddc0c8804700c611e40224047a046005c012906d06ee38442cf803b0936005400686a707aa16542fa80cb00d206ac088823d2646079c2f48987091a03d406040458076005c012906d2046167c24d8015001a1a9c1ea8e970b2a17d4065850503220ddc80c806904421a7412c8063144e08c437b91870f8628ac1cb8043015e0aac04a83e91bde034419b40258442167c01d80170936005400685f50b2a009437d80451f8e179c84d8501047606f2022c00d004a0cb42cf803b002e126c00a86fb08f2408c34e85f50b2a141411b8a2b02920e6c0da8099001a167c01d80170936005437d85950bea28ac1cd832b064e1a748c381791ea607942f44025801a17d42ca8221004a3f1c7df8393204600ec00b804707fa1b0c2f3850123860ddc02b80b30089011e00685f5044200947e390230b3e00ec00b849b002a1a9c347809f03ee470c2808485091a2a44023409f801a17d42ca8221004a3f1c595859f0076005c24d80151f7e0e4c811837700ae011404f81cb1392140411e85ed0d8a03d44c380c181820de44f6409f8b2a167c01d80170936005400685f50d3a0f9c11086f7213608f44cd89b70592270a022cfef1e320a740814025801a17d400b8595046e167c01d80170936005428282212046003434e86a70bea1a3c022918903ee0964118822f0f86051c8c3804706e6040401281e30085011e6cb8da11aea325c6ce843d005e12fc0919172808b167c01d80170936005428282212046003435385f506ee011c0d581b702224c8c3e1809f01860e6c0a38481130e27ac0608379008a022a061c017001a17d40238111264606dc81183770442165406685ea813f00342fa8017008e044499181b720460ddc2cf803b0936005411086f7019a17a2023c03b002e408c02b83770442167c24d8015001a17d412c80c3144e08c402387c31246010a006c59f0076005c24d8015001a11e404f80690766384480c818b04aa408c8368fbf049e0ddc282818903520cbc0c882810049027e811809f075e05447df859f0076005c24d80150b660dcc0b64151813e0ebc7df859f0076005c24d8015013e1a8400683470b2a16cc515839b08f205240da82af02a106d62cf849b06ee015c031ca27004a392c8c3809500c506a62ca851b0a5a16cc2de81c4813f027c1e4800d002e16542fb822104962cac0d481f7038e05e470085eb0a0206ea0d4c5f7013e167c01d801709360054006847906ee015c0b6912d031b093c4e4416d8b2a146c29685bd1226071204fc00d0b2a17dc110809f03ee071c0a88fc70386092c700415183ee08842fb800d0b3e00ec00b849b002a14140c490fb1c0206ec28085e9013205e204fc2210bee00342cf803b002e126c00a859506ee015c04f8fc702a2092c11d8e0e813f17dc006859f0076005c24d8015031243ec04f8149822208ec2f4409f802e16542fb859f0076126c00a800d031243ec515839b0a5a015c1bb822108f206340128e4b051e06940ec822f053a1abc0dd84f9013e186c0b6400d829200340e04149a04600340a4800d0076005c2fb8221035207dc8e181c30a021fb454880568353005c1bb82210bee00342cf803b0936005402b81511c62072c4b6860d0c321aba0a8c1c30fda44b2065c3b3223100362cf803b002e126c00a85950a3614bc29685b30b7a00340e280cb03ee0ddc48940cb8b3e00ec00b849b002a16fc2d9851b0a5a003412e852f04b208bc1b98242808f005c01d825903b608bc1bb81f2801b167c01d8017093600542d985bf0a5e00340fb8259045e0dcc023409997962f745f08bc516d600bc91340478b6607dc836852f048500362cf803b002e126c00a85b30a5e0ddc04c81a902a21a840f4859501960a2c146800d008e461c1cd81ee83530264297801706ee167c01d849b002a16cc2df850504b208c411787c3032200943f680428323365c61c8da11aea10fc6a9415189e2006c5894099813207a400b81110b3e00ec24d80150a5e0ddc2d9859501960a2c146800d0462011c1cd85e905a219ec04a91868197005c08885b321f6032a066c23d0901032e2f480b3847a272204cc03b002e14bc74b83770b3e126c00a85b30b7e0942021c0430351005600b8595002a0f2404c85f50d8628ac11a4099928a08d41c98015002e0544366865101661b248c38099036a16d42e0851b07560f242ca81790bd6140450e81bb071a0dcc81a40b3928a02cc1d9801706f606d43b18015079200ec7eb85f700ae075c89640b3802e00541e481b50b6a075c0a886c90ca2170428d83b3071e0dec7eb803b0486063411784f904b6062c0c081910962033406580b283af1654110823b03d23fec2e241b5802a0f2400b8595036a17d4361871f0e3a28ac0eb85e709ca248c72985c30a9e0e4c3068107152a27dc8a541b58bee06d2053c0a7229106d60fd80170a5e0dcc2fb81b484bb165403483b30389094612c822f048738240f9c02500ad07be04a82d0836b00541e4859503de005c0da81b703e628aa0f7c1ef046b17dc0fdc2210b8907be2fb81ee83e727cc23041ef8442382487e83b31fae005c01d805704b208bc012419d834a14d20c4c28906160c1c19940158442005204cc1fb035602640f74015802a17d42ca922d1656171400b8b1102a2) (ReplayFast.packedGroup 6 0x4e409f8d3a80871b6402484f30032020c36c84cf001a35fc35c83210085023e041801900921b6427886d9001a0c84267808f001a3412047c6b90085020e024801919a1017e34186cf0d0a0b3202bc00d19b5006602f91ad0032012436c800d18c61ae427984cb0db2015a030c3370161017e00c80490db2003427884cb0db2018402f86b900ad017e265893f0db2017c6418d6320da30d40169125070a162c28280ca80c3132c07586d919d61ae45a086510daa1b5c367831715060184077405f8776132c1e7879f0f62023c68740198092017c04186b9075e1b6400682210031020e0068ceb005e0eec265800d19b60474738405f8996012436c800d09e2017c35c8b410daa1b5c96d86cf1c8a27bc080855509961ae45a0831715061944075806101c203b2030c6190c16024c7c9405f80920eec265800d19d600bc0608e7080bb174456a40198ba2006202dc2ed05c21bc202bc04316820c6c72285cd13dd012602486d9171e005a024c6d90b3e01c400b404396824b6c57f40278406314200bce97002d007617082d515cd006610b8ad4802f088400c852303f246dc86380172186007409880e31cd500761108523075e439c7f681311cd60fe40c9848a802f006429181f9218e015c11085270af2015c00c82210a4646dc0068555003a005c1d2401d83f2149c1928e47037a038c0d2823304b6062c2028fe4802f00641108523001a015c722801701a500661108057001a00743548fe100ba009c00c8fc70086016c28580cd0191010e11083af0b8e165c7e386a900323f8400691890a1601246e880bc804f015c00e8fe100ba1aa43508221001a010c23c80830a160df40c6851b075e088401389c9144e13e40c58f1100c2461a021c057003a017c7f0805d044200348c480e70a1603d40db837d008503d611091891fc2003412c837d004d0336127930080bb015c02e84790442003472280cd01070c9404481f701060fbc12d40cd86fa27245908b25032e1b84589405d80ba015a05ec37d039501268c48147037a0df48cb804880bf1a8471087c302521154146827080bb0034110918901ce39141be8afb16421b8c592401d8442015c00e8fcb140a19f47d9401d80ba015c02f801d0199016e04481f700b602f2066c05f08f24c1c110800d0a16032411d824f135e268c10489bc819334bc548401d8442003471f8613003a020e19283290112044202fc221001a4624683801d21ce032469290f70f3e1e74795805f08fa02dc6768f050105032671087c3061e3e5a041c51f1965007668385051c7e0074340867f08fa43dc05b80f50f3a33b43cc802d00bf311c61b90e51895007665b8dcb1b8e00746c9405d801a015c722812700ba13b41108fc708f20c94194800d019a24f412781810316070c7f78e37037a184c1aa8b4900bd017602b812708f24c1c110800d1c8a141471f867f00ba020c0c78185032e04240648988810703340c0818b0212032450c405d88f24c1c72284ed14420334044823f00ba020a0a3c2591c322a42093c057001a391411080e701a5017626b8dbd076e26fc02e40e79c6214fc72440d3898e13b420e405d89ae132c6c1405787ca015c02e81332031017602e80d18a5e07ea02ec05d00ae0ebc110927101a64a7402b83af0442017493880d30b8a146c9168325065211b400680d106fa016e19280411ec2055c02d40d1938240c406883651c32096a02ec057075e08848c485c50b9214bc02e837714021664160830f1d7a4b4a02ec057075e08842e485c50a5e00342e89271245a462402c8b0306fa017412c80270a15017690c81b706c22a042308db302524b4a02bc05700ba38440c5901880bb003402b92db00ba08842e2852f0a5a464c35e805f01cd04460fb805b1f41039e00682210b8a464c297850501ce04446cd8db9241236d2088c0010295039e27680cc80bf093c04483771c96012202bc05d00ae0ecc80c8e17044a172409385c50b320b14297818280af088402e85c50a5e46241bb8059001a464c02480e71c95012602b80010091017674b822100be3f64020800d245a171429680891efa3bec90c81b700ba044202fc221245a1714297805f06fa270202fc5c50a3648b402f800d028e11b419280d0828f171428d852f245a003402f8329064a40c41be836506c638642bb825b064a0ca423685c50a5e48b40c0818b06a9017e02f864f0ca22c0c5db411186d215dc93680b48207100470e806b0599017e110805e82031b54367827f0c1619a2073c1b7029d017e2e2852d0a5e003402f8e5d036e039c58186d708c1039e2e2850505ba039a07ac3b719da00b44f89221196d017e8c485c50a5a146c297800d04b2398470c80f504fe19a4581805f0a1503d600685c50a36096470c8e6108da14b493880f51606040428d852f057202dc2f8850a8203028c7c6823281eb3cc433440d1835607d46e8898706f22822066c9d713c21b844f1408da5a605da036c06d0119030e8d7827a804f155401340c1823a49ba02cce0900b100fe1b8803e81670f1416c409f88ae413204cc59d02c102561dc8d9880ef390c03b40638a361592023c3491f0501160358374807713440af402586da0c52006d0230019005e7f98df303fa070a006c00d0076005c2aa879119be038462b4015a15606e2006c59f0076005c24d8015001a)))) (q (q (q (ReplayFast.packedGroup 6 0x44a4036808b00ba01ac047845b184a032e1e2846316aa041a047c3bd05e2036202ecc0500ba4304607405d980a2d44035846322da30340d58c130c0201741e2845b020d01b6036808f2252300c26890751e06159a047c06d2252049404990c900d62d4460591330f3e1ec405e83eb20863e34065406d811e3004231806d077a00da047cc251fae04940498fcb0756432403584630692023c0a18c010326180409a824d0216033c92582f682170e5c91e810b0d023eca0c9c221174104d6231860124d213b40918984811f04947e5834908c63d1c22f808f026a093430081059f66492a047c5cf2192024c09281050dae3d1c21d808f026b0884873408f877a118c300926909da20cc0cd89db217609042e989ac802b05dc00a808e82070b043448102820f0eac0b18451020e437200ac135002a0a847768193034a0ef425681b2834b420409a4193834a3bb423181b309b2064c09081b70369064e1de8193198d06de1e283ad21de087c2978fcb035202bc87f8156836b0ef47e583eb079e42cc3ce8f79198506ce1de8193197106a611183ad00d20f140b1845108060fec80590690b96171c3008fb2834b3bb41d689910256024c78d8cd907d604848598d15078a116c21741798fb2169a09ac3bd02f204d42318e75224504d61de8c53026a4164630413598a6048426c83bd223e1e7c3d8813482f305e41de81b283030fec82741798542060463083ab16c20ef45d1879f0f3a1ec47bc8c5104423f2c1f587cb2192180462e8c650d2e0af209acfcb07d6132423b8c650d1e4122071c3bd02f1005600a80e3077a057c0dc90b70f3e39943d88001026a081c62b415f80023bb462b40e3802a00ac39b8ba2802b0ef40c0815f002a0dec7eb80e2802b06941d581a90a4217fc11190192462171408783eb0d1e00520d4c08b090506960008fbd1931057e000815f1f9e315a0afceed193103360af83c706d627040664189897e44c448592d882bf17e41e4836b142e15044e08411081a0f742f389610d9207c428a8584811f05dc0af8189011e06a463181b5034a345a0dad0c9159233220d4c00d18c2003426881a91a2a06960d29132835300ac00690c9198e110408c8bab22e63cac347879f0ad23b1469141a58f3e3cac0e6408f811e0692066c5f906d6080406641a5834a051c0d941a5a5761e7c3d884d12192159c628415f8312057c02b84d9034a318c69090cf023e1cfc8bb8e88834b00345d88c6082bf06240af418d831a11ea0afc15f024604846294189875a42e41508189034a015c00083ad032206a46908bb322da088c68e81ab1a4a18043e541a9801a06a468a8abb1de644c20d5c6970642049a0d4c00d175e136407981a90f5e1ecc6f2872f09ee000c84b41a980d20eb40b383c7022a47940d483e0834b06940c441a987d6413c7bf41a58236057a0cac11509b211042b387b71bfa1e8c88f8381057608643ad418983124204664800d198d064667c800d19ed015e02b8cd8831342040c58cb882931a6c10c814882ef05dc89d8177031206441de8cbb03273de490241918256064480c8ce883230ef40ca8ccc831b0aec5824189831205dc89d818c831f116c1e480450a1e41520c6cccd031704840afc21902bd0626675800d19d1061610c827282ef05dc62a4149824205220bbc1771831060e10b8e6e82ef05dc0c0c3bd030105de09181768303048c8914179842e486a0bbcf050e7a1f7c0bb800d19d505de41b8ce882df00ac674821b08d105b61828309250105861ff930482bf1a6c268814882ab0a6c62841518776381a0a7c0011ae505362868c5e82972a5c7d6414983921f741c3919f0799051e1dd8c5c827f14343cc412789ba196c37a8eb88223318c58d80d2821b0004678410987523e9c8a2410189d60432064c069019103d6329836681df3af422a806b025a41bc0aa40ed824242ca073c257198d038e0008cf681a7000462b40cd87ba0e8a065d06f072103260958feb08fd03061418418817b10f425e869b08dd023e01587372575020e777899880df13441f882850d36260a030c2a71acd0176277814c80933a948434043a32e0cf200dc3110d662d2c2988ef68033006c8d6801919fe006c00c800d010601ac02484e30642010c02e806f021e047404982031d7a04e428283bd0642138c0008ec3192a1e9c3a7817101aa26fc605804100c101be024801b0106138c1908ec30f4e1d3c970816e80bb32c4017811d00ba01ba021c32109c6322c76187a70e9e010a024c08300360064024800d18fa35a46a7802f077a1fa41014083803201240068083011e02f408e811318dd02f68ac8c5c811f0c842718c8b1d861e9c3a780ef24fd020e63e8d691a9e32e41de84dd005e045c738401b8032003400d8cff04460d6480c810f1a2e34248d084411985006e02486d900360064041808f017a35ec6d58c9f005e047c88e873d0e761dcc3a6869722e610ec0498217048d02f604780490db213c400d801906422bfc05e8ca719160484761879f0f620fc426440bd93ae092410b8acc811f012400c800d18fa35a46ac8d5d248a353a041c0490db213c400d80191a7e04dc52f4019811e46b400c405d8e761d34021d2e124fd006600680190106023c02180bd0d721b6411083af001a017410b8c58817b0c842678ca3023a443439d874d24fe) (ReplayFast.packedGroup 6 0x110c30387c90f9a435401a80330a764bdc2eb822b093a1dbc18f80db02e1026604c8e971a190266198858d21ee1e74935925f1981020e00a801d00d200b40008083013234341118d0f19e20f1491090f70a0a1e84397901924ee0cfc1be919705e50266040802d1cc6342a041c0010542020c10f81f9173633c468683b3203246dc29183e509f602bc31f8fef013e402a041c495010201a401683310542087c0fc810d1a1e2e545cc8b9b21ee3d744df879f0f3a0fac31785050a121d742538fef037a3c64981809f033e3b1c1ed82770c4a086433892d7245502061de8d0e803b005400e800d0096316c02ed2c30029011634783e4803b007400a804500ba343c040880100ad020601691f702a243241368cc880bb011400a802d0c2a108a022c015008a0ef4028c21724a1011600a87f118b5007600a80bb0c2a00b420b4017876201a417e859b078e04cc58b84e71cfe0b5c1cf840d03c1005600b8c19002e005400e907f183d007600b8015054200740068c1f008a30046128c170b1e086c26f906507ad011660f8c01001a30945aa8ee31b2a308427583bb053230a200ec017002a307c00e8fe1184900766008ee70a0a309c10d84a2802f005400b801d00ba0eb4450810c803b005400b804500a20a8483f8eed075a01a40408cc11736334c204801d1a11011600b8015008a041402ed1c7029d011600b8015008a01468e38ce2808b011483f805109be343406e83d720321e84397804f03ba3f2c057903e80a30eb485c8cd2808b41fc02281511dda05f41e687a70e9e334c1d690ef021e04ac6848f07198101161e28f3f1dda334c1e283ad008a343c10f90f70f3e1e84732875d0e5e330406e804f03ba086415d902b1ece48aa00ec1670105005e0288017001a33a402e801d00a200ac9238ccc80bb005c00e805100560034674816f04363d5c347921b1e560eec3cf8ce51d7215a46764051802e005400e800d054201740458099016e336410b84df00a102de10d8eb124361cf4795838107761f7c3cf8eb907ae12ec26f8b7f19aa337481685fb107a2ed204cc00d1a1a00ac9238cd280bb00ac006805d01323b8c68a8b290776085c739409980ba01b6015858f016d01760068d0d00ba086c496921a80bb00ac2c7821b1eae3a6c795868f0f3e15a475c8d10803b005c00a8c5518b6421c1508c5b003a0334006805d18c2051c1e8879f1cca163c773850524a901760068c610752113c1ff8ee7030214145b08c5309be163c036868f06a20174244809905d61b242728e3d239e23e4632401d8542316c0068c611dc6051c773813107a21e7c73283510a3a2d84788858f01a1005e00e8c55002e33ac66690f70f3e3cac08e8f04802f007467583bd002e005400e8ce318aa00ac1be80e302a643dc73e879f042a3cac782810f059633b426e865b00b22c544e5819705c22bf200bc2a1002a00746758ce301ea17fc0988107002e04c42ff83af089e082c81483f903f213ec2919078820f17fc2758513065a30f207acc5501c700ac8f58ce881b31a9c1f240cf8c0613943ea83d8816f3d5c10d8b46803b005400e810d016e000406740b781a6000407a401d803a005405b80d9020e038c7f08d20820f038c68740d9816e00ac06c81071dc6491c66d4107889e163487b879f1e563994782810f01a102de15080b718b6318c1d48ea518be3b8c62990f709be03743cf87a11cca1cbc3d4804f020e12ba05bcc5b18c245b4771808b016d042e0a29282816f3b9c1ff8181089e0ea41e280b7173a14ac28c829313aa402c191862510522104350841f085a1224416880d094a4544778401d802a0074082d087021903d68538cf8819f125c67b401d802a0a84067801c81a30ea41ff8ee7203e1242067c0cf01a2318c62e82f518ca03d462991d70209041e282855d13763bda082d1330f4e1d3c262858d0f1a01b417682e31db903d6262858d09d63b9c0b085050d1e01b206cc02b23d6343a068cc5b019f00ac0a891e8818f195407a401d803a3184015815110c100767f0801c816f0ffc03f401d81a200ac0a8801d02fa39d4738401d81a2033c8b6802b075605441108fcb0a5e0f4473e879f0f4a1e8479587c10e5e3c1493b8d451a7e031c1fd840301b21a3c710801d016e1ae426386ee803b0cb4300801c81b3172c91e81572015033e0a8802b07a239f43cf82151e563c1408780ce81a33f8462d40cf8a5e01ac0498fcb1f1a49e45d081750c02117c08240c9822a110410c818c8107060402e406d82f20f5a02ed0411efe100c04190dc802b005402e806c80270464220801280db000460d405d802a01740bb403980723a0a009c591042e0aec009879a80bb01740368c271dda305c0c580ca81030f1c1d6812b1e923c6c229808108060e8422d824d04722cac2f585470191032e0068c24811f3f2c1d380d080db01740368c0108d63092036c00d184d017602e83bd054201b40658eed09a230941e9879f0f623994103808e81970174150806d01960f141d68044819742046108c15184a1a6c08d81d2811f159c65c406d88c601b45aa81a880db406408782231f9e118c4c88c2d234213bc06782f1075a0ef41e9893f14590176150846300da022c02e813718ce300489483bd011e032c0c18c3281972044065843b23422624067c60118510176036808b00ba)) (q (ReplayFast.packedGroup 6 0x5403d81b9187648e4603407b802a002401d807b00fa300408e910d1e561e7c0419147189101f66028c31042e4c3203dc04f00c6002400a807d078a0ebc03cc455025a10c2027c063238e013c02dc00901360052027c0150012300402d804e80c7002460f8009002a021c03180cb0b423082031c009007601ec0318087182e024c22d812b20ee0f24229812101961a6c4c68079043228a2043c03b0012305c0438c2721823092043c07b1322018e01d8009002a021c604809f001a018a04fcc09185e020c622409b98020266006804a810f00ec00a8009180247e41548c0480f7002460f8009007601ec0068c17184a065460a407b80123054004803b182e309c1de8ee880c702ec621404f9e86309a01dc009002a00ec027806324d601ec03ec04b180101ee1d7800d0252115482b906f02060b041e586130535018e01d807d009e00ec00480151802016c017804b001a08840a8821700ea190c79585050f3e3f9c1e68c21099630a202dc1171829013e01d844f09ce013c094814502163dec0a0809b13e6035c25a84b307321052027c03b00fa0054027800902f63002027c03b00fa00ec00480150542013c0258c0e809f0ebc00684e7089e0cfc0988d43205239fc1fc86a11c42088402d8399078a13ec027909f00c6189202dc221075e113c75481ed09f60b341be88a910de0b5446c404f80022d5a01dd13b0076002400a805b009e43240258c0b028e12fc21e9203181d013e00a80090076013c02dcc0902f6310a027c04b009d00ee74b803a809f095c601403b802a002401d800d2192013c6048c11017e302a027c00d02a2014201dc009002a3054006804f00b63044017803a80b73d0c600404f823603c201dc03b1889009e034812b235201ec1c78086803b0aec10c83f48013007410f801d21c2002200bc3b1026639fc58b84e7089e01a41e48ea9073e005c159401d8012005400e802700960034027809900b6336c02e914680b7012c04c800d02a200b491090f70a0a1e7c3d292511e561f0410a910d1fce027c08e8cdd0d72016a04fc4cd039d02660068cd51a2e020e87b805d8f3e3cac08e910c809f012c0068151000249441e882150f3e1e943ce8f2b17161f04886805d00961a3c070800d02a2013c0418d2505c2049a041c04b001a0544027868f01c20cc45b28001098a3fe467d8bb70536332a02ed10d19e62e7c08b829b1985013e3008100804f00740048015028e31740278c53087e451c26685050f4a14943e0805d18c200341d78c63004e317c1108fe718ca1ae419086f30de2155c34791f10bad009e62e85ff0812009a02ecc5d18a6051c01691470f3e1d7486a800b0432163c204821125ca3142027cc5d067e013c630805d18be0034631802d098a44cc3cf87a50efe1f0409883450a0a08847f38c4118ca1a3c7fc405d8bfe006406c8c64809f31740a3858f0002315c5b08331098a0f3c3ce925f02a900760048015005a007402580e1001a1524027808b00ba336c69284e31d8649343cf83eb1e5601fc8ab8cc880bb15542a483af001a113c016833f077a488487b92510f3e08547ba8b8b227a0df498089cb104a16bc2ae8557073a264c4e383c513f5013e2a483af001a113c2738f750f3e43dc99b401d803a002400a802d067e3184006861500ba022c0278f5d07d608845ce8c6518be0df402c90b4809f314c0068615005a17fc06e914d0f3e1e843bf872f0686013c1f581dd00fe0bec77c8c5080bb3184273800d0c2a113c016854b1eb9007600a80bb0106314c02e8c5f09be007202ec0150176020c0008c5700ba318c6298b6116b6022c15085f90a82137c06e81f90a7a00b44ca89df249a1e644ba83eb0c5e0fb42829151252228bc82780b30ce2198a041c00900ba005405d82a118c6163c04c8c5f0a1a38143c287810fbe1e842d3868f0ad2020a04cc0bb18c61fcc0008c5716c22d6c273802d03f217e429e854101320fcc059879f18ca1dfc26e8343068a2a7459b83eb0c5e0fb4282813102b64c148278a2f037e18fc7e6409998c6139c2fc83f301073ae4632405d802a02ec24a800908c600b419883bd0b1a017404590f71cc63d744df879f0f4a18bc2848e650a4a4c5462f81f921060f6c5ad8219256e4cac3488c650f2e180c22680f305760bec4de405d802a00241de90f70f3e39940168f5d07d6139c982868f04324ada026c58f0191002602e8008803b00b409f4009809a007400a800119e20f1c0068d0d005a44ec66980091a120eec21f9147099a398c282879f0f42342c3bf872f0bf207e42a0821f068649dc0e183eb06d213bc4ff80a901ba27f2004c00d1a1a44ec669802d00123b346854009801a343489d8cd301060dfc10f800119e20f1c2fc81f90a82137c04c800b0012063c10c8cc10576044c1df80fe8133037406291bb0a0a1cc478c85830f5647f2041c00119e20f1c0068d0d005a398c68585f903f2150426f914d21aa03743cf87a100621dfc3d48369068a101c2828808809b013400e8015005a1fc40418d211d2e336c090803a810744ec66d84d923ee0dfc78087b108f50136041801d002a0cc46878d090132334c8a3879d009a34342c8925f13223302026cd0f0132334c21f802d228e1e7c3bf83430c5e1e9c3a787a50a4a1e742668b99172a000404083311cc616342848ec7009a) (ReplayFast.packedGroup 6 0xf401c8ccc807b00247b28046804f2e0c18e4021807a013c010803f00c2002483583b1010a0e0c031802719e1018e0048085043e0e0c0dc84cd00c642740878fb50a0a09ba013c009010a0e0c0dc806120d60ec407d802719810186004906b076202141c18095000e33946848061069a330a031c009010a0e0c0234061850e002201fd13b007b00fc0278021007a01840ac800902220cc42c685a12266316c3cf879d0eba497c62880ef20ae067c15b8219042101860108c5c807b314c0048089007a013e010804f00c644ec03380610776002483583b1010a0cc40138d0b07123312030c00920d60ec484e80851b7601840008da100823d8427780ab13a1019e89d8067001241ac1d883bb02fa11cc1e64067801241ac1d88d0903163352032c3f118b5018e010814718ba13141e6879f1cca317c232804e80b700240fb808900a7001c5be8008809f008401f804f0012001c042913b02fa13bc419909d043e043c4ce8ce300a644942d181d280a7001c672404fa256002201ec38301a50086027802100120214029913b0eca0e3c1c5909d043e01a4522898103ee12641498fb5014615cc130825b060e00f47b0809d066e02ac0ce40538012087c5228009010a001c10f909d13020dcc0208f610eca0e2c0ab913b03ee01a424c8fb50152028c04e80ab09fe463429a85331496182c1628461064e0c2418584f501ad013e01f804f0042014c62d80630012034c1e28b1b147645c430a840701aa467202ac3f10865014e010803f00a6008462d4053800e07441f88054809f0004004804f221e315a027c03f0012008402782690082014a02ac50d06821e043d08e9f07ad014e000806f192d013e00080091eca324a023c001004b001c66f4021801244ac00480250042001c01f80d31636314c0e884df0b1e0f5c3cf8e650851010e0038cea804b00248958c630c2a0094010804307a21e7c73283c500120dbc8ca854514761044020815701d6086495b932b0d1e033c6324043807e053410c84a2807f001c62a4025801244ac06940218012008402083c502ae0c72010c0091dd600045b5831c800f0024003800d0042011c01f8cd9000233dc020836d1b9a101c01284d9023e40d406a8217236a1ce439d8f2b0f521d346fe879f02e60c6c1908d230bf613642318437216e195c1bf91a7030d00fe0048fd50042001c2e78042804b0084003800d0b9e34340128042804300fc01080250012001c58d8d0b0012001c0108b1b00820db4023821b03ee4a3481a906319a6013c6f18168809f163c2d48e290a0a3c841a785fb237a44b2010c021007f11ac0234021808e00840dc80399d9e05a2010c009000e00fc0108f4f1a15008600480211e9e33c2010c00903ee02240238055000e0ee401c8b9b053234442fd804f1f0e3d54684822f0816008499480c11535011e0049213000e00346308009008e014c9098c5b00c605246294053801202247e9815e809f022401f85fb09d210ac12f8b52808f002483180010012484c62b4025a0c60022003c02500020024003906319f1009600080251fc2001a01ccf4f001100960128cf7004a002490980072006315a012c00920c6001e0038025021900de08e8036804b009400380390b3e010e0008190807300e40129007001100e600381b9077a060c012800703720004004906d077a3fd464b81210356326c300808e804b001c0008cf90002001c67b8007004a06e40048b4f0002001c8948c56804b00949098008804b001c0008cf70072315a003c0091fb2001c02780431a19001e0278043000e00247ec8d20800f001c7ec8008800f001c027804319b1001e0048fd9008e00940a8804f0086345485b90ed0f3a001c82e40478012011c0278c53004a0024023804f0086318455683eb01da3172012c009009e010c01280531fb23712029c0250012013c02180531fb235ba029c04f004a019c004836d00820f141b1840d1d3a03ac063811f00b60eac17c8f2702c64864032805310dd016e02780431a4200960128009009e010c7ec8d0c804b002402780431fb233640278009010e08540218047004a0ef4737402580123f641e280eb00c632041de800906da010406383d30f3e1ec46308025155a037c1f591e518a1013e7ea80088087010c68780430012011c027836d008240d402d850518b6334c2c68d09043645fa021c04f0086019c03d803900cf00240238c628087013c0338039008612fc66a40438012485c10d804280cf0024027836d008e1634277818918b9011e1b680851baa011c8b54043801201041b6878d0a0a3c9c1c583931d3a010c1b1405b80820db47d1404f8012016c027807d195602040338d6280fb013c66d8087042a3ad4004805b009e320c30a8087042a121a027c09b009e1e3483a85050f421ea4004836d1e4e0e4c1a78041078a0d8c2038e9d03ee2ddc04380a7049a00a403e8b4881370854043c00906da01041e281f7206a021c2949197037602b41af83930585021e1b68f8b069d020e6fb802880fb0db40ff8529242a45c42c483eb086901ee68f8d6880c7134426f8c7a80b70db402083c51d3a01a46ea916b2432019405580a1035e12da029c0ab0695013e26f84d119a500ee3479312802b1154035812d012641bc7c690e91b46025c14a400980c60024029804e8013016c000803b0012))) (q (q (ReplayFast.packedGroup 6 0x14c02780730009003e027821b0009000e3ef804f000a086c00188370045000e3af805500721dcc2c78053009e0014001803f0542003c14582890052009c15d8045041e018c07e8227000e04e43ea84e50d8e3b2418c84b3078a3e54162402980aa00e4029804f000a00a4001400f8ebe015401c858f00a6013c0028003001e113c0138029a59a0aec022400f8ebe015401c805700ba1d7c02a80390ee61f7c02981f7009e0014001803f0082008415080611c3a0aec02292590422018c07e8027001e06840d18007027604f427280ff0892112c03280291ea60a5c13a876f206e181c28286990b5900a602780050b3e00a40528109009600f2032c8dd02ca2354124881e80c300e401f82a101463c7c7a98335005101763af805500721dcc029804f000a000c70e82bb008a286c92c806301fa009c00384e51472059495e824912f9015e0cf91a280ab013c002803f054201ac22a812d20ae024c83782b71ede3d4c2c7821b0105014e0278005023a000a028c4630b9e004a027d09d021e44ac0118085043e41b4004869b025600e47da858f0432110415d850500c1000e018800322760012001c04f00620224028900700120874001802300261a6c09180570296001c00086b109a629e43ee8125030a00e2001c031009e000a028c04f203a00c2027c0310aaa13f4070803c808b1d1c3a2875f0e76128488a401380260114011804f00120eb485c803109aa43bc095804d0071013e1d682a1007e088c0298a98808b008c01e8045002a41b4004909d227604ac018803909aa0132022c3f11f1e1e0c6fe804500121a6c05e805d004e00e4864904b006101161f882231d2e0d64018803909aa4792009c023000a00dc03c8023002600c426a804f000a0a8401f8037075601547fa802504423f64028801f213e180429b804480ab0eac01882a1007e005402a832100ca001a022c4f5157e000459c4013809e00fc0118037002604948648027097a0f0c0228015011213f47ea80e905de009400f8199202a102c09c878f0f7e487a022c0132192009c011843d097a001401580450012048c3de40458046004c8648027009e001421e84bd1f96048c1f58fbb08e1004e01b804f000a01147ea801f078200e40098022808b008c00a802b008a459c00440458756011401c82a1007e3f2c1fd900b04423f5c2978a0509f6172c30082910576085c71080011565013e002803d009601ec011803d000a01c40118037009e432401383c3087a00f400a859100cd01ee00280230072046477e803c80f344a40044071a3f200c2037cf511bfe159a033c3310f2a3e3a032c60100a1018e08e8b88803b00740c240618eb61f842d6405d8882046c23a405b8b1e086c74d40598b1e086c3eb4057811217ec196826303ee3d541328b5280ab037426a8ef480a712dc7e587cb015e094c81f405184421f2a027c089053e4072021ca970085011e0908246808b14ac20191e280871fb48f680b8800300040f5404180022e4201fc001172500f60008ce08073000465f403780023412018c00119a1009e0008cfe804b00046804023800233f2010c0011719007e0008cee802b000460e40098002340a003c0011a0d00160008c5880073d940fb8b81055d000600280030002007a002c0150003001400080038a9a000a002c001077a001c01e8ccd0046060c6714001800a008c0008003004200248368c5d18b6019402283028003008c01284df000a0ef40018021001241b41028c5b000242dc62b87a1078a23943d48a3b01aa101c02a4025804200248368c53011200fa011c0030042463c00440038042000c011859f00b6015c26f80030042001c0068ceb042e3bfa011c003003f0084006800920da318a00ac021001a010a002c021000e00248368c54800700541de800309be009483a879f0f621dfc0288021001241b400381d1044207dc0068c5b07e20d0428291c303862d244918a9107ee18046324003802a00941de84df00720024010906d0662137c83a800118ae01041de81590b2242ec21d879d04420ebc0018c5d004e497c14580e50122314407b9057025a01e43e180b1036248f2001c009004241b4198800703a2137c0008c57077a2d842c890bb087608840fb83af001a0f1403c8c510226000c28291c31fce070c5a4801f00b202a40ea4003877a137c19885912176112422582bb02260024010906d16b62d7c83a87a50f821c9c3cf877f0eba1d0c9108341000a000c1f5821301f22e741158229027631940ae865b0642124a00fc3c50012010401083af0b3e01c40068023003e069c5a48163059a0da40f6840d016a09dc3124027801200848368c5d24be31440968976804b00541de8021000e0024836803718a900561de8021001241b4012801500b6314c9038cd2802b016c0108221001241b462981b916fe167c038802719aa44cc3cf877f09563b8428283eb238600540cf82451971009e0048021044241b462981b9075e0f1403c82171972045c1228643033e252a012c009000e33347b28009000e339c0448373004a3b64672802719c62e8c3ce87891eee00c476a40278012001c013403d804200240068089007900fe0108009001a00f614f81f700a500e602e83ce804300e4025800900720084630821f225629140738d0c807300840038ce8804300840258021000e) (ReplayFast.packedGroup 5 0x2c01b804f000a047402a802912fe04b404b80dd12e1002e00580170009002e00680090052002c003802b0d2a016a00ac17f0071002e0078023001613ac0068009002e0014150803f0176365401e400b802e001400a80310052003400480251bb61ce4397873d0ebe173c01080410b1e086c0158c6d1e12002c01a803303be445410682ff0459005e0078044802b003c0118015238e001200ac027001e008c0068009002a00c40bd803d09d60a8401f8d94802b00a40158555001e008c070872b007a3a9400f400f802a001c007800d0012118c34d8017003a00f42fd803b005a01a41d6821f005e009c1e4801b025600e404682bb156900be00e803d005a3bb4018821f075a01a4007800d0012163c01d869b08c612542618f3d003e0f1c00d84ef159d00b6007800d001200a4002802b002e043c7a8873d0d36489200ec01d0062005c007800d001205ec0978004803b00a4007800d005e002200bc00f001a0024014801700620074017803c803b41f4007803b002e00c4090800d00121a6c2318029000a015486780531022263439e8735004e1d7c6f283c9003a006c01c838f1165005e0168013004e10f4007800d001244ec00b8004805b00a4016802b007a3bb40024015808e005489d8030808f003c0068009005200140158058802b1b64007800d08c61ac400a403b801a086400440158242136c007800d00121a4c0148015000a433c0159173043a01bc39e873b087600e43b9874d0126011a00ac3210242136c0ac800f001a002434986d908c6005401c80930256298c52184f108b605b482a9155134202c200ac00f001a01340044001807600dc02780050002002400a901b007900560098031006e003c011804f000a0004004821d023a475c8484001806e003c027800500260154011803b002600c42aa801501ba3f8401e837d0a9225cc000919a8077003c01b8023009e0094002803b001203847ff803c807700dc007804f000a008c2cf80250096012401e4017824612f43de401380ba44ec00280170232000c00a802b08c6004c00680091ea21cf439a875f1bca007200bc0230076001402882a1009e005c01b403b8076002402b805da19200e202bcee3007a085c273844f022e152c0b5403b8436163c001801500563b8c01e8b3300763a6a02ac0030115014e8da8dff23f50146027800d006d013e0288045a38e008a017c12109aa21ca014c0030029003e23180128007000c004800f001a004c01f80c2801f00f4007804f042e0012007c04f000a014c01780750e721e0400180090442003401b816b09560fac28291c3033e091401c807f0025000e00780030e7a)) (q (ReplayFast.packedGroup 3 0x8c00a83ff007a0fac0058037009e0014014802b06861df41988011004e01dc82b8b6500710056007802300220ebc00d800b006e013c002802700063f84098803d217a038400385550cb61ae4021837d122e007459340118036002c01b804f000a0024008817b0079004600580370012163400d8029009e0014015800f0046087400f8011000e1a5474881170029004600780230752006c27587c5007200a40058037009e001401581171ea21cd46f28027088e0f0c2c6925d00220aec07f401f801e0ffc011401d80be39140d6401b801600dc013804f000a006c01c8031023a00a401585911cb1006e00780230062) (q (ReplayFast.packedGroup 2 0x40068009001e008c3b5800500da00a2005c003000e02640004007802a0fac008801b0052002c01b804f000a00ac01383c3001e008c1ff8131007a0cc41a1877d000e404421d8fe2800f003c011801507fe00f4008800b006e013c00280270006001c35c8019003a03842ff865b23da0df4593401d801e) (ReplayFast.packedGroup 1 0x17000a0004005803c8003000c00380010792003c0118f3f000e004c02a8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29473 : (runProg 6 (evenMask 217) (s29473,get4 s29473 0) p29473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h30 h36 h38 h44 h56 h71 h74 h82 h85 h88 h94 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u18 := (R u82 Z883 82)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s29473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1032 88),Z5065,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u74 Z2162 74),(R (R Z6713 u7 7) u71 71),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u88 Z2900 88)⟩,⟨⟨(R Z298 u66 66),(R Z4176 u56 56),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1380 91),(R (R Z5273 u36 36) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,Z6943,Z2368,Z2368⟩,(R u121 Z3138 121)⟩,⟨⟨Z656,Z4550,Z656,Z656⟩,⟨(R u27 Z1570 27),Z5736,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2529 121),(R (R (R Z7148 u7 7) u71 71) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3297⟩,⟨⟨Z811,(R Z4759 u8 8),Z811,Z811⟩,⟨(R u37 Z1880 37),(R (R Z6130 u7 7) u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2693,(R Z7747 u104 104),Z2693,Z2693⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4004 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u82 Z1134 82) 88),Z5095,(R u88 (R u82 Z1134 82) 88),(R u88 (R u82 Z1134 82) 88)⟩,⟨(R u44 Z2227 44),(R (R Z6743 u7 7) u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z489 74),Z4320,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1402 27),(R Z5408 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2403,(R Z7012 u104 104),Z2403,Z2403⟩,Z3192⟩,⟨⟨(R u30 Z687 30),Z4592,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1622 30),(R (R Z5783 u36 36) u56 56),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2579,(R (R Z7170 u7 7) u71 71),Z2579,Z2579⟩,Z3315⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4808 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1901 101),(R (R Z6153 u7 7) u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2758,Z7787,Z2758,Z2758⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4038 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1236 88),Z5141,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u37 Z2285 37),Z6869,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z541 91),Z4416,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5468 u36 36),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2438,(R (R Z7062 u7 7) u71 71),Z2438,Z2438⟩,Z3240⟩,⟨⟨Z751,(R Z4660 u56 56),Z751,Z751⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5849 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2626,Z7384,Z2626,Z2626⟩,Z3441⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z4847 u8 8),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u37 Z1970 37),Z6280,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2798,Z7838,Z2798,Z2798⟩,Z3756⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4126,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u88 Z1253 88),Z5175,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2325,(R (R Z6898 u7 7) u71 71),Z2325,Z2325⟩,Z3089⟩,⟨⟨(R u44 Z585 44),(R Z4500 u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u30 Z1514 30),Z5606,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u44 Z2454 44),(R (R (R Z7129 u7 7) u71 71) u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3270⟩,⟨⟨Z783,(R Z4718 u56 56),Z783,Z783⟩,⟨Z1812,(R (R Z6032 u7 7) u71 71),Z1812,Z1812⟩,⟨(R (R Z2670 u36 36) u56 56),Z7476,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3525⟩,⟨⟨(R (R Z1011 u18 18) u24 24),(R (R Z4898 u8 8) u56 56),(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,⟨(R u121 Z2100 121),Z6584,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2840,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3890,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1044 21),(R Z5078 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2172 44),Z6725,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u88 Z396 88),Z4184,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u91 Z1387 91),Z5361,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2376,Z6995,Z2376,Z2376⟩,(R u121 Z3149 121)⟩,⟨⟨Z668,(R Z4560 u36 36),Z668,Z668⟩,⟨(R u91 Z1585 91),Z5750,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2547,(R (R Z7158 u7 7) u71 71),Z2547,Z2547⟩,Z3302⟩,⟨⟨Z815,(R (R Z4764 u8 8) u56 56),Z815,Z815⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6135 u7 7) u71 71),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2699,Z7758,Z2699,Z2699⟩,Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4014 u8 8),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u21 Z1161 21),Z5100,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u44 Z2235 44),(R (R Z6747 u7 7) u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u74 Z497 74),(R Z4330 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1423 91),(R Z5433 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2417,Z7023,Z2417,Z2417⟩,Z3201⟩,⟨⟨Z701,(R Z4608 u56 56),Z701,Z701⟩,⟨(R u88 Z1649 88),Z5789,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u82 Z2583 82),(R Z7299 u104 104),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3341⟩,⟨⟨(R u82 Z911 82),(R Z4814 u8 8),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 Z1936 101),(R (R Z6157 u7 7) u71 71),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7796,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3727⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,⟨(R u88 Z1241 88),(R Z5150 u36 36),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u37 Z2294 37),Z6876,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z550 91),(R Z4432 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1502 30),Z5481,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u44 Z2442 44),(R (R Z7066 u7 7) u71 71),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3251⟩,⟨⟨Z760,Z4672,Z760,Z760⟩,⟨Z1752,(R Z5869 u56 56),Z1752,Z1752⟩,⟨Z2639,Z7391,Z2639,Z2639⟩,Z3449⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1998 101),Z6534,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2803,Z7845,Z2803,Z2803⟩,Z3776⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4144,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5179 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2342,Z6922,Z2342,Z2342⟩,Z3100⟩,⟨⟨(R u74 Z602 74),Z4512,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u30 Z1518 30),Z5661,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2471,(R (R Z7134 u7 7) u71 71),Z2471,Z2471⟩,Z3277⟩,⟨⟨Z796,Z4726,Z796,Z796⟩,⟨Z1817,Z6062,Z1817,Z1817⟩,⟨Z2678,Z7481,Z2678,Z2678⟩,Z3574⟩,⟨⟨(R u88 (R u82 Z1016 82) 88),Z4914,(R u88 (R u82 Z1016 82) 88),(R u88 (R u82 Z1016 82) 88)⟩,⟨Z2112,(R Z6614 u104 104),Z2112,Z2112⟩,Z2854,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3978 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5083,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2214,Z6729,Z2214,Z2214⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4256,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1391 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2380,Z7000,Z2380,Z2380⟩,(R u30 Z3167 30)⟩,⟨⟨Z673,(R Z4572 u36 36),Z673,Z673⟩,⟨(R u91 Z1592 91),(R Z5765 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2563 u18 18),(R (R Z7162 u7 7) u71 71),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3306⟩,⟨⟨Z820,(R Z4787 u8 8),Z820,Z820⟩,⟨(R u101 Z1892 101),(R (R (R Z6139 u7 7) u71 71) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7767,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3661⟩⟩,⟨⟨⟨Z88,(R Z4022 u8 8),Z88,Z88⟩,⟨(R u88 Z1183 88),Z5116,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6788,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4360,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1429 91),(R Z5444 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,Z7029,Z2430,Z2430⟩,(R Z3208 u94 94)⟩,⟨⟨(R u74 Z710 74),Z4624,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5809,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u82 Z2587 82),Z7356,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3355⟩,⟨⟨(R u82 Z918 82),(R Z4823 u8 8),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u101 Z1940 101),(R (R Z6162 u7 7) u71 71),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2784,(R Z7810 u104 104),Z2784,Z2784⟩,Z3743⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4084 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u88 Z1245 88),Z5159,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u101 Z2307 101),(R (R Z6885 u7 7) u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z558 91),Z4460,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u30 Z1506 30),Z5493,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u44 Z2446 44),(R (R (R Z7074 u7 7) u71 71) u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3259⟩,⟨⟨(R Z772 u71 71),Z4688,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1763 u66 66),Z5956,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2645,Z7452,Z2645,Z2645⟩,Z3508⟩,⟨⟨(R u91 Z973 91),(R Z4869 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6552,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z2817,Z3792⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4152 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5184,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2351 u38 38),Z6928,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3105⟩,⟨⟨(R Z616 u108 108),Z4528,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u30 Z1524 30),Z5688,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2485 u104 104),(R (R Z7139 u7 7) u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z802 u8 8),(R Z4733 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1860,Z6084,Z1860,Z1860⟩,⟨Z2684,Z7487,Z2684,Z2684⟩,Z3602⟩,⟨⟨(R u88 Z1022 88),(R Z5018 u36 36),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u44 Z2128 44),(R Z6626 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z2858,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3992 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5089,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R Z2221 u108 108),(R (R Z6738 u7 7) u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z447 65),Z4290,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1396 27),Z5390,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,Z7006,Z2389,Z2389⟩,(R u30 Z3176 30)⟩,⟨⟨Z680,(R Z4580 u36 36),Z680,Z680⟩,⟨Z1603,(R (R Z5775 u36 36) u56 56),Z1603,Z1603⟩,⟨Z2573,(R (R Z7166 u7 7) u71 71),Z2573,Z2573⟩,Z3310⟩,⟨⟨Z824,(R Z4801 u8 8),Z824,Z824⟩,⟨(R u101 Z1896 101),(R (R Z6147 u7 7) u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2734 101),(R Z7774 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4028 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1230 88),Z5131,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6852,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4380,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5457,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2434,(R (R Z7053 u7 7) u71 71),Z2434,Z2434⟩,Z3219⟩,⟨⟨Z724,Z4644,Z724,Z724⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5844,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2616,(R Z7371 u104 104),Z2616,Z2616⟩,Z3375⟩,⟨⟨(R u82 Z927 82),(R Z4842 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u37 Z1959 37),Z6255,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2793,(R Z7817 u104 104),Z2793,Z2793⟩,Z3750⟩⟩,⟨⟨⟨Z185,Z4104,Z185,Z185⟩,⟨(R u88 Z1249 88),Z5169,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u101 Z2316 101),(R (R (R Z6893 u7 7) u71 71) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u44 Z572 44),(R Z4474 u36 36),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u30 Z1510 30),Z5587,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2450,(R (R Z7079 u7 7) u71 71),Z2450,Z2450⟩,Z3264⟩,⟨⟨Z777,Z4708,Z777,Z777⟩,⟨(R Z1788 u36 36),(R Z5998 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2651,(R Z7463 u104 104),Z2651,Z2651⟩,Z3515⟩,⟨⟨(R u91 Z982 91),(R Z4887 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u57 Z2067 57),Z6564,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2829 u56 56),Z3811⟩⟩,⟨⟨⟨Z289,Z4160,Z289,Z289⟩,⟨(R u27 Z1364 27),Z5190,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2356,(R Z6938 u104 104),Z2356,Z2356⟩,(R u57 Z3124 57)⟩,⟨⟨(R Z639 u5 5),Z4542,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1558 27),Z5705,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2493 57),(R (R Z7143 u7 7) u71 71),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3293⟩,⟨⟨Z807,(R Z4753 u8 8),Z807,Z807⟩,⟨(R Z1868 u108 108),(R (R Z6109 u7 7) u71 71),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2689,(R Z7742 u104 104),Z2689,Z2689⟩,Z3616⟩,⟨⟨(R u88 (R u82 Z1028 82) 88),Z5029,(R u88 (R u82 Z1028 82) 88),(R u88 (R u82 Z1028 82) 88)⟩,⟨(R u74 Z2150 74),Z6680,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u88 Z2892 88),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1033 88),Z5066,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u74 Z2163 74),Z6715,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u88 Z2903 88)⟩,⟨⟨Z390,Z4178,Z390,Z390⟩,⟨(R u91 Z1381 91),(R Z5294 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2369,Z6944,Z2369,Z2369⟩,(R u121 Z3142 121)⟩,⟨⟨Z660,Z4552,Z660,Z660⟩,⟨(R u27 Z1571 27),(R Z5747 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2537,(R (R (R Z7149 u7 7) u71 71) u104 104),Z2537,Z2537⟩,Z3299⟩,⟨⟨Z812,(R Z4760 u8 8),Z812,Z812⟩,⟨(R u37 Z1882 37),(R (R Z6132 u7 7) u71 71),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2695,Z7754,Z2695,Z2695⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4008 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1137 88),Z5096,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z2229 44),(R (R Z6744 u7 7) u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 Z491 74),Z4322,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1403 27),(R Z5412 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,(R Z7014 u104 104),Z2404,Z2404⟩,Z3195⟩,⟨⟨(R u30 Z691 30),Z4594,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1631 u24 24),(R (R Z5784 u36 36) u56 56),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u82 Z2580 82),(R (R Z7171 u7 7) u71 71),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3316⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4809 u8 8) u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1902 101),(R (R Z6154 u7 7) u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2762,Z7789,Z2762,Z2762⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4040 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1237 88),Z5146,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u37 Z2287 37),Z6871,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z544 91),Z4424,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1496 u94 94),(R (R Z5469 u36 36) u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2439,(R (R Z7063 u7 7) u71 71),Z2439,Z2439⟩,Z3245⟩,⟨⟨Z753,Z4664,Z753,Z753⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5853 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2627,Z7385,Z2627,Z2627⟩,Z3443⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R Z4849 u8 8) u36 36),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u37 Z1972 37),Z6310,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2800,Z7839,Z2800,Z2800⟩,Z3763⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4130,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1254,Z5176,Z1254,Z1254⟩,⟨Z2329,(R (R Z6899 u7 7) u71 71),Z2329,Z2329⟩,Z3093⟩,⟨⟨(R u74 Z592 74),Z4504,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u30 Z1515 30),Z5636,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2455,(R (R Z7131 u7 7) u71 71),Z2455,Z2455⟩,Z3271⟩,⟨⟨Z784,(R Z4720 u56 56),Z784,Z784⟩,⟨Z1813,Z6038,Z1813,Z1813⟩,⟨Z2675,Z7477,Z2675,Z2675⟩,Z3539⟩,⟨⟨(R (R Z1012 u18 18) u24 24),(R (R Z4900 u8 8) u56 56),(R (R Z1012 u18 18) u24 24),(R (R Z1012 u18 18) u24 24)⟩,⟨(R u121 Z2102 121),Z6598,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2841,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3891,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5079,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2175 44),Z6726,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4188,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1388 91),(R Z5373 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2377,Z6996,Z2377,Z2377⟩,(R u121 Z3150 121)⟩,⟨⟨Z669,(R Z4563 u36 36),Z669,Z669⟩,⟨(R u91 Z1586 91),(R Z5754 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2552,(R (R Z7159 u7 7) u71 71),Z2552,Z2552⟩,Z3303⟩,⟨⟨Z817,(R Z4765 u8 8),Z817,Z817⟩,⟨(R u101 Z1889 101),(R (R Z6136 u7 7) u71 71),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2700,Z7762,Z2700,Z2700⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4016 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1163 21),(R Z5105 u36 36),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u44 Z2236 44),Z6773,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z498 74),(R Z4332 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1424 91),Z5436,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,Z7025,Z2418,Z2418⟩,Z3205⟩,⟨⟨(R u74 Z702 74),Z4612,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u88 Z1650 88),Z5793,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2584,Z7301,Z2584,Z2584⟩,Z3351⟩,⟨⟨(R u82 Z913 82),(R (R Z4816 u8 8) u36 36),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 Z1937 101),(R (R Z6158 u7 7) u71 71),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7803 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4052,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u88 Z1242 88),(R Z5152 u36 36),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u37 Z2296 37),Z6877,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z554 91),Z4444,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1503 30),Z5487,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2443,(R (R Z7067 u7 7) u71 71),Z2443,Z2443⟩,Z3252⟩,⟨⟨Z763,(R Z4678 u56 56),Z763,Z763⟩,⟨(R Z1760 u66 66),(R Z5870 u56 56),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2641,(R Z7445 u104 104),Z2641,Z2641⟩,Z3470⟩,⟨⟨(R u91 Z964 91),(R (R Z4865 u8 8) u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6536,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2804,Z7848,Z2804,Z2804⟩,Z3784⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4146,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5180,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2345,(R Z6924 u104 104),Z2345,Z2345⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 Z603 74),(R Z4516 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u30 Z1519 30),(R Z5664 u36 36),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2477,(R (R Z7135 u7 7) u71 71),Z2477,Z2477⟩,Z3280⟩,⟨⟨(R Z798 u8 8),Z4728,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1847,Z6068,Z1847,Z1847⟩,⟨Z2679,Z7482,Z2679,Z2679⟩,Z3575⟩,⟨⟨(R u82 Z1018 82),Z5005,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2117,(R Z6616 u104 104),Z2117,Z2117⟩,Z2855,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3980 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5084 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2217 u108 108),Z6730,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4272,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1392 91),(R Z5379 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2381,Z7003,Z2381,Z2381⟩,Z3172⟩,⟨⟨(R u30 Z674 30),(R (R Z4574 u36 36) u56 56),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1596 91),(R (R Z5770 u36 36) u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2568,(R (R Z7163 u7 7) u71 71),Z2568,Z2568⟩,Z3307⟩,⟨⟨Z821,(R (R Z4789 u8 8) u36 36),Z821,Z821⟩,⟨(R u101 Z1893 101),(R (R (R Z6140 u7 7) u71 71) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7768,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4023 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5127,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6790,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4362,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1430 91),Z5451,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,Z7030,Z2431,Z2431⟩,(R Z3209 u94 94)⟩,⟨⟨Z712,Z4632,Z712,Z712⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5820,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2588,Z7357,Z2588,Z2588⟩,Z3359⟩,⟨⟨(R u82 Z920 82),(R (R Z4828 u8 8) u36 36),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1941 101),(R (R Z6164 u7 7) u71 71),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2790,(R Z7811 u104 104),Z2790,Z2790⟩,Z3745⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,⟨(R u88 Z1246 88),Z5160,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u101 Z2310 101),(R (R Z6886 u7 7) u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z560,Z4464,Z560,Z560⟩,⟨(R u30 Z1507 30),(R Z5503 u56 56),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u44 Z2447 44),(R (R Z7076 u7 7) u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3260⟩,⟨⟨(R Z774 u71 71),(R Z4696 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1765,(R (R Z5958 u7 7) u71 71),Z1765,Z1765⟩,⟨Z2646,Z7457,Z2646,Z2646⟩,Z3509⟩,⟨⟨(R u91 Z977 91),(R Z4871 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6554,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2821,Z3795⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4154,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1307,(R Z5187 u56 56),Z1307,Z1307⟩,⟨(R Z2353 u38 38),Z6929,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z618,Z4532,Z618,Z618⟩,⟨(R u30 Z1525 30),(R Z5689 u56 56),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7140 u7 7) u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R Z3289 u56 56)⟩,⟨⟨(R Z803 u8 8),(R (R Z4741 u8 8) u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6088,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2685,Z7735,Z2685,Z2685⟩,Z3603⟩,⟨⟨Z1025,Z5021,Z1025,Z1025⟩,⟨(R u44 Z2129 44),Z6656,(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z2886,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3996 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1105 21),Z5090,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2222,(R (R Z6739 u7 7) u71 71),Z2222,Z2222⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z450 65),(R Z4300 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1398 27),(R Z5393 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,Z7008,Z2392,Z2392⟩,(R u30 Z3178 30)⟩,⟨⟨(R u30 Z681 30),(R Z4582 u36 36),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨Z1606,(R Z5776 u36 36),Z1606,Z1606⟩,⟨(R u82 Z2574 82),(R (R Z7167 u7 7) u71 71),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3311⟩,⟨⟨Z827,(R (R Z4803 u8 8) u36 36),Z827,Z827⟩,⟨(R u101 Z1897 101),(R (R Z6148 u7 7) u71 71),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2738 101),(R Z7775 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4032 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1232 88),Z5132,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2276,Z6854,Z2276,Z2276⟩,(R u121 Z2977 121)⟩,⟨⟨Z512,(R Z4384 u36 36),Z512,Z512⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5462,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2435,(R (R Z7058 u7 7) u71 71),Z2435,Z2435⟩,Z3234⟩,⟨⟨Z725,Z4656,Z725,Z725⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5845,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2618,(R Z7375 u104 104),Z2618,Z2618⟩,Z3376⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R Z4843 u8 8),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R u37 Z1960 37),Z6256,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2794,Z7833,Z2794,Z2794⟩,Z3752⟩⟩,⟨⟨⟨Z186,(R Z4108 u56 56),Z186,Z186⟩,⟨(R u88 Z1250 88),Z5171,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u101 Z2317 101),(R (R Z6895 u7 7) u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u44 Z3069 44)⟩,⟨⟨Z582,(R Z4476 u36 36),Z582,Z582⟩,⟨(R u30 Z1511 30),(R Z5594 u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2451,(R (R Z7080 u7 7) u71 71),Z2451,Z2451⟩,Z3265⟩,⟨⟨Z778,(R Z4710 u56 56),Z778,Z778⟩,⟨Z1799,(R (R Z6029 u7 7) u71 71),Z1799,Z1799⟩,⟨Z2656,(R Z7467 u104 104),Z2656,Z2656⟩,Z3517⟩,⟨⟨Z985,(R Z4888 u8 8),Z985,Z985⟩,⟨(R u57 Z2070 57),(R Z6570 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2834,Z3813⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4162,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u27 Z1377 27),Z5214,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2358,Z6940,Z2358,Z2358⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z640 u5 5),Z4544,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1559 27),(R (R Z5713 u36 36) u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2511,(R (R Z7144 u7 7) u71 71),Z2511,Z2511⟩,Z3294⟩,⟨⟨Z808,(R Z4755 u8 8),Z808,Z808⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6110 u7 7) u71 71),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2690,(R Z7743 u104 104),Z2690,Z2690⟩,Z3620⟩,⟨⟨(R u82 Z1029 82),Z5033,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u74 Z2152 74),Z6692,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u88 Z2894 88),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1034 88),Z5072,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z2164 u108 108),Z6716,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R Z2906 u104 104)⟩,⟨⟨(R u88 Z391 88),Z4180,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u91 Z1383 91),(R Z5317 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2371,Z6945,Z2371,Z2371⟩,(R u121 Z3143 121)⟩,⟨⟨Z665,(R Z4554 u36 36),Z665,Z665⟩,⟨(R u91 Z1580 91),(R Z5748 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R (R (R Z7150 u7 7) u71 71) u104 104),Z2541,Z2541⟩,Z3300⟩,⟨⟨Z813,(R Z4761 u8 8),Z813,Z813⟩,⟨(R u37 Z1883 37),(R (R Z6133 u7 7) u71 71),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2696,Z7755,Z2696,Z2696⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4010 u8 8) u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1140 82),Z5097,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u44 Z2230 44),(R (R Z6745 u7 7) u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z492 74),Z4324,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1421 91),Z5431,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,(R Z7015 u104 104),Z2414,Z2414⟩,Z3196⟩,⟨⟨(R u74 Z698 74),Z4596,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u88 Z1640 88),(R (R Z5785 u36 36) u56 56),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2581,(R (R Z7172 u7 7) u71 71),Z2581,Z2581⟩,Z3322⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4810 u8 8),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u101 Z1903 101),(R (R Z6155 u7 7) u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2771,Z7790,Z2771,Z2771⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4044 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1238 88),(R Z5148 u36 36),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u37 Z2290 37),Z6872,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z546 91),Z4426,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5470 u36 36),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u44 Z2440 44),(R (R Z7064 u7 7) u71 71),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3246⟩,⟨⟨Z754,Z4666,Z754,Z754⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5857 u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2630,Z7386,Z2630,Z2630⟩,Z3446⟩,⟨⟨(R u27 Z941 27),(R (R Z4861 u8 8) u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1995 101),Z6316,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2801,Z7840,Z2801,Z2801⟩,Z3767⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4140,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5177,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2335,(R (R Z6900 u7 7) u71 71),Z2335,Z2335⟩,Z3096⟩,⟨⟨(R u74 Z593 74),Z4506,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u30 Z1516 30),Z5650,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2464,(R (R Z7132 u7 7) u71 71),Z2464,Z2464⟩,Z3274⟩,⟨⟨Z787,Z4722,Z787,Z787⟩,⟨Z1814,Z6040,Z1814,Z1814⟩,⟨Z2676,Z7478,Z2676,Z2676⟩,Z3540⟩,⟨⟨(R Z1014 u24 24),(R Z4901 u8 8),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u121 Z2106 121),Z6600,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2850,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3974 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5081,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2207,Z6727,Z2207,Z2207⟩,(R u121 Z2932 121)⟩,⟨⟨Z406,Z4212,Z406,Z406⟩,⟨(R u91 Z1389 91),(R Z5376 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2378,Z6997,Z2378,Z2378⟩,Z3155⟩,⟨⟨Z670,(R Z4564 u36 36),Z670,Z670⟩,⟨(R u91 Z1590 91),(R (R Z5757 u36 36) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2553,(R (R Z7160 u7 7) u71 71),Z2553,Z2553⟩,Z3304⟩,⟨⟨Z818,(R Z4766 u8 8),Z818,Z818⟩,⟨(R u101 Z1890 101),(R (R (R Z6137 u7 7) u71 71) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2703 37),Z7763,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4018 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1173 u7 7) u24 24),Z5108,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u44 Z2239 44),Z6774,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z501 74),Z4352,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1426 91),Z5441,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2420,Z7026,Z2420,Z2420⟩,(R Z3206 u94 94)⟩,⟨⟨(R u74 Z704 74),Z4614,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u88 Z1652 88),Z5799,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u82 Z2585 82),Z7303,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3352⟩,⟨⟨(R u82 Z914 82),(R Z4819 u8 8),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u101 Z1938 101),(R (R Z6159 u7 7) u71 71),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2778 u38 38),(R Z7804 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4080,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u88 Z1243 88),(R (R Z5153 u36 36) u56 56),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2299,Z6882,Z2299,Z2299⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z555 91),Z4452,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1504 30),(R Z5490 u56 56),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2444,(R (R Z7072 u7 7) u71 71),Z2444,Z2444⟩,Z3257⟩,⟨⟨Z766,(R Z4680 u56 56),Z766,Z766⟩,⟨(R Z1761 u66 66),(R Z5871 u56 56),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2642,Z7447,Z2642,Z2642⟩,Z3472⟩,⟨⟨(R u91 Z970 91),(R (R Z4866 u8 8) u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6538 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2805,Z3786⟩⟩,⟨⟨⟨Z247,Z4148,Z247,Z247⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5181,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2348,Z6926,Z2348,Z2348⟩,(R Z3102 u108 108)⟩,⟨⟨(R u74 Z605 74),Z4520,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u30 Z1520 30),(R Z5667 u36 36),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7136 u7 7) u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3283⟩,⟨⟨(R Z799 u8 8),Z4730,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1848,(R Z6070 u104 104),Z1848,Z1848⟩,⟨Z2681,Z7483,Z2681,Z2681⟩,Z3577⟩,⟨⟨(R u82 Z1019 82),(R Z5013 u36 36),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u44 Z2119 44),(R Z6618 u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z2856,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3984 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z5085,Z1095,Z1095⟩,⟨(R Z2219 u108 108),(R (R Z6732 u7 7) u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4276 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1393 91),Z5382,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z7004,Z2382,Z2382⟩,(R u30 Z3173 30)⟩,⟨⟨Z675,(R (R Z4576 u36 36) u56 56),Z675,Z675⟩,⟨(R u91 Z1597 91),(R Z5771 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2570,(R (R Z7164 u7 7) u71 71),Z2570,Z2570⟩,Z3308⟩,⟨⟨Z822,(R (R Z4795 u8 8) u56 56),Z822,Z822⟩,⟨(R u101 Z1894 101),(R (R Z6145 u7 7) u71 71),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2729 101),(R Z7771 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4024 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1228 88),(R Z5128 u36 36),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2246 44),Z6791,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4364,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1446,Z5452,Z1446,Z1446⟩,⟨Z2432,Z7033,Z2432,Z2432⟩,(R Z3210 u94 94)⟩,⟨⟨(R u74 Z715 74),(R Z4636 u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5839 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2594,Z7358,Z2594,Z2594⟩,Z3372⟩,⟨⟨(R u82 Z922 82),(R Z4831 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1957 u104 104),(R (R Z6166 u7 7) u71 71),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2791,(R Z7814 u104 104),Z2791,Z2791⟩,Z3746⟩⟩,⟨⟨⟨Z176,Z4092,Z176,Z176⟩,⟨(R u88 Z1247 88),Z5162,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u101 Z2311 101),(R (R Z6891 u7 7) u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z565,Z4470,Z565,Z565⟩,⟨(R u30 Z1508 30),(R Z5505 u56 56),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u44 Z2448 44),(R (R Z7077 u7 7) u71 71),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3262⟩,⟨⟨(R Z775 u71 71),Z4700,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1786 u36 36),(R (R Z5960 u7 7) u71 71),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,Z7460,Z2647,Z2647⟩,Z3510⟩,⟨⟨(R u91 Z979 91),(R Z4883 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6556,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2824,Z3799⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4156,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z5188 u56 56),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R Z2354 u38 38),Z6931,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨Z621,Z4536,Z621,Z621⟩,⟨(R u30 Z1526 30),Z5691,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7141 u7 7) u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R Z3290 u56 56)⟩,⟨⟨Z805,(R (R Z4747 u8 8) u56 56),Z805,Z805⟩,⟨(R (R Z1866 u104 104) u108 108),Z6094,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2687,Z7737,Z2687,Z2687⟩,Z3613⟩,⟨⟨(R u88 (R u82 Z1026 82) 88),Z5022,(R u88 (R u82 Z1026 82) 88),(R u88 (R u82 Z1026 82) 88)⟩,⟨(R u44 Z2131 44),Z6660,(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z2887,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4000 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1115 30),Z5091,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u44 Z2224 44),(R (R (R Z6740 u7 7) u71 71) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z486 74),Z4304,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1399 27),(R Z5399 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2398,(R Z7010 u104 104),Z2398,Z2398⟩,Z3186⟩,⟨⟨(R u30 Z685 30),(R Z4584 u36 36),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1609 30),(R (R Z5779 u36 36) u56 56),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u82 Z2577 82),(R (R Z7168 u7 7) u71 71),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3312⟩,⟨⟨Z829,(R Z4806 u8 8),Z829,Z829⟩,⟨(R u101 Z1898 101),(R (R Z6150 u7 7) u71 71),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2740 101),Z7783,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4034 u8 8) u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1233 88),Z5135,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u37 Z2278 37),(R Z6859 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z518 27),(R Z4408 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u30 (R u21 Z1456 21) 30),(R Z5464 u36 36),(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R u44 Z2436 44),(R (R Z7059 u7 7) u71 71),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3236⟩,⟨⟨Z727,(R Z4658 u56 56),Z727,Z727⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5847 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2621,(R Z7376 u104 104),Z2621,Z2621⟩,Z3378⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R (R Z4845 u8 8) u56 56),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R u37 Z1961 37),Z6272,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2796,Z7835,Z2796,Z2796⟩,Z3753⟩⟩,⟨⟨⟨Z187,Z4112,Z187,Z187⟩,⟨(R u88 Z1251 88),Z5173,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u101 Z2320 101),(R (R Z6896 u7 7) u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u44 Z583 44),Z4486,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u30 Z1512 30),Z5596,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u44 Z2452 44),(R (R Z7081 u7 7) u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3267⟩,⟨⟨Z780,(R Z4712 u56 56),Z780,Z780⟩,⟨Z1801,(R (R Z6030 u7 7) u71 71),Z1801,Z1801⟩,⟨Z2662,Z7474,Z2662,Z2662⟩,Z3519⟩,⟨⟨Z989,(R (R Z4890 u8 8) u56 56),Z989,Z989⟩,⟨(R u121 Z2093 121),(R Z6572 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2837,Z3814⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4164,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u91 Z1378 91),Z5215,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2366,Z6941,Z2366,Z2366⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z642 u5 5),Z4546,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1560 27),(R Z5714 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),(R (R (R Z7146 u7 7) u71 71) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3295⟩,⟨⟨Z809,(R Z4756 u8 8),Z809,Z809⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6111 u7 7) u71 71),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2691,(R Z7744 u104 104),Z2691,Z2691⟩,Z3632⟩,⟨⟨(R u82 Z1030 82),(R Z5038 u56 56),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2160,Z6696,Z2160,Z2160⟩,Z2896,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1035,Z5076,Z1035,Z1035⟩,⟨Z2170,Z6722,Z2170,Z2170⟩,(R u57 Z2929 57)⟩,⟨⟨(R u88 Z393 88),Z4182,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u91 Z1385 91),(R Z5353 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2374,(R Z6993 u104 104),Z2374,Z2374⟩,(R u121 Z3144 121)⟩,⟨⟨Z666,(R Z4556 u36 36),Z666,Z666⟩,⟨(R u91 Z1584 91),(R Z5749 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2542,(R (R (R Z7151 u7 7) u71 71) u104 104),Z2542,Z2542⟩,Z3301⟩,⟨⟨Z814,(R Z4763 u8 8),Z814,Z814⟩,⟨(R u37 Z1885 37),(R (R Z6134 u7 7) u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2698,Z7756,Z2698,Z2698⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4012 u8 8) u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1148,Z5099,Z1148,Z1148⟩,⟨(R u44 Z2233 44),(R (R Z6746 u7 7) u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z495 74),Z4328,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1422 91),Z5432,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,Z7022,Z2415,Z2415⟩,Z3198⟩,⟨⟨Z699,Z4604,Z699,Z699⟩,⟨(R u88 Z1641 88),(R Z5787 u36 36),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u82 Z2582 82),Z7297,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3326⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4811 u8 8),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 Z1904 101),(R (R Z6156 u7 7) u71 71),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7795,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3696⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4048 u8 8),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u88 Z1240 88),(R Z5149 u36 36),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u37 Z2291 37),Z6873,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z548 91),Z4428,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1501 30),Z5476,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u44 Z2441 44),(R (R Z7065 u7 7) u71 71),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3247⟩,⟨⟨Z757,Z4668,Z757,Z757⟩,⟨Z1750,(R Z5863 u56 56),Z1750,Z1750⟩,⟨Z2632,Z7387,Z2632,Z2632⟩,Z3447⟩,⟨⟨(R u27 Z945 27),(R (R Z4863 u8 8) u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1996 101),Z6328,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2802,Z7842,Z2802,Z2802⟩,Z3775⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4142,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5178,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,Z6917,Z2341,Z2341⟩,(R Z3099 u108 108)⟩,⟨⟨Z596,Z4508,Z596,Z596⟩,⟨(R u30 Z1517 30),(R Z5659 u56 56),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2465,(R (R Z7133 u7 7) u71 71),Z2465,Z2465⟩,Z3276⟩,⟨⟨Z789,Z4724,Z789,Z789⟩,⟨Z1815,Z6044,Z1815,Z1815⟩,⟨Z2677,Z7479,Z2677,Z2677⟩,Z3572⟩,⟨⟨(R (R Z1015 u18 18) u24 24),Z4910,(R (R Z1015 u18 18) u24 24),(R (R Z1015 u18 18) u24 24)⟩,⟨(R u121 Z2109 121),(R Z6606 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2853,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3976 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5082,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2211,Z6728,Z2211,Z2211⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z417 1),(R Z4240 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1390 91),(R Z5377 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2379,Z6998,Z2379,Z2379⟩,Z3158⟩,⟨⟨Z671,(R Z4568 u36 36),Z671,Z671⟩,⟨(R u91 Z1591 91),(R Z5761 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2558,(R (R Z7161 u7 7) u71 71),Z2558,Z2558⟩,Z3305⟩,⟨⟨Z819,(R Z4784 u8 8),Z819,Z819⟩,⟨(R u101 Z1891 101),(R (R (R Z6138 u7 7) u71 71) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7765,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4020 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1181 88),Z5115,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 Z2242 44),Z6787,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z504 74),(R Z4356 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1427 91),Z5443,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2429,Z7028,Z2429,Z2429⟩,(R Z3207 u94 94)⟩,⟨⟨(R u74 Z708 74),Z4616,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1655 u94 94),(R Z5807 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u82 Z2586 82),Z7304,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3353⟩,⟨⟨(R u82 Z916 82),(R (R Z4822 u8 8) u56 56),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u101 Z1939 101),(R (R Z6160 u7 7) u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2781,(R Z7807 u104 104),Z2781,Z2781⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4082 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u88 Z1244 88),(R Z5155 u36 36),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u101 Z2304 101),Z6883,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z557 91),(R Z4456 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1505 30),Z5492,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2445,(R (R Z7073 u7 7) u71 71),Z2445,Z2445⟩,Z3258⟩,⟨⟨(R Z771 u71 71),Z4684,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1762 u66 66),(R (R Z5883 u7 7) u71 71),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2644,Z7448,Z2644,Z2644⟩,Z3475⟩,⟨⟨(R u91 Z971 91),(R (R Z4867 u8 8) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6548,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2806,Z3789⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4150 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5183 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2350 u38 38),Z6927,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3103 u108 108)⟩,⟨⟨Z608,Z4524,Z608,Z608⟩,⟨(R u30 Z1521 30),(R (R Z5668 u36 36) u56 56),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z7137 u7 7) u71 71) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R Z3285 u56 56)⟩,⟨⟨(R Z801 u8 8),Z4732,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1854,Z6080,Z1854,Z1854⟩,⟨Z2683,Z7486,Z2683,Z2683⟩,Z3579⟩,⟨⟨(R u88 Z1021 88),(R Z5014 u36 36),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2122,(R Z6622 u104 104),Z2122,Z2122⟩,Z2857,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3988 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5086,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R Z2220 u108 108),(R (R Z6733 u7 7) u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z443 65),Z4280,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,Z5383,Z1394,Z1394⟩,⟨Z2388,Z7005,Z2388,Z2388⟩,(R u30 Z3174 30)⟩,⟨⟨(R u30 Z679 30),(R Z4578 u36 36),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1598 91),(R Z5774 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2571 82),(R (R Z7165 u7 7) u71 71),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3309⟩,⟨⟨Z823,(R Z4799 u8 8),Z823,Z823⟩,⟨(R u101 Z1895 101),(R (R Z6146 u7 7) u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2732 101),(R Z7772 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4026 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1229 88),Z5129,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6847,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4368,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1447,(R Z5454 u36 36),Z1447,Z1447⟩,⟨Z2433,Z7036,Z2433,Z2433⟩,Z3211⟩,⟨⟨(R Z721 u94 94),Z4640,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5843 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2600,Z7359,Z2600,Z2600⟩,Z3373⟩,⟨⟨(R u82 Z924 82),(R (R Z4839 u8 8) u36 36),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1958,(R (R Z6168 u7 7) u71 71),Z1958,Z1958⟩,⟨Z2792,(R Z7816 u104 104),Z2792,Z2792⟩,Z3749⟩⟩,⟨⟨⟨Z184,Z4096,Z184,Z184⟩,⟨(R u88 Z1248 88),Z5165,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u101 Z2313 101),(R (R Z6892 u7 7) u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3052⟩,⟨⟨Z570,Z4472,Z570,Z570⟩,⟨(R u30 Z1509 30),(R Z5568 u56 56),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2449,(R (R Z7078 u7 7) u71 71),Z2449,Z2449⟩,Z3263⟩,⟨⟨(R Z776 u71 71),Z4704,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1787 u36 36),Z5996,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2649,(R Z7462 u104 104),Z2649,Z2649⟩,Z3512⟩,⟨⟨(R u91 Z980 91),(R (R Z4885 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6562,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R Z2827 u56 56),Z3810⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z5189 u56 56),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R Z2355 u38 38),Z6936,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3117 57)⟩,⟨⟨Z628,(R Z4540 u56 56),Z628,Z628⟩,⟨(R u27 Z1554 27),Z5700,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),(R (R Z7142 u7 7) u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3291⟩,⟨⟨Z806,(R Z4752 u8 8),Z806,Z806⟩,⟨(R Z1867 u104 104),(R (R Z6106 u7 7) u71 71),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2688,Z7740,Z2688,Z2688⟩,Z3614⟩,⟨⟨(R u88 (R u82 Z1027 82) 88),Z5026,(R u88 (R u82 Z1027 82) 88),(R u88 (R u82 Z1027 82) 88)⟩,⟨Z2148,Z6676,Z2148,Z2148⟩,(R u88 Z2889 88),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4002 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u82 Z1133 82) 88),(R Z5092 u36 36),(R u88 (R u82 Z1133 82) 88),(R u88 (R u82 Z1133 82) 88)⟩,⟨(R u44 Z2226 44),(R (R Z6742 u7 7) u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z488 74),Z4308,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1401 27),(R Z5404 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R Z7011 u104 104),Z2401,Z2401⟩,Z3187⟩,⟨⟨Z686,(R Z4588 u36 36),Z686,Z686⟩,⟨(R u30 Z1618 30),(R Z5780 u36 36),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2578,(R (R Z7169 u7 7) u71 71),Z2578,Z2578⟩,Z3314⟩,⟨⟨Z830,(R Z4807 u8 8),Z830,Z830⟩,⟨(R u101 Z1899 101),(R (R Z6152 u7 7) u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2753,Z7786,Z2753,Z2753⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4036 u8 8) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1235 88),Z5137,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u37 Z2284 37),(R Z6862 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z531 27),Z4412,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5465 u36 36),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2437,(R (R (R Z7060 u7 7) u71 71) u104 104),Z2437,Z2437⟩,Z3239⟩,⟨⟨Z728,(R Z4659 u56 56),Z728,Z728⟩,⟨Z1712,(R Z5848 u56 56),Z1712,Z1712⟩,⟨Z2623,Z7383,Z2623,Z2623⟩,Z3380⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R Z4846 u8 8),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u37 Z1969 37),Z6276,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2797,Z7836,Z2797,Z2797⟩,Z3754⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4116,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u88 Z1252 88),(R Z5174 u56 56),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u101 Z2322 101),(R (R Z6897 u7 7) u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3074⟩,⟨⟨(R u44 Z584 44),Z4496,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u30 Z1513 30),Z5601,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u44 Z2453 44),(R (R Z7128 u7 7) u71 71),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3268⟩,⟨⟨Z781,(R Z4716 u56 56),Z781,Z781⟩,⟨Z1811,(R (R Z6031 u7 7) u71 71),Z1811,Z1811⟩,⟨(R (R Z2668 u36 36) u56 56),Z7475,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3524⟩,⟨⟨Z1009,(R (R Z4894 u8 8) u56 56),Z1009,Z1009⟩,⟨(R u121 Z2096 121),Z6580,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2839,Z3816⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4174 u56 56),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u91 Z1379 91),Z5221,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,Z6942,Z2367,Z2367⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z643 u5 5),Z4548,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1564 27),(R Z5734 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2523 121),(R (R (R Z7147 u7 7) u71 71) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3296⟩,⟨⟨Z810,(R (R Z4758 u8 8) u36 36),Z810,Z810⟩,⟨(R u37 Z1879 37),(R (R Z6112 u7 7) u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2692,(R Z7746 u104 104),Z2692,Z2692⟩,Z3633⟩,⟨⟨(R u82 Z1031 82),Z5039,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u74 Z2161 74),Z6700,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u88 Z2898 88),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29473 ok29473)
