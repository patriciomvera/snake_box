import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s32066 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473719) (lf 127558113624156) (lf 548869)) (node (lf 1384489) (lf 139649654702126) (lf 1384489) (lf 1384489)) (node (lf 118210990497987) (lf 1022413883576811558) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598678058756990325784612) (lf 7231970434992514236436) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403045515) (lf 3539301) (lf 10403045515) (lf 10403045515)) (node (lf 91277957880799342247591950) (lf 1008908577555513402) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 6051198665889813790732) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 104463671476246) (lf 892971) (lf 892971))) (node (node (lf 810731505810817156) (lf 1080962875541815348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 15301640276) (lf 103915996995749) (lf 103915996995749)) (node (lf 5704933443) (lf 7010429358823966933006) (lf 5704933443) (lf 5704933443)) (node (lf 1085498367650955440) (lf 103364830920736) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 4228128795) (lf 1117018060839911524) (lf 4228128795) (lf 4228128795)) (node (lf 1548469) (lf 1022435872199081998) (lf 1548469) (lf 1548469)) (node (lf 1117015867454570648) (lf 855762000834707470) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521933528) (lf 104465953177656) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 8486529193584326639668) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 1022420481854636088) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 990873288190951444) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113811198713999) (lf 3506545) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644899552838074382) (lf 82472767504396) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1071986468854513834) (lf 10067099670) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3825410071) (lf 139647037456438) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 9372062999808240975958) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 7969669057857863204878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023635) (lf 972865486751203360) (lf 2023635) (lf 2023635))) (node (node (lf 6375858199) (lf 16107044871) (lf 6375858199) (lf 6375858199)) (node (lf 139650796044462) (lf 1022438071625023508) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101305037) (lf 127552879132686) (lf 15101305037) (lf 15101305037)) (node (lf 17114775742) (lf 990895278423507004) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 581639) (lf 3490127) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 927853678659469366) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 13154148420) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498665) (lf 7010483406417541988374) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 136353133035596) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750412365) (lf 87970325725196) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 846761398649716762) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563942553) (lf 1035941172919189582) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 136354743648356) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441748167) (lf 6936696425724523053070) (lf 119311441748167) (lf 119311441748167)) (node (lf 136355885383860) (lf 6789194543922755797030) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 11208532131) (lf 9371756733043346669614) (lf 11208532131) (lf 11208532131)) (node (lf 103366442483872) (lf 124804636852246) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690018385) (lf 8117261028144852451348) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 7674737355146901635140) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187973) (lf 3227993) (lf 1187973) (lf 1187973)) (node (lf 15906152589) (lf 1144037459110920246) (lf 15906152589) (lf 15906152589)) (node (lf 44535388872717) (lf 14496325720) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 7010555464011580047382) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10134659219) (lf 1026916381478387758) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 126457662455886) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595473) (lf 104463000387596) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762097385646) (lf 120956614574106) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6241345549) (lf 139646903238740) (lf 6241345549) (lf 6241345549)) (node (lf 94905178124557991190806554) (lf 1022407284762116108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769431) (lf 7010555459613533536270) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 11140841510) (lf 16577781975) (lf 16577781975))) (node (node (lf 15369412773) (lf 117659421818926) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 1022421579755667488) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013430876934635680) (lf 7231862348601457147924) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162407) (lf 972886377472131142) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 1144013269854765108) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 1022425978204897318) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474179749) (lf 855765299369590804) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624369291) (lf 3457383) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510375) (lf 8855401027962940342330) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 7010429357724455305228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 614443) (lf 8117459187627968741398) (lf 614443) (lf 614443))) (node (node (lf 3691192343) (lf 12080685108) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025301) (lf 1117024657037197396) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 666610816484802574) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 7674728328156437577760) (lf 974947) (lf 974947))) (node (node (lf 6375612439) (lf 15301640199) (lf 6375612439) (lf 6375612439)) (node (lf 69823216705591) (lf 1022401787740766228) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832787611) (lf 7674728318260832927758) (lf 14832787611) (lf 14832787611)) (node (lf 1121531562716496056) (lf 990893079400251448) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 106501) (lf 3260743) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 9371972909123995729972) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 15235219512) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 5903651740395191353366) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842263877932630150) (lf 3473779) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 13690896460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 7010456379322219577356) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693645) (lf 7010483408616565243930) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893717) (lf 12483338298) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407855638) (lf 125359358771296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 5903651735997144842254) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 10738188320) (lf 1728691) (lf 1728691))) (node (node (lf 10551960982613441822734) (lf 16643981319) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12819308721) (lf 1022401787874983958) (lf 12819308721) (lf 12819308721)) (node (lf 6510338135) (lf 7010438369321756573716) (lf 6510338135) (lf 6510338135)) (node (lf 3326211) (lf 107764890763326) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (node (lf 11879669925) (lf 1008919572671742006) (lf 11879669925) (lf 11879669925)) (node (lf 5167996939) (lf 1022435875957178438) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642341) (lf 7969714098252183502870) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456911) (lf 3441023) (lf 11879456911) (lf 11879456911)) (node (lf 1450153) (lf 1117005965339295822) (lf 1450153) (lf 1450153)) (node (lf 62127843434513) (lf 7674593209172499939340) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735087) (lf 8117423161029972967450) (lf 8523735087) (lf 8523735087))) (node (node (lf 483355) (lf 13825064965) (lf 483355) (lf 483355)) (node (lf 136901614280873) (lf 9372026979807314968678) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804250415255) (lf 7969714093854136991758) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 6936804525309719674918) (lf 8121147447) (lf 8121147447))) (node (node (lf 8338730055520019054755) (lf 11677384750) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1022408385213284378) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 6789122476433113088020) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277079) (lf 936856480941473860) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253521) (lf 3318163) (lf 1253521) (lf 1253521)) (node (lf 1062946280492531852) (lf 16107044918) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100344827939109294114947084) (lf 1859678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 7674674279463350894614) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403111059) (lf 1080959575597105159) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 139651802185806) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 108861046964236) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 6789149504627947126816) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6241394709) (lf 1080981567373705302) (lf 6241394709) (lf 6241394709)) (node (lf 105015911276699) (lf 1022425976460066828) (lf 105015911276699) (lf 105015911276699)) (node (lf 103971162662587912732344344) (lf 7010591488410552565774) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466164312) (lf 103365904662576) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 30239724199971) (lf 8855464071760653877294) (lf 30239724199971) (lf 30239724199971)) (node (lf 918844288368394372) (lf 1022435873407041568) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013430876934635680) (lf 6936723450620822208532) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3506479) (lf 972891875030270032) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 112162266251316) (lf 3825606697) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 1022418282294476848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8707908163813707907236) (lf 107762072190996) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9887797105876965343236) (lf 3506539) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 123157785346106) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784583) (lf 8117234002149041668108) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941707) (lf 936831192174034966) (lf 1941707) (lf 1941707))) (node (node (lf 83573018345606) (lf 1144013269854748679) (lf 83573018345606) (lf 83573018345606)) (node (lf 9002857885867424759972) (lf 17046683732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369477) (lf 6124994650483552600078) (lf 48933972369477) (lf 48933972369477)) (node (lf 811059) (lf 7674737335355692335136) (lf 811059) (lf 811059))) (node (node (lf 1812127759) (lf 1117019160351539302) (lf 1812127759) (lf 1812127759)) (node (lf 4228309039) (lf 1022413882368851988) (lf 4228309039) (lf 4228309039)) (node (lf 14765605018) (lf 108861181181966) (lf 14765605018) (lf 14765605018)) (node (lf 2089087) (lf 104466221613116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3391821) (lf 1155205) (lf 1155205)) (node (lf 3154468875) (lf 9371981916323250487348) (lf 3154468875) (lf 3154468875)) (node (lf 14027399367) (lf 1044959920737026108) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 7969687076654419230742) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1140973581) (lf 3375481) (lf 1140973581) (lf 1140973581)) (node (lf 1369121227842846736) (lf 123158993305676) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1071971074416656582) (lf 6493974566855176880140) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 15906676941) (lf 87971265249306) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893333) (lf 963882479503720524) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136309) (lf 131956428636256) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775720983) (lf 7231817309306648477710) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131093) (lf 7010591500505180471332) (lf 8121131093) (lf 8121131093))) (node (node (lf 6509830169) (lf 17046683653) (lf 6509830169) (lf 6509830169)) (node (lf 12685090977) (lf 1022418280549646358) (lf 12685090977) (lf 12685090977)) (node (lf 69825364418639) (lf 8117243013746342936596) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 936853182406590526) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335889) (lf 3359063) (lf 335889) (lf 335889)) (node (lf 12684976269) (lf 117653516222518) (lf 12684976269) (lf 12684976269)) (node (lf 13758980235) (lf 1022435876628267088) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 6789140491931134230550) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940557) (lf 1105925) (lf 14026940557) (lf 14026940557)) (node (lf 16174686377) (lf 8855401038958056620110) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192721) (lf 828739303558807564) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 107762474844186) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214813717) (lf 117656804573268) (lf 2214813717) (lf 2214813717)) (node (lf 1116994424494424216) (lf 136355548954736) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 972895731106496662) (lf 7674584203072756809742) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 7010609516003201613862) (lf 7986798679) (lf 7986798679))) (node (node (lf 10773348921001831055364) (lf 9371783754641110941742) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14161600707) (lf 1022431474957811738) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600452128) (lf 7305631310497920057364) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490077) (lf 118760409858116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646745) (lf 3473761) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 7600977394952135344186) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 5903597691702104670220) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803241) (lf 7305757412386998288406) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161240211) (lf 11678031918) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286613) (lf 1117010363385823316) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906966728) (lf 118756651761676) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507191877809) (lf 792721501656055840) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4093812749) (lf 1144031962157006934) (lf 4093812749) (lf 4093812749)) (node (lf 855787295844155546) (lf 1044959917515800588) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136904298930391) (lf 7010609502809062080526) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496542763149099064) (lf 114361021104176) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88859811120682653817520134) (lf 8855473078959908634670) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878649892996) (lf 15235022880) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892579) (lf 96766955749396) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 1044949469739335760) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 12080283700) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1022431476434206768) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 936830092662407188) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 105015105904783) (lf 126456320278586) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465414) (lf 7010438364923710062604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958059) (lf 118757322850326) (lf 1958059) (lf 1958059))) (node (node (lf 117657878806662) (lf 1089590) (lf 117657878806662) (lf 117657878806662)) (node (lf 9002857885867424645268) (lf 125358687682646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51133264076821) (lf 7010438366023221690382) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007267) (lf 108862389141536) (lf 2007267) (lf 2007267))) (node (node (lf 6375563279) (lf 1144040758115811430) (lf 6375563279) (lf 6375563279)) (node (lf 12819325103) (lf 1022425976996937748) (lf 12819325103) (lf 12819325103)) (node (lf 53332555767885) (lf 118756785979406) (lf 53332555767885) (lf 53332555767885)) (node (lf 14093884496544365527102) (lf 108864268189756) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 136351522422836) (lf 1400995) (lf 1400995)) (node (lf 14564270277) (lf 12751495230) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 84672461881366) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3473785) (lf 2214731789) (lf 2214731789)) (node (lf 1450159) (lf 9150621000632472748108) (lf 1450159) (lf 1450159)) (node (lf 1071971074416623758) (lf 7305631306099873546252) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584211047) (lf 792718203121172506) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780629) (lf 1144026464598868044) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119897) (lf 126459138850916) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038939215151174) (lf 84671925010446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 855774095462613028) (lf 7852433461) (lf 7852433461))) (node (node (lf 15100813457) (lf 810743594062610478) (lf 15100813457) (lf 15100813457)) (node (lf 104466222612656) (lf 972859989528608790) (lf 104466222612656) (lf 104466222612656)) (node (lf 12913288357932668993614) (lf 6789095454835348815892) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3293449) (lf 990896377935134782) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187975) (lf 3490135) (lf 1187975) (lf 1187975)) (node (lf 12685025421) (lf 1117010363385823286) (lf 12685025421) (lf 12685025421)) (node (lf 1663171) (lf 15235416144) (lf 1663171) (lf 1663171)) (node (lf 128108608659657) (lf 7305658333195195957270) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7674638256168252850316) (lf 918829990421299246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 123159127523406) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 846753702068322316) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 114359544709146) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111373) (lf 688133) (lf 1812111373) (lf 1812111373)) (node (lf 94905178124558541550665770) (lf 1022398488668962828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108003719927611542) (lf 7010510423617259749390) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130791) (lf 104464745218086) (lf 16712130791) (lf 16712130791))) (node (node (lf 15369281699) (lf 113261375242286) (lf 15369281699) (lf 15369281699)) (node (lf 55531042054213) (lf 1022408385615937568) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961569) (lf 720657310548230164) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522847) (lf 13154107460) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597722763) (lf 3391845) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 7896134307331279798330) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960662733) (lf 639588119208902668) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150634525732254580904) (lf 7674701301061115166742) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5704687637) (lf 98964972421172) (lf 5704687637) (lf 5704687637)) (node (lf 93091568025198314593337364) (lf 1144037459110920276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906933904) (lf 127552744914956) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919587536) (lf 101165807632416) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478164998020239933460) (lf 15033171975) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 4094124085) (lf 1022405085873045518) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930377) (lf 7305766415188206534670) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238745) (lf 7010609525898806263864) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8486285992611741450374) (lf 131953073193006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 1022420480512458788) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 828743701605318676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 120960775323736) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 548871) (lf 3522871) (lf 15570108510) (lf 548871)) (node (lf 2751782949) (lf 98961684086836) (lf 2751782949) (lf 2751782949)) (node (lf 118211393167559) (lf 1022418281623388198) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 8117414150532183326740) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476787339) (lf 3359079) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1080966172667183162) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 6124985642184786214924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909411) (lf 7305793441184017317910) (lf 909411) (lf 909411))) (node (node (lf 98966046916740) (lf 1116991672560844852) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447573) (lf 1080990361923141716) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933395) (lf 7231790287708884205582) (lf 5704933395) (lf 5704933395)) (node (lf 1085497268139327664) (lf 855771896439357472) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6375612443) (lf 1117018059967332359) (lf 6375612443) (lf 6375612443)) (node (lf 1564735) (lf 124804099981326) (lf 1564735) (lf 1564735)) (node (lf 1117012018962432152) (lf 8560145012202737745934) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521933496) (lf 107764488110136) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 8855464075059188760628) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 1022421581366280248) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 120956211920916) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 113811198697611) (lf 3359091) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 9150512914241415659596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300615) (lf 5903651734897633214476) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 127553416003606) (lf 1941613) (lf 1941613))) (node (node (lf 5972893719) (lf 1026922978548154426) (lf 5972893719) (lf 5972893719)) (node (lf 34638307680295) (lf 139652339056726) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 8117243010447808053262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 118757993938976) (lf 2023603) (lf 2023603))) (node (node (lf 6375858191) (lf 16107233392) (lf 6375858191) (lf 6375858191)) (node (lf 12819341497) (lf 124804502634516) (lf 12819341497) (lf 12819341497)) (node (lf 15034196172) (lf 5682272796012252938260) (lf 15034196172) (lf 15034196172)) (node (lf 17114710206) (lf 120958896275516) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1171591) (lf 3244369) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 13690830902) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 15235317828) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 7231844335302459260950) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 3359103) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 9372062994310682837068) (lf 11879702673) (lf 11879702673)) (node (lf 62127843434573) (lf 6936714439023520940044) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 103364428267546) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139161) (lf 1080977169192976462) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 9372063007504822370404) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 7010483402019495477262) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 792724800190939174) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013838499) (lf 837765192095285294) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 10067140630) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 693635712783958036) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 891820484667686980) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253509) (lf 3277145) (lf 1253509) (lf 1253509)) (node (lf 15906349197) (lf 15301640246) (lf 15906349197) (lf 15906349197)) (node (lf 51132727140365) (lf 15235481688) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835915977) (lf 96767089967126) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 1035923580733145134) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 131955220676686) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556937) (lf 882782499087351820) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 10335535130) (lf 1974385) (lf 1974385))) (node (node (lf 6241624091) (lf 139647037456468) (lf 6241624091) (lf 6241624091)) (node (lf 105016045559963) (lf 1022408384273760268) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769429) (lf 792711606051405838) (lf 66526963769429) (lf 66526963769429)) (node (lf 1144050661371723990) (lf 127554489745446) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 8412526037914533249156) (lf 123156980039726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907571876035) (lf 1022424878290599968) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709823844512) (lf 7674584206371291693076) (lf 123709823844512) (lf 123709823844512)) (node (lf 3309863) (lf 118760544075846) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 102266661453876) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 1022431475763118118) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705543946405) (lf 104463537258516) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7453250302387237781643) (lf 3539303) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 117660227125306) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854107422429315212) (lf 7231790286609372577804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133264657432618) (lf 891795195900248086) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5838921751) (lf 12080701492) (lf 5838921751) (lf 5838921751)) (node (lf 103915996881045) (lf 16107044948) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728707) (lf 8559955861018387841038) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 882793494203629600) (lf 974931) (lf 974931))) (node (node (lf 4228128783) (lf 15301927012) (lf 4228128783) (lf 4228128783)) (node (lf 4228341807) (lf 1022405086275698708) (lf 4228341807) (lf 4228341807)) (node (lf 14832722075) (lf 882783598598979598) (lf 14832722075) (lf 14832722075)) (node (lf 1121530463204868280) (lf 120958627840056) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 172037) (lf 3293511) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 8855473082258443518004) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1022421581634715708) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 6493947550754970746902) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 927837190414786694) (lf 3506547) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1450033) (lf 1144026463994544204) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 8117261023746805940236) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 7231844337501482516506) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825475609) (lf 12483354682) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 8855473106447699329120) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 6125012664882062114830) (lf 1761367) (lf 1761367)) (node (lf 1108019663920054450) (lf 127554087092256) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (node (lf 12819308705) (lf 1022405086409916438) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701903) (lf 7305586274501646270484) (lf 69825498701903) (lf 69825498701903)) (node (lf 3514795) (lf 7674737351848366751806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204807) (lf 3424597) (lf 204807) (lf 204807)) (node (lf 11879669901) (lf 1117005965339246646) (lf 11879669901) (lf 11879669901)) (node (lf 13893214411) (lf 1022438074980466758) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227497) (lf 8117288050842128351254) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14026940559) (lf 3473791) (lf 14026940559) (lf 14026940559)) (node (lf 1450129) (lf 13825114190) (lf 1450129) (lf 1450129)) (node (lf 62128917192781) (lf 7674638245168773726220) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 855768597904474138) (lf 7449731119) (lf 7449731119))) (node (node (lf 12550627475) (lf 13825515598) (lf 12550627475) (lf 12550627475)) (node (lf 136901614280857) (lf 136354877866086) (lf 136901614280857) (lf 136901614280857)) (node (lf 118211661586583) (lf 8117288046444081840142) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 7674674288259443916838) (lf 8523800679) (lf 8523800679))) (node (node (lf 1351717) (lf 7600896323561772761134) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1022413882771505178) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 6936696429023057936404) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 8560226106682844512324) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384593) (lf 3375457) (lf 1384593) (lf 1384593)) (node (lf 1062952877965000844) (lf 1144046255204073526) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 100344827939107644646129676) (lf 15571116136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835899593) (lf 828744801116946454) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 1080959577141149742) (lf 12013723795) (lf 12013723795)) (node (lf 837768498751226002) (lf 1008923970718318676) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178579089) (lf 8117504218126684389388) (lf 132505178579089) (lf 132505178579089)) (node (lf 111225344864161882050265136) (lf 6936723457217891975200) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 4093911053) (lf 14362001413) (lf 4093911053) (lf 4093911053)) (node (lf 105015911211163) (lf 1022431474018287628) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048106303450790821912) (lf 828740403070435342) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466164280) (lf 855780692532379696) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 56628540203047) (lf 9150611976940543574062) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 1022438072430329888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827491) (lf 7231871355800711905300) (lf 827491) (lf 827491)) (node (lf 3522863) (lf 8560262142076933308496) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 113261777895476) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 1022420481317765168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 8117459186528457113620) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13758472331) (lf 3539307) (lf 13758472331) (lf 13758472331)) (node (lf 131403519221927) (lf 9371954898024021098554) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523106831) (lf 666609716973174796) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 114359276273686) (lf 1941675) (lf 1941675))) (node (node (lf 963853893275631750) (lf 9060384822) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759956) (lf 123159664394326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369429) (lf 6493929531958414721038) (lf 48933972369429) (lf 48933972369429)) (node (lf 679987) (lf 8117459193125526880288) (lf 679987) (lf 679987))) (node (node (lf 4228079639) (lf 15435874309) (lf 4228079639) (lf 4228079639)) (node (lf 69823216672815) (lf 1022418280415428628) (lf 69823216672815) (lf 69823216672815)) (node (lf 120960373571738) (lf 936826794127523854) (lf 120960373571738) (lf 120960373571738)) (node (lf 14093884496544902529118) (lf 107764756545596) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1220741) (lf 3440973) (lf 1220741) (lf 1220741)) (node (lf 3959775267) (lf 9150666023434607001652) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 15235252284) (lf 14564270279) (lf 14564270279)) (node (lf 8781695141208057757862) (lf 8117261029244364079126) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214731791) (lf 3408249) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914795094032) (lf 8486529206778466173004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 936862535504150670) (lf 6789122472035066576908) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1941733) (lf 7010510430214329516058) (lf 1941733) (lf 1941733))) (node (node (lf 10805780631) (lf 13690830853) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136297) (lf 136354475212896) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106488855) (lf 7969687072256372719630) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 101166076067876) (lf 8121131061) (lf 8121131061))) (node (node (lf 6509830161) (lf 17046741118) (lf 6509830161) (lf 6509830161)) (node (lf 12685025441) (lf 1022420479572934678) (lf 12685025441) (lf 12685025441)) (node (lf 6376054863) (lf 675621314274443284) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 114361960628286) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598033) (lf 3408215) (lf 598033) (lf 598033)) (node (lf 12685025445) (lf 123151745450038) (lf 12685025445) (lf 12685025445)) (node (lf 13893198019) (lf 124808529166416) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642281) (lf 6936714444521079078934) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879587985) (lf 1089543) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 9150548944137946316878) (lf 16174686353) (lf 16174686353)) (node (lf 101553310987325458780586000) (lf 101164465455116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194287) (lf 891797394923503642) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214813709) (lf 125353251864660) (lf 2214813709) (lf 2214813709)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068054) (lf 8560027918612425900046) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986798647) (lf 103365233573926) (lf 7986798647) (lf 7986798647))) (node (node (lf 88255274414891845003001860) (lf 112161863598126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 972862188551864346) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738332016672) (lf 7674566191972782178324) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408159) (lf 990899676470018116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646761) (lf 3490145) (lf 1646761) (lf 1646761)) (node (lf 26941189349391) (lf 8855355991966666555450) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301381) (lf 6493893502061884063756) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063176) (lf 7969840199041750106134) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 11678048302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 14362001492) (lf 31339638464533) (lf 31339638464533)) (node (lf 8265082710607389065360) (lf 990868890144440332) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057856721) (lf 96767761055776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6241296397) (lf 1026943867054456839) (lf 6241296397) (lf 6241296397)) (node (lf 846779546229620890) (lf 9396051980) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709622509721) (lf 846754801579950094) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 118759067680816) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 96218610196643) (lf 9150620984139798331438) (lf 96218610196643) (lf 96218610196643)) (node (lf 1630279) (lf 1022408385884373028) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 6936804515414115024916) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 13959413840) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 9150548929844295155764) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 1022435874480783408) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 114359142055956) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5301739535) (lf 3441009) (lf 5301739535) (lf 5301739535)) (node (lf 105015105872015) (lf 131953878499386) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364581849158054887438) (lf 7674521151578461880332) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1859787) (lf 990874387702579222) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 442375) (lf 1253401) (lf 1253401)) (node (lf 31339772796951) (lf 126458199326806) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972254741) (lf 7231799294908138962958) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 8117504229121800667168) (lf 2007251) (lf 2007251))) (node (node (lf 6375858203) (lf 1144040758250029158) (lf 6375858203) (lf 6375858203)) (node (lf 17114325179) (lf 1022431474555158548) (lf 17114325179) (lf 17114325179)) (node (lf 6510321749) (lf 990869989656068110) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 114361826410556) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 122887) (lf 3408207) (lf 122887) (lf 122887)) (node (lf 1532075) (lf 139650057355316) (lf 1532075) (lf 1532075)) (node (lf 15638012101) (lf 15235268670) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243941) (lf 6493974572352735019030) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 3506553) (lf 3288473613) (lf 3288473613)) (node (lf 11879702673) (lf 126457528238156) (lf 11879702673) (lf 11879702673)) (node (lf 1071970524325265550) (lf 7674566187574735667212) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523751535) (lf 96767358402586) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393365) (lf 963883579015348302) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 9371981942711529554020) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038939215151126) (lf 6125039686479826386958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 104464611000356) (lf 16712114405) (lf 16712114405))) (node (node (lf 123156108083344) (lf 6862999539014284247086) (lf 123156108083344) (lf 123156108083344)) (node (lf 104466222612640) (lf 1022435872735952918) (lf 104466222612640) (lf 104466222612640)) (node (lf 1843297) (lf 6936669407425293664276) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 120959030493246) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253511) (lf 3539287) (lf 1253511) (lf 1253511)) (node (lf 15906250893) (lf 14362001462) (lf 15906250893) (lf 15906250893)) (node (lf 1663115) (lf 1022438076188426328) (lf 1663115) (lf 1663115)) (node (lf 128108608659625) (lf 7674593214670058078230) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1204243) (lf 927837189676056622) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 9371954909019137376334) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595529) (lf 103363488743436) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718415) (lf 972862188216320026) (lf 17114718415) (lf 17114718415))) (node (node (lf 4093861909) (lf 1089620) (lf 4093861909) (lf 4093861909)) (node (lf 94905178124558541550665754) (lf 1022399588180606988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 747675609777618958) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 108862791794726) (lf 16712130775) (lf 16712130775))) (node (node (lf 125906229436579) (lf 9371873826633658515502) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 1022413883174158368) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 8560009907512451268628) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178789) (lf 127556503011396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10403029131) (lf 3424613) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 8855364999165921312826) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301325) (lf 78074720927756) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579047833768) (lf 7969849206241004863510) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 83418980840614172431630340) (lf 927840488210939956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568007182266614972436) (lf 1035953265466703956) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8855446076609772716176) (lf 5534689832924518449166) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587504) (lf 7010609512704666730528) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10478164998020239933452) (lf 15033491552) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 12685107381) (lf 1022413881966198798) (lf 12685107381) (lf 12685107381)) (node (lf 136904298930329) (lf 7674701296663068655630) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238713) (lf 103366441533496) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1035920284480454790) (lf 9372026949020989390894) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 1022421580024102948) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 8560117993903508357140) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359031) (lf 14496284760) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286739) (lf 3211577) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 963869282075590708) (lf 3288670247) (lf 3288670247)) (node (lf 127008023060679) (lf 1022420480646676518) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132933) (lf 846758100114833428) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624270987) (lf 3408231) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 12482936890) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 6789068428839538032652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909355) (lf 882787996645490710) (lf 909355) (lf 909355))) (node (node (lf 98966248267908) (lf 1116991671687872519) (lf 98966248267908) (lf 98966248267908)) (node (lf 101716973625493) (lf 1117019159478976596) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761491) (lf 7674512145478718750734) (lf 1761491) (lf 1761491)) (node (lf 974965) (lf 104464342564896) (lf 974965) (lf 974965))) (node (node (lf 2214780943) (lf 15301640197) (lf 2214780943) (lf 2214780943)) (node (lf 34638576148527) (lf 15234875406) (lf 34638576148527) (lf 34638576148527)) (node (lf 9150593986187843141784) (lf 104463134605326) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521802424) (lf 114361557975096) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 9150611980239078457396) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 1022431476971077688) (lf 5973286981) (lf 5973286981)) (node (lf 135805324288199) (lf 9932881940) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 783705509597364358) (lf 3391859) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 113263388508236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300559) (lf 6789095450437302304780) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194661) (lf 6789122479731647971354) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214797333) (lf 1116994971095728186) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 8486529217773582450784) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974708232082422267924) (lf 675618015739559950) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859795) (lf 990879885260718112) (lf 1859795) (lf 1859795))) (node (node (lf 10551960982613844508694) (lf 16643981317) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12819341489) (lf 9932922900) (lf 12819341489) (lf 12819341489)) (node (lf 53332690001999) (lf 5903633724897170210836) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204243271870) (lf 12617236540) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 1144026463994478646) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 13154345028) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755017) (lf 7305631311597431685142) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731956877) (lf 3383707) (lf 9731956877) (lf 9731956877)) (node (lf 16174686383) (lf 139651667968076) (lf 16174686383) (lf 16174686383)) (node (lf 44535523155985) (lf 7674584201973245181964) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927727) (lf 7674701303260138422298) (lf 7449927727) (lf 7449927727))) (node (node (lf 7969822190145161576596) (lf 1080977169327194190) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 139653278580836) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 7231844330904412749838) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 8560081975002093977638) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476983971) (lf 927837185984872494) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 15234940950) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 84672327663636) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211543) (lf 108864805060676) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384581) (lf 3293529) (lf 1384581) (lf 1384581)) (node (lf 846773498378748044) (lf 1117019159478976566) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 51132458639373) (lf 14764761180) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835915945) (lf 6936804516513626652694) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013707411) (lf 1080959575597105157) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 136353267253326) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 107761535320076) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 127553684439066) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214764557) (lf 1008923973335646294) (lf 2214764557) (lf 2214764557)) (node (lf 103916399648923) (lf 1022418279878557708) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865737) (lf 8560081961807954444302) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 8560118009296671146032) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 9371954891426951331886) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 1022425977802244128) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709823778976) (lf 8117306064141126238228) (lf 123709823778976) (lf 123709823778976)) (node (lf 3440943) (lf 13288325190) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 9371783757939645825076) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 1022435873809694758) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229124) (lf 8117450179329202356244) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1155085) (lf 3359083) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 9371909862027747311674) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 7305577262904345001996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 8560181045397803286550) (lf 1958125) (lf 1958125))) (node (node (lf 84023517546404981246148614) (lf 1144013269854748677) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 16643981396) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 81373390077966) (lf 1728659) (lf 1728659)) (node (lf 974899) (lf 8560172043696106668064) (lf 974899) (lf 974899))) (node (node (lf 6375612431) (lf 1080990363332509798) (lf 6375612431) (lf 6375612431)) (node (lf 69823216705583) (lf 1022407285298987028) (lf 69823216705583) (lf 69823216705583)) (node (lf 14765670602) (lf 107761669537806) (lf 14765670602) (lf 14765670602)) (node (lf 1040507) (lf 12348801080) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3342663) (lf 303109) (lf 303109)) (node (lf 3154468899) (lf 9150620987438333214772) (lf 3154468899) (lf 3154468899)) (node (lf 7047159881) (lf 1022425979681292348) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 7231817313704694988822) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 927837190347636870) (lf 3539315) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62125695688745) (lf 8486466156383682871372) (lf 62125695688745) (lf 62125695688745)) (node (lf 113813078204559) (lf 693631314737446924) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177933) (lf 8117288053041151606810) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972959257) (lf 1144016568860000314) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 126458870415456) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 6493947546356924235790) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 91270471270436) (lf 2007157) (lf 2007157))) (node (node (lf 270361) (lf 1144050653720461432) (lf 270361) (lf 270361)) (node (lf 12819243169) (lf 1022408384944848918) (lf 12819243169) (lf 12819243169)) (node (lf 6510338127) (lf 7674521155976508391444) (lf 6510338127) (lf 6510338127)) (node (lf 3547567) (lf 891817186132803646) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598023) (lf 3473749) (lf 598023) (lf 598023)) (node (lf 12684976293) (lf 13825065014) (lf 12684976293) (lf 12684976293)) (node (lf 13758980291) (lf 124807858077766) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 720658410059857942) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (node (lf 1974449) (lf 1144027563506171982) (lf 1974449) (lf 1974449)) (node (lf 62127843418129) (lf 96766418878476) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 8560145018799807512602) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627467) (lf 13825531982) (lf 12550627467) (lf 12550627467)) (node (lf 16711622825) (lf 9372063008604333998182) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 720654012013346830) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 8560118003799113007142) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894308389) (lf 8855274920576303972398) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 1022418280818081818) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517712) (lf 7010483405318030360596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 114362363281476) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646737) (lf 3408225) (lf 1646737) (lf 1646737)) (node (lf 1062952877562298508) (lf 16643981366) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 100344827939109294114897932) (lf 5460875833932270125068) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899561) (lf 101165136543766) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161207443) (lf 1116988374025961518) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1026938369496236116) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 936825694615896076) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 91270202834976) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6241394701) (lf 14362386518) (lf 6241394701) (lf 6241394701)) (node (lf 855787295844221098) (lf 1022438071088152588) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 103972048137830297584074776) (lf 8560117990604973473806) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466033208) (lf 104465416306736) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88858040197222780681601030) (lf 125356003328046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026930679425286276) (lf 124805307940896) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843875) (lf 7674638249566820237332) (lf 843875) (lf 843875)) (node (lf 3244337) (lf 118761215164496) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 963869282075836468) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489772093574) (lf 1022424879364341808) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074083391570215076) (lf 891794096388620308) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13758505101) (lf 3285391) (lf 13758505101) (lf 13758505101)) (node (lf 105015240155279) (lf 8855464078357723643962) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784527) (lf 81373255860236) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958115) (lf 8117540252421261557782) (lf 1958115) (lf 1958115))) (node (node (lf 963853893275631750) (lf 125353251864630) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 9371954913417183887446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51132995625029) (lf 6789077437138304417806) (lf 51132995625029) (lf 51132995625029)) (node (lf 111830139851395718072385586) (lf 891800693458386976) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375563287) (lf 15436128358) (lf 6375563287) (lf 6375563287)) (node (lf 8523341879) (lf 1022420479438716948) (lf 8523341879) (lf 8523341879)) (node (lf 14094516378) (lf 114358739402766) (lf 14094516378) (lf 14094516378)) (node (lf 14093884496544902529086) (lf 7969885255928744820796) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3457357) (lf 1351813) (lf 1351813)) (node (lf 3959775243) (lf 131953475846196) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 1022431477373730878) (lf 15638012103) (lf 15638012103)) (node (lf 9076843046387410583718) (lf 693636812295585814) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473615) (lf 3424633) (lf 3288473615) (lf 3288473615)) (node (lf 1369155862660448272) (lf 9150611993433217990732) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8781587041621250719886) (lf 6936696424625011425292) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941709) (lf 91269800181786) (lf 1941709) (lf 1941709))) (node (node (lf 12416393367) (lf 13691297868) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 9372063005305799114848) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232641470535) (lf 8117261024846317568014) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564565) (lf 7010609514903689986084) (lf 7852564565) (lf 7852564565))) (node (node (lf 6509830169) (lf 17046683655) (lf 6509830169) (lf 6509830169)) (node (lf 12416589985) (lf 1022425977131155478) (lf 12416589985) (lf 12416589985)) (node (lf 8523604055) (lf 82473304375316) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 972881979425620030) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598057) (lf 3424599) (lf 598057) (lf 598057)) (node (lf 11879620749) (lf 688182) (lf 11879620749) (lf 11879620749)) (node (lf 1695947) (lf 1044959922079203408) (lf 1695947) (lf 1695947)) (node (lf 132506789404901) (lf 6936723451720333836310) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14027071633) (lf 810743599364210734) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 117661569302606) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 7010609501709550452748) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 108861986488346) (lf 17114718439) (lf 17114718439))) (node (node (lf 4093911067) (lf 125351037140999) (lf 4093911067) (lf 4093911067)) (node (lf 34638710399003) (lf 139654620758136) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076770979996205891734) (lf 90169483231246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 7674701309857208188966) (lf 7986667575) (lf 7986667575))) (node (node (lf 11342749859) (lf 927837186387722286) (lf 11342749859) (lf 11342749859)) (node (lf 1613893) (lf 10335576090) (lf 1613893) (lf 1613893)) (node (lf 12986944727638820388896) (lf 7969714097152671875092) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440927) (lf 120959433146436) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7379454317793767374980) (lf 3514795) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 112162668904506) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 7010402336126691033100) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063144) (lf 846759199626461206) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1220629) (lf 1144009971790233646) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 1144031961552699476) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855378520966094717072) (lf 120955675049996) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057660081) (lf 828750298675085344) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6241624085) (lf 15033171973) (lf 6241624085) (lf 6241624085)) (node (lf 855786745484361882) (lf 15234859020) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136903762043081) (lf 8560136005003482988558) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456441) (lf 120958090969136) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 127005338443943) (lf 126455514972206) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630151028807) (lf 1022413883442593828) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859747) (lf 7010591491709087449108) (lf 1859747) (lf 1859747)) (node (lf 3391797) (lf 127557308317776) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 117659824472116) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 1022438073504071728) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 972858889681436692) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 43433863553039) (lf 3457393) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458745999) (lf 9372026955618059157562) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 8117243009348296425484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859755) (lf 120956346138646) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 1105974) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930791) (lf 131955757547606) (lf 34638441930791) (lf 34638441930791)) (node (lf 51132995510293) (lf 7305586271203111387150) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 936836689732173856) (lf 2007219) (lf 2007219))) (node (node (lf 4228046863) (lf 16107044869) (lf 4228046863) (lf 4228046863)) (node (lf 17114325167) (lf 972858890016981012) (lf 17114325167) (lf 17114325167)) (node (lf 6510321741) (lf 120955809267726) (lf 6510321741) (lf 6510321741)) (node (lf 17114775790) (lf 972880879913992252) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 188423) (lf 3440975) (lf 188423) (lf 188423)) (node (lf 1400971) (lf 12482723894) (lf 1400971) (lf 1400971)) (node (lf 14564335817) (lf 1022431477776384068) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 6789122477532624715798) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 131955086458956) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 8117288045344570212364) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 828747000140202010) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877013) (lf 1008919575289135182) (lf 14563877013) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 131956697071716) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103367511432038939215052822) (lf 6493974567954688507918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114357) (lf 118758262374436) (lf 16712114357) (lf 16712114357))) (node (node (lf 1335331) (lf 8855247898978539700270) (lf 1335331) (lf 1335331)) (node (lf 104466222547104) (lf 1022438071759241238) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332690051161) (lf 7010456383720266088468) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195149) (lf 12751454270) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3178841) (lf 1384583) (lf 1384583)) (node (lf 12684927117) (lf 1144031961552699446) (lf 12684927117) (lf 12684927117)) (node (lf 1679437) (lf 124809066037336) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 747680007824130070) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1543675923) (lf 963865986695086126) (lf 1543675923) (lf 1543675923)) (node (lf 3959840803) (lf 125358150811726) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353743) (lf 7969849200743446724620) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718383) (lf 118757591285786) (lf 17114718383) (lf 17114718383))) (node (node (lf 6241345557) (lf 688135) (lf 6241345557) (lf 6241345557)) (node (lf 94905178124558541550600218) (lf 1022401787203895308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348821) (lf 8560036925811680657422) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 114360350015526) (lf 17114783975) (lf 17114783975))) (node (node (lf 12148088997) (lf 11677630510) (lf 12148088997) (lf 12148088997)) (node (lf 97926090784102505085681668) (lf 1022418281220735008) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 87970862596116) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195173) (lf 114362497499206) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476770955) (lf 3457381) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 113262180548666) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 5682263784414951669772) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052578913616040) (lf 855766398881218582) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 810731505810817156) (lf 1026919677798285319) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025196665124454420) (lf 1080989262411497556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 5682263785514463297550) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 8117414157129253093408) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214813719) (lf 1144037459715145824) (lf 2214813719) (lf 2214813719)) (node (lf 1548475) (lf 1022420479036063758) (lf 1548475) (lf 1548475)) (node (lf 1117015867454570696) (lf 7969849201842958352398) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641107641) (lf 7674701319752812838968) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1035923583082487942) (lf 136351119769646) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 1022431475628900388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 101165002326036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408183) (lf 127557845188696) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 12080037940) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 1022421580158320678) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644037) (lf 103364025614356) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476885643) (lf 3424615) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 1144016568389894202) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 6936642381429482881036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811051) (lf 107762206408726) (lf 811051) (lf 811051))) (node (node (lf 1237015) (lf 12080021509) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 15435874388) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134467) (lf 7969660050658608447502) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 7305793446681575456800) (lf 958547) (lf 958547))) (node (node (lf 4228128791) (lf 15301910628) (lf 4228128791) (lf 4228128791)) (node (lf 4228341815) (lf 675621314609987604) (lf 4228341815) (lf 4228341815)) (node (lf 1117015867454455960) (lf 7305793436785970806798) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9187586568371679461560) (lf 118759604551736) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 15637815465) (lf 125356405981236) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 12348842040) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288167) (lf 127553281785876) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 927820697673220230) (lf 3424627) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8781505959783715618958) (lf 963882476215369804) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 6936669403027247153164) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194637) (lf 6936696432321592819738) (lf 7584194637) (lf 7584194637))) (node (node (lf 3825410069) (lf 12482723845) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 8855464099248444571744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 82472901722126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 120957017227296) (lf 1859763) (lf 1859763))) (node (node (lf 10551960982613844508686) (lf 16644087928) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12819341473) (lf 15234924564) (lf 12819341473) (lf 12819341473)) (node (lf 69825498701911) (lf 6789077440436839301140) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 127555966140476) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 963883575726948406) (lf 12550758539) (lf 12550758539)) (node (lf 5167996995) (lf 1022431477910601798) (lf 5167996995) (lf 5167996995)) (node (lf 66527500754985) (lf 7674566193072293806102) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805715087) (lf 3408255) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849681) (lf 963883575726997582) (lf 132503030849681) (lf 132503030849681)) (node (lf 62128917192783) (lf 6936723446222775697420) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 7969849208440028119066) (lf 8523735119) (lf 8523735119))) (node (node (lf 1269787) (lf 1117005965339246599) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 131956831289446) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 7674566188674247294990) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 96768163708966) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013854883) (lf 95663149203502) (lf 12013854883) (lf 12013854883)) (node (lf 5570601027) (lf 1022405086678351898) (lf 5570601027) (lf 5570601027)) (node (lf 53332555800657) (lf 6125039689778361270292) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227927) (lf 7969930296323065118788) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646725) (lf 3277151) (lf 1646725) (lf 1646725)) (node (lf 1062952877965000868) (lf 15435874358) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100344827939109294114947140) (lf 15235514460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803301) (lf 7010591492808599076886) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161191059) (lf 1080959577006932014) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 9372062995410194464846) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353741) (lf 8117459182130410602508) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 7674584212968361459744) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4093911061) (lf 1026938369496236039) (lf 4093911061) (lf 4093911061)) (node (lf 103916399583387) (lf 1022420478901846028) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865689) (lf 96766553096206) (lf 66526426865689) (lf 66526426865689)) (node (lf 66527500640313) (lf 101166881374256) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 56628540153895) (lf 8486529190285791756334) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907840344261) (lf 1022431475360464928) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709555343520) (lf 90169885884436) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457327) (lf 127556637229126) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 8486421107193269551156) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 15235072038) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229092) (lf 882786897133862932) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5167521805) (lf 3457387) (lf 5167521805) (lf 5167521805)) (node (lf 105015240155303) (lf 8855446063959214129210) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695823) (lf 7674512144379207122956) (lf 1695823) (lf 1695823)) (node (lf 1941731) (lf 108861718052886) (lf 1941731) (lf 1941731))) (node (node (lf 118207768879251) (lf 1144013270325116980) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 1144050653250650196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51133264076883) (lf 5903633721598635327502) (lf 51133264076883) (lf 51133264076883)) (node (lf 811091) (lf 107762877497376) (lf 811091) (lf 811091))) (node (node (lf 6375858209) (lf 1080990363466727526) (lf 6375858209) (lf 6375858209)) (node (lf 8523341883) (lf 1022408384810631188) (lf 8523341883) (lf 8523341883)) (node (lf 14765670554) (lf 891790797853736974) (lf 14765670554) (lf 14765670554)) (node (lf 1007675) (lf 855787289602146364) (lf 1007675) (lf 1007675)))) (node (node (node (lf 565253) (lf 3375437) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 126455917625396) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 1022431477239513148) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 7305604289999667413014) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 62125695688721) (lf 117661435084876) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405532684431) (lf 84671790792716) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974509) (lf 720660609083113498) (lf 1974509) (lf 1974509))) (node (node (lf 5973155865) (lf 927853682484691020) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 9371981940512506298464) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775721031) (lf 7010456380421731205134) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131109) (lf 96768029491236) (lf 8121131109) (lf 8121131109))) (node (node (lf 794657) (lf 1144050653250650119) (lf 794657) (lf 794657)) (node (lf 12685090993) (lf 1022413882503069718) (lf 12685090993) (lf 12685090993)) (node (lf 8523620447) (lf 7969669061156398088212) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 108864402407486) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204817) (lf 3490133) (lf 204817) (lf 204817)) (node (lf 11476967565) (lf 1144027563506122806) (lf 11476967565) (lf 11476967565)) (node (lf 1679563) (lf 15235334214) (lf 1679563) (lf 1679563)) (node (lf 66527500738601) (lf 87970996813846) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456909) (lf 3539327) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 8265105228598277226574) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 7674674273965792755724) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 104463939911706) (lf 17114734831) (lf 17114734831))) (node (node (lf 102264984453258) (lf 1144027564110495822) (lf 102264984453258) (lf 102264984453258)) (node (lf 16711622809) (lf 139653412798566) (lf 16711622809) (lf 16711622809)) (node (lf 1108004270019068102) (lf 87970459942926) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800631) (lf 101166210285606) (lf 8523800631) (lf 8523800631))) (node (node (lf 10773132748219717271556) (lf 102266258800686) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13624729795) (lf 1022420479841370138) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 7231844334202947633172) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391773) (lf 8560262135479863541828) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1384601) (lf 3440993) (lf 1384601) (lf 1384601)) (node (lf 1062952877964951692) (lf 17046683702) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912724082829) (lf 5534662810227242549260) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 7010609507207108591638) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013756563) (lf 11677319173) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286629) (lf 1035945568885194836) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353681) (lf 114358605185036) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 7674638256163890004000) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6241624097) (lf 14362402902) (lf 6241624097) (lf 6241624097)) (node (lf 855787295844221082) (lf 124803965763596) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622509769) (lf 101164599672846) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643491687329514818043960) (lf 107763951239216) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88859811084653856798556166) (lf 9371972905825460846638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878448541828) (lf 1044959918857977888) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876195) (lf 8560081965106489327636) (lf 1876195) (lf 1876195)) (node (lf 3260721) (lf 120960238452816) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 1116991671688134708) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 1022425978875985968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 8117504222524730900500) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3375473) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221903) (lf 125356808634426) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104501263) (lf 5903633720499123699724) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 972859989193064470) (lf 1958091) (lf 1958091))) (node (node (lf 117657945956486) (lf 442373) (lf 117657945956486) (lf 117657945956486)) (node (lf 9002857884217955877012) (lf 8486529212276024311894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133264076869) (lf 6936651389728249266190) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023669) (lf 8560181050895361425440) (lf 2023669) (lf 2023669))) (node (node (lf 4228079631) (lf 15436144742) (lf 4228079631) (lf 4228079631)) (node (lf 8523341871) (lf 1022421578950361108) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 972855591146553358) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 891816086621175868) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1613957) (lf 3490125) (lf 1613957) (lf 1613957)) (node (lf 1433771) (lf 9372026952319524274228) (lf 1433771) (lf 1433771)) (node (lf 14027399365) (lf 1044959920871243838) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 8559982887014198624278) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957263) (lf 3449251) (lf 5435957263) (lf 5435957263)) (node (lf 11879702697) (lf 125358016593996) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074416656526) (lf 7010483400919983849484) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1957999) (lf 7010555466210603302938) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 13691314252) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119913) (lf 139653010145376) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232641372183) (lf 693632414249074702) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 103365099356196) (lf 7852564533) (lf 7852564533))) (node (node (lf 15100813465) (lf 17046757502) (lf 15100813465) (lf 15100813465)) (node (lf 855787295642878112) (lf 1022431474689376278) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 8523604047) (lf 5903651739295679725588) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 118760007204926) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3473751) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906250917) (lf 139646433132598) (lf 15906250917) (lf 15906250917)) (node (lf 13893197963) (lf 13959454800) (lf 13893197963) (lf 13893197963)) (node (lf 136904835916005) (lf 7010510428015306260502) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14027202705) (lf 95666571755566) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 9371909873022863589454) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595533) (lf 8117414146134136815628) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 936833391197290522) (lf 16040911055) (lf 16040911055))) (node (node (lf 6241394715) (lf 136347495596039) (lf 6241394715) (lf 6241394715)) (node (lf 33539064487979) (lf 1022395190134030348) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108004270018969750) (lf 6494001589552452780046) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17114800375) (lf 855775194974240806) (lf 17114800375) (lf 17114800375))) (node (node (lf 12148056227) (lf 9150512897748741242926) (lf 12148056227) (lf 12148056227)) (node (lf 55531042021443) (lf 1022407286104293408) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961617) (lf 8117288049742616723476) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490079) (lf 1044942872669569092) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1138699) (lf 3375461) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 9371864826031473524794) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 7674485122781442850828) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 103364159832086) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5704458261) (lf 1144009971924451374) (lf 5704458261) (lf 5704458261)) (node (lf 93091568025198314593337380) (lf 15033172052) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609906966672) (lf 9396011020) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132506789224625) (lf 8560118000500578123808) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6241624077) (lf 15033475168) (lf 6241624077) (lf 6241624077)) (node (lf 1548349) (lf 1022399588314824718) (lf 1548349) (lf 1548349)) (node (lf 136903762043033) (lf 103363622961166) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775325369) (lf 11811930160) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 783718705347707014) (lf 9371981913024715604014) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 47834057990211) (lf 1022418281489170468) (lf 47834057990211) (lf 47834057990211)) (node (lf 1876069) (lf 7674674278363839266836) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 990910671586295896) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 123157382692916) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 15235153968) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 118757188632596) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5301985295) (lf 3482023) (lf 5301985295) (lf 5301985295)) (node (lf 7010555477762724118670) (lf 136351925076026) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929432590) (lf 675616916227932172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1663147) (lf 1044917583902130198) (lf 1663147) (lf 1663147))) (node (node (lf 2214797335) (lf 139646903238710) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930775) (lf 136353804124246) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726248130400632900) (lf 7674521152677973508110) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023651) (lf 114359947362336) (lf 2023651) (lf 2023651))) (node (node (lf 6375530511) (lf 16107217008) (lf 6375530511) (lf 6375530511)) (node (lf 140200551866543) (lf 972858891627593748) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241820749) (lf 9530228750) (lf 6241820749) (lf 6241820749)) (node (lf 140204243271870) (lf 118759872987196) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 319495) (lf 3457359) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 1144016568389681206) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 1044959921273897028) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498697) (lf 6936696430122569564182) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 11879702697) (lf 9372026965513663807564) (lf 11879702697) (lf 11879702697)) (node (lf 44535523156041) (lf 720652912501719052) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210991) (lf 101165404979226) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416458905) (lf 1026933973664432206) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 9372026978707803340900) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103367511432038389123694614) (lf 6789122473134578204686) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547829) (lf 11006623780) (lf 16443547829) (lf 16443547829))) (node (node (lf 2617548835) (lf 98967723868206) (lf 2617548835) (lf 2617548835)) (node (lf 104465954111648) (lf 82470016630806) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690051105) (lf 7231817312605183361044) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195157) (lf 127556100358206) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3211609) (lf 1646727) (lf 1646727)) (node (lf 15906349221) (lf 15033172022) (lf 15906349221) (lf 15906349221)) (node (lf 51132727140421) (lf 1044959922616074328) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404873) (lf 91269531746326) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3422724115) (lf 963865986829303854) (lf 3422724115) (lf 3422724115)) (node (lf 3959840787) (lf 8855473096552094679118) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573265) (lf 855760901323079692) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040714415) (lf 990876586725834778) (lf 16040714415) (lf 16040714415))) (node (node (lf 4093861901) (lf 1106004) (lf 4093861901) (lf 4093861901)) (node (lf 94905178115550791936065562) (lf 1022405085738827788) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882133) (lf 91268994875406) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783959) (lf 118758396592166) (lf 17114783959) (lf 17114783959))) (node (node (lf 125906229469349) (lf 1144009971320127534) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 1022420480244023328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709823844560) (lf 7010501419716539875348) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309861) (lf 8117540278809540624454) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624254603) (lf 3506533) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 9371873833230728282170) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 5903624713299868942348) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 8560145016600784257046) (lf 909421) (lf 909421))) (node (node (lf 83572884127876) (lf 1035926879268028468) (lf 83572884127876) (lf 83572884127876)) (node (lf 101716973740197) (lf 1117018059967332436) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 5903624714399380570126) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 846764697184600096) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214813711) (lf 1035953267547095140) (lf 2214813711) (lf 2214813711)) (node (lf 12685107381) (lf 1022431474152505358) (lf 12685107381) (lf 12685107381)) (node (lf 1008925627905540248) (lf 8117423154432903200782) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136904835801273) (lf 855785090578890808) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1035923583015338118) (lf 9372062977818008420398) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 15235055652) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598382910851810972958756) (lf 7010609506107596963860) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3424567) (lf 14764720220) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p32066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45de7568e4b0322352a8bac6d109ae1bfa8b9c6d109c21bfa8b8c347061d45be4618876a2db17b4362875303d618728b5c75721b145a6166826ea2cf1c6c2a18784a2cb1f9413f5163859a08ec13451619e6e381c1798f7aa2bf05645e3515d9bba456e66081591d61456636884dd0dfd455e32e91558d9a1bea41fc89f107d3a9e6538cb502b23a9a653c15102ca329a2a0c5410e55454e2ee81baa2a30bac395514f8f1e08bc1c28358a287450c0188035057a08dc134514391e200cc01a9143121245361a38381061d450e8a1865d132a1b1431c80370c1a261c2f58031006a0b34134826f045608ec1bb89290f1e0b6448c875303d60e1430e912306b1452e34c86fea07f40fc38a51498da2137437c51478d9e1e7a8a2c031006a1bec34c8268a287450401880350d320b341345141859a1bea89fc6cd0c6144f63ad85710f0144ee36982c50df518362f7860c910f221c45b883c8c1b1cec333860c90fb227c43e51398d82186a89bc8af0f6a015a88bc057222e073a89ac13500e9447e890911f0f091f0e45e87c2a26715ec03a511f827e447a452c8c1114a1c52898c53312751efe45f87bea25f104c25d512d8af644ae2778074a2530b6416d8a06a24f0ca446487ff916e1ffa892c737114f22dc45387148feb23043fa51239112204a84ac7510a72425430d47bd917e1ef2890c141223f034c03a511d887a1e0288dc0d500e944664238522a22f1f743d947b780ae1edc431486190c222bc4215115875e1bea889c0cb00e944460a18074a21f0b4c1688074a21b0af436982a4a2171b6c22a87a50e42163287ec5910b1e1a5c87e51098eba1b543cf51078f1e0e2443950ef8eaa43ba86fd0df0f3d215645b8854a20b21d442048179036205a881c2b90541440615c82a4a1ff2004444c89f1111424e3c7838921251e563c687950e1a0d6287ec7210f4943ee85686a0a1f306bc2e850f787f2313a41cc8c51071425e2f69096a1eb1d2c3608792a1e7032405350f18d361c942c950ef82160caa876c3f90c3543ae26b84b4a1d3112c24150b9887601d2803c4bd0c721be2802d00506e6401c17390b8a1cf1edc02b50058d3e09141239004900f22bc403480b90d2202a872c39f0f45438e3148678a1c31ab437c50df8e460db286ec6bb0f25436e36986fe911f223c34550d98d9e1e7286bc75f0f3942ce39482e705d242cc2ca50d589861bb2860d0c110a9434e39187a4a063053422d903121a51e663c68798a1a7091c0a68372a1a301b403881baa19f08ec1b650cd8d9e1e8a865c6d120e5432604f8d8090e71d3c3cb47ab8f5621ca863c0e9023116062ae853a8afb15f40388580a18b1d7c2abc39b0f4115462ab87210aa1430e364878d0e9e0e4c3ca50c1916e232285fc45708a6009285ec78d0e961b043ca461f8bda187a85dc21d042e183a446c5f10bea07e23d7c7af111a1a2a85cc2e9216f116c85950b58112052c859c45900491136228844d004911a62618468a16318ec30e50afa1362322856c5f30bea0092855c74d0b621e4a41ac89f106942a64618896a14f1ad483950a5821614fa851c6bb21431e343ca47eb84761faa84fcf051c160594670509d8bde1acc83947eb86fa0db23d6c7ad0fd51f963f2909b916e221a84cc22f04fd425e1fc861ea12b222444f8856a1270b6c1ac42738d021a2437682730939424611782db06c1423e09b8110a11b13fc29c508b8a0a16323c9c78d0f2542262cb858ca10f14142ac50858f1a1e6c84182848fcf227c3f350838fce227c4654113815a02ac00c8069022542060fb86d903f541fe02381f70db2415219fc33f00ae20243dbc8950f6d41f61e484108527011c311829303f10c6601a82170382078a187c30f0e3a0c62147c04704320a3c0fb507b8a0a163a072c0e701ca1caa83cc2e106d941de019873d020941d621884a709e9419639187290a9d3c5e019813b00e93c46314843520c90f3e02483cf0896103a784c219042e099a783cf07083a106c7844f079e22108c7834f0da0ea3c5c20d8f0ca0eb10842138f06a0e708ec35050718dae112c3505063846e418a832c04720c903f607180fca0df084419d506d81c604ec07e506b812e41a611b86b520cf113c350506583f6008c20950638db20a8a830c049086a01d282fcf2b0dca3c7a82ec5f10eba1caa82dc0e3060a03f282cc0970d6a099a82bc363029d1f7645f87dca0ab085c02381c103f5414e1479051808e08640fe4823917a208a827c757209141362718074a0970d840d4880f901e23043e950498dba0e743cf50478716027c0d35045869a0d3c03a50438f1a1d3c1ca879aa08310fc03a503f914e22dc408503d81c2040a81dc0690afd224641b868b0f56224281cc6df097540de282900f0b2a40d622c8410901b231440644f78f1a0b6c3a7836120321e52278c4f100da13da819c4c1088a11a2818c7290b2940be34f8245048e19d633a8594a05b101c012502b84760df41b8502985c20c5a813c5ef0c1940962278592a0470d1c189486b918621aa810c10b0349407e282901d88aa163280dc4550b29406646390179182203a80ac4c10b99404e21d867aa02306bc2e7500f88aa40362828594a0170f24217873b07d9230e46288c2a0131eac46650078b261ca41b950058b2619d6285850d004919ce33980730ce9) (ReplayFast.packedGroup 6 0x16842f2520b8eb2482a90fc40d096148761bd9078a4370f341f452198eba485e36a879ca3c70e648f15215868e1e0a860d0c10a75206e40d8842a42721f42fd52118c721e02426c3db0d521cd427f851f109a211c43e88290bf614e4907c63907e618ba905c6570c5e18d434686d92176482c0fb520d8ab61da2905c1c10c1d40463d5901090b321644495209843a19f2903c17d1d01481610e81f6880701c480784030ade464c2a852038a36389240cc3dd1032015a900c4c107b63f328ffc851116147f61a38788a3f71ac41f39026a3f30cb418851f7810202928fac0e923e704d408851f189be179a8f7c1b9208947b61148676a3d71cbc31e876aa3d308a433d51e7854a0a9c11f81faa3cb1fc43d951e384820db28f0c2eb0036053a8efc081015947767958f230ece3be2159c7b30fe20aca8edcf291c4a054477151d98c7a459e3549166a3af07841885095a12a400a8eac1af1e51474e08687c30f5147463ad806f0aee1e248b48784a39f020487951cd8102029a8e5c0e9029d472626a844b09610b0e16182bf00e9471e1ce91c58dba1e8a8e1c5fb0a3e213c43f51c1819602aa8dfc6db21ad46f606a81baa377353c0c38d26a35f089c33b50ed859643b28cfc553232703a408851918e62158c3b445098aa2153c2848110a2d31cec33b516787b617ea8b1c22f06c144e6113867aa25f1d5c842512d819202aa259c697096543b61648074a12b3e343b38ffaa1230f2420950858db61e72841c12b067d41ae3d387a8a0b7157c3b442738d9609ca825c78f20950216021808485770aec8cf50598bde464282bc011225d40de2f69094a01313b48964cab8d924212653c03120d52316018905891830e4484148bf8ea243b245ec049206d13de1c484f6916f1e348d748b58bda4022457c78d232522b63909166915705a465548a982ce329a451c5ed2271227e3579168913b1abc8b14113808a044a44ac385212121ce3c68872910704ec82d487980f6415a1aec78f06b917ee2f585fa8c3717b430d41d1805a07420e9c02d03a5073e01681ce87bf00bc1ef43dd805e0f721f0c02f07c102460148090821b00f408640fb805603ea0f7c03f03dd07c601f81f083db00fc0f643fd80820ff21fdc04107f50ffe02083fe8f2f1e343cb461d8bda18723e7c8c10f9d20c64608830909323044244875918221e23dcc8c50f71214646288829053231442847fb918a1fea40fc895103d1fbe44a87ee904f225441447c7915e1f1a3e0c8af0f81206e45788269007206c40147f990361fe23ecc81b0fb1216643a8858909f21d4427483790ea20da3ebc8750fad1f4643a87d0911f227c447487b913e2272434c8b711691fde45b87f6909722dc4254821916e21ea40cc8191041211640c8844905b206441647f190d21fc23f1c8690fc51f7e43487de903b22fc40e47a7917a1e9a3f0c8bd0fc11c564568714912722ac38a47bb91521c523dcc8a30e291a2e449868a80af1eec02b47b38f72015a3d8c7b300ad1ea63d88056800f1ea400351b987b61aa439a846b011a09b40e58602a1631ae42f690b086b31e3c1ac43618f1e0d821adc78f06b50d7e3c7835e8f371e343cd45fd8bd617f2300c5eb0c0117fe2f585fe8c0717ac3015035809240d2251c0490945466e021919aa3171abc8c5508f808a423a879c04321e544fe2f8913ea303135c8c051758d5a45d28dbc2372219439636e90e485270864149507f842e41fa840c047210142ee2f790baa0fb012483e50c7808a431a855c6c7215541b6019906c9e23087478840fd806603f20fbc04703ed07e602381f883f7011c0fd41ff808e07fa209c0490825105e024841688230124208440f8092103a20ac049082907f602381fc812f00c404b41c98bea07221e9c5f307a5040e019810281ff00cc07f40a9808602a2056c043015918de2f88636a07b00cc81e4115808a045208cc0450231045e02281168157010c05540a580860292053c043014d0406019810082230114088410580660412307c5ef0c1d184e2f786128c6b17c431a46338be218ca318c5f10c6118be2f8862e83c700d40f143eb806e0faa1f4c03707d10fbe01b83ee87db00dc1f643f1806e0fc2308c5ef0c2118562f78614a343010c8d0460d8d561832446c0471119402e01b900aa36b15847fd51b387820efc1be83a0a36316842c651af872e16d48c951ad87f236428d5c4550d411e9e3d380068f6b1d5c3ce42b580ae1ed445787ed056946a61c083c0810b029404180850d41469e0f586431ec50f4620985f307a21caa8d2c69d048e091439591a38a0e142401250098d821872420c78d0d8e12743cd90091081468606584a52335467e11b80cb01a20a8c82a82688947128c81a519d8e321c7c3c0519b810a029a8ccc043008e0a8a841c6c90b6e027c8219083050d465e2db85b515a91e2e3c59195809215428c9c6c50e961e6a8c8c5f50d3a078c134518f8bd617b459c518d888a130424e518b859e45ca8c4c74b0e9a2c6a8c3cd8504ee3d628c2c75b0aa61c6c3c251838d921b044fa512f803a115c897478b8eb615442a983d108211e263c487170f1544ce2bc9132995705440b28caaa3031b448bfc44b096d45f68be816902da324a8bece2102ca33ca8bdce191a12124c70a51799b023ec42498fac9d57351472181911d55)) (q (ReplayFast.packedGroup 6 0x18c29e5c2e7048a0db29e4c637240a18ba9e3c6150446409a9e2c6b504d94f0e0a68246a6b71cbc9ad53c18eae4e2a9dfc0d501ae0ef2927c0d5249d21ae2b1874310d6173a9dec0c723ed4eee37a86f10d414ee622785a10b2142ce39490b2a76f1c041da8788a76b411403a86710f114ece1ed9374a74f15c43ad93a709de13b482287850f121c6c32e84a30a9d4e9e34b86910bce1bfc37c81b7274d4ec60888550a75f1d3c85053ad8b6e1e4a9d5c44b09ae487a8d2c76123494ea6367938aa74f19bc8874703a21e1c06381868d0e014e9635684e70df122fe2f688bea74704cc08a50a587e642929d0c75f0f414e7e20692ad2722156431b908f043a007c0fb539da6fe1b9a9cdc135022d4e661cd9284a72f156c2a950b38b2a116c85953958a0a153a9c9c1d726bd4e4620687610a9d4e3e359826aa71b19243b450718be241c2901cfd924063fea9c5c39b0f3d4e2640b88cf21414e1e22a84b0a70b4d643b453838ed247fc30d47f58fea22ca9c0d0a10d0a0d62289c7f710d2229c17c85130ed94dfe434889aa6fb1d84317537b8d9a1be29bcc6cf21ad4dde3b3851ea6eb17ec233883710fd4dce21d83f0a6e3195c3c3536f8d761a9c26586e6a6db18e415586e8a1531aec3a18649215242829b5c26704da0b2c04b50e989aa43a29b4c45907d54d9e1118676a0430e5481051f99196232443e88690bfa1dac0e591f8a6cb1c848d853638e460c429a9d35311954d7e170935ea6c3052c9afd029062204ec07f535d83c21acc133489990ea2262973d2e711914d6e32485faa6b321d44595213a42622e2957c87d255d4d5e46190a0a6ab09bc13581d7047a00929a9c87b0dd14d46390878690d721ac3c9534f8a0a1caa934c6b324d142a685486e6a6934d24847534d8ce2450c03a534b89e213ec06584baa69303ac07692e2a2a703548a952e38ef21dcc395410f803e006408792e2a68f039499753458826103c1e792c4a68704549a0c0ed01d61caa99fc079018a025c97a80a5267b112c36f9298a677007c91c5339829e497c05253378a364cd606e80faa6671a3434b8486a50319dc940867c891b12343488484a663120423886a0a65f04e407f47e18d66183a302c13504360d420f6c7e103da09c405244758c0a11d41f5532d8de61bbc350532b8efe4c54994c6ab0cf14c9e2eb86fe8f9b1cfc30a44b9905a1f32259c4b309714c962e58ffaa647035c27d532180d2161298fc47b09f54c7606884f8a63710d420a517f8db645fa98cc68d0d2e122294cc6b525313a6629b8e98a62f1b9480143df8c760f7a98ac77f0cf54c4e074908e846303ac1b9422d88561b9413f8285045a08c405b906aa6231a4434f826688fb11bc23e86a0a61f08a4220877f0cf94c3644487baa617067c72053098c120fb2983c0ef0e554c160e181e2a607085c0fb53018a5615fa97fc0e301fd4bf63bf8350a5f701ec04b52f98792424432b83eca5ef1d7c3cf52f580f203140534795918620343ca47098e121c44979d0a120320d62978c07d01a2025a977c21f03c54bb685f92c4a17300dc85c52eb8a0a154a974c84911654b9e434876a8cff1cbc3a1876b117222c443e88c30bf619fc85052e58f7222c262fcc49181a186462f52e3a346154a970c74b217a42bc45152df8e461ca42a94283845e0a0a848c42f21214b7611c86a0a5b721a446452d9837e073a96bc38b045e411c407835ca5ab1e6443585d0a5a70e5453452d1827a0412967c23b06e14b360a0857f00da06ea965c2e906e54b260998116a58f031c05552c58dae1a823fdc7fb0fe54b0e364879aa58303e417c52bf89fe49ca95ec36f06e21c8c95dc6990f3d4ae62ae85cea56f1aa494b52b58e861e5a959c0e902294ac616b8328a423156c90852af839617f2956c6d70ec2103431752ab888219f2954c39510e54a9e16b88a6a54b0e5c3cb52a1872e4a82951c70d0f354a863648798a53f034c0dd529d846e09aa94dc23705494a6611b86a0a52f0f6c301529583c20c5a8d2c2e1234a41e2949c3650e554a468ef90c8a51f07ac87747ada17e1a82345c09f088a0a1c3d6868aa51b1fb44038340a3af1cfc8eb528b8ae249e2921c7a10f461c8c92152898ec21caa90fc6d7243d482e39d920aa50f07ac19352858eae1e82941c07900494a063ac8636a4ff1b0493288c9208549f63ac926ea4bf0e6492f527b87320ae41de52798eb649ba93bc6c7208549d63ab926ea4e7042c938c55f0a7549be39e83470f0949b634c921ca4d7042c1fc853ea4d307843075267a15e45b287fc75303d645b487f8326a4cb17b43a988a6a4c70b841b75261870e2a72123c24706e1497e120921ca4bb027c3658282a4b70b6c877525980e601bc2c35257813e1b2c8c6485990b214ea2c0c10b0eaa13fc2c050238e7a408a92ac69f04d5494e16d835aa4a304dc08b524f819a121a926ca3506f22a6a925c21b03f94926035806f0375491e38b871d248b1e7c921c69906d943ee0a6814b06d643ea920c7ab117548fe03484faa47b05241ad523b85c20c4a74bce97030a365a12fc25f0d4148e60998110a46f078491ac6b30c2948ce1cd9228a4631ac41f6522f8dbe1a82916c74d0aba1e5c43585cea4570b84395522984764872913c54f0bae12c2912c1d704cd488e09f8074a363113c8d8522189aa) (ReplayFast.packedGroup 6 0x5cc7044fe9845e13da7f0cd971fd2124c7f051b5a36a2c32a39c7210e361e0281bc3f90c7a40da431d0e710c615b21e7c4b32122514c1e786d7096d51c61f49453079612c2983c0f1260d51be12786a088fb11f404b546d805e108c873546b886601d2a34c4310952103aa33c477012d4ffe06893fea8cb10fc35986f30cf9518e2ec94618282161a137c44128bd0996132869304dd12e608684b907f9517e0a09422a8bb182433c46278c4e07ea97ec14325f9516e31481faa8b310d4209430d861a078aa2bc1430efe11042c15455819a025aa29c3c9085e0fa2a28c4390afd513e3af87a4a89b08a403a544b8d2212eaa24c6ab0df5511e219840ea88b01e40628096a887088c83054418db61e8aa1fc43d0bba1612a1ec07b118940ee071903aa877002c0098074a87300240088074a86350c407f430781ca03fa17fc30705fe1caaa1bc06900da161aa1ac43d01aa13caa19c8a5110a187aa18d07701c950be3ad8759082550b602083c5103150ae17f81e2a8530f24848840f0dae18c203ec07d00fe1a82a13c60907d54c2621d9308859f1abc1675425826e4acaa11c031019a01d2252c4a509561a821eec41b078a0fec1ee881d10491e9636d87a4a2931aac8a44297895a12bc350428d851a0a5c350542180d201c427c86ad09e5507e03780710c5219eaa0ec4350c5240d219dc7b310160cea0f8c7e303e1506e036806b07da506601181e2a07704f407f482780da40ea0e9c203037e074a000c82721ce00041fd504181ae4102a0bc02f084a439a63ec43708e60fa2184c309279922a64548c7d02aa321aa05d40b02d605545ae541583c6099aa09c5fd10eb21d44425411810242b261fc69d187d2fde5c68bf718420bd45c9540f81662dfa61fc26d25de09aa57dc64315f52ae631d8ab8944b17bc2f88a23944228943218a22987b30f461f842318a94b6617a92d8a81b031403c80a4a8172f3c0a98b6696cb30840b58b64a81300d4018826ca8071a7439385ef0bea1c64135826712e6500a977c5ef0bea4bbaa03c13d0b0d501606180b516fd500e18981e297f304c4519c0e101fd28b65198a2c971b2fe45ca82ef17192fe617882f317f14ffe23d8096987b10ac2138c3ca7f34fe40b3815517114fe65ca8151179d2dae05c80c116d54f7e9ef8b6702ca2e529efc16727fd06d60da8aee97cf004402c8096964f1c7c392854f0d2a1a6c2588b8b17ce2f945f493df27f22fb2182c305164d500603c80a8a7ff05ac5ac53fd828610cc2c353fb8dee47b2854c6a521514fe6248852f158d4fde09c8104a7eb0d6c582c1790fa2205257fcaff0c762c129f9c0e3020528ce31d8a329657288c31e8a2a964f17bc2fa8bc0964b2c9c592864916552c9e31e8643164d4fc640687f2a7df006404b4be38bf22f8a9f6c041007a2ed2577c0bf05692bb62f785f115de18f457653eb8e3e1c942a953e998d6318c3b38c28a7cf17bc2fa93e58446078a9f1c22304d1470e35483db23854f86621851b18c54f7e5f1851b17d10b3e16786fea7bb17bc2f983eca7b7018403580d101ae41622e5cc6318b2172c5f853d9886e0faa9ebc321175525ce0198972a79f10dc1f653cd827604125d0c8c7202e0d6a02ec5ef0be2017c02e867696db4f345b6816517414f360b4816d16b14c7e068931ea4d34794158511d86320a82871c0d109e5355638f8719087e447262ec5b7159d2f0611081e2935f2f745eb82f31715260e6268c5d0a662f024b9c0e300f642b24abc5ef0be22556038806f0ced241621f86f711fb035c27c481f8d761d0c850481b8e7e49a2001c03d0006349a3dbc7b70ad118b640d84d28c571a3434982a48a97209c43143e186320c363599026809b10cc2c140038a9601046c8862b0a8e3664001804d1a1a0c346c6900b0792012c39f860711fa3682186c04d1a1a01046c8862b0a8e366428d895c809b000c0208d910c56151c6cc854b007e357c81e830d06121cf439f8d551ade012c6c6804d1b420874871404d8ece17e44c1404b87920fb2001c0411b2218ac2a38d991b3e14ac2a5803f1abe01cc2028435086210bc82a81fb1b4236546c68d55003e17042fc80030a36343481e932f0e7e179c4b940038006012c026856907c2207c431462b8c5601c408b462b8c5a36640208d91007e357c7888da10232152c0208d910042007c07084131a1a18ac47e873f07da363428d895712aa1d9c2fc8d6f060e355247ec54b007e357c3028d6f0ece255c482851b05e636346aa860b07d918ae0208d91007e357c31587170e7a402c39d93cd1b1a355428d85f912a918b60208d91007e357c7888da10a9604dc21981150b06038439e900b0efa1cec6868d8d1ade0c646aa82f30bf223f22a5c03f1abe01046c88b850a9604dc2a38433022a00849a0862d0825259e9a08110928f115425b454b807e357c0208d91170a259c2a5854d0e564d040e3894703f601bc0884947808236446cf8b850a9a4d046cc803f1abe103431493cf243236844a3876723e635ba4a3c9af0b6e251a4b3c03f1abe01046c889670c5a2e149ead3410231259e6cc803f1abe01046c890911b1a4f5482a8f111aaa184c6d085f912aa259c2af8982a7ab3c449ea81350f114f5608a8f11003e1e249e9c21b03f54f46070813102294f3e314862d0f014f360f183190446))) (q (q (ReplayFast.packedGroup 6 0x3bfaa67c17102e63bf26a5cd4b1c96067c7924e6b9a7e39d468bc18d1a2d34fe0c481851ae5345668a8ef51c7a067c69f4d15a99e39ac0c68d14aaa7325c0b895519b4a37640cf8cfe992f32fc638819f192d553e09d92feaa9b08ec170837f06e5435635e90d4aa9740bc8598372aa932d44aa3cb3d0c7a2d1aaa2c6491695550e3908594aa831d6c2a9553f80fa025aa9ed36b00f609b2a9dc8990dd154e63dc8876aa6f10e41f655358cae54ce3ac863087970f2c1f4484580ae211426955318e8e157c3b6552f8092102c012552d80e6160aa95c6970b2954a631d8b4eaa4f0a8414f86df2399549609b81149677190c59d552384d6511414f552184d6511494d551fa7921a5c1e9551da8a6409c21a9514a5d34ba43b442a9854243cc154551ba0ca54668478558aa2f0fa4a8ad3c70cf6409a1bad02f21660dd2a89c8890c3d4abe324872f0d4a4d4c40f82ab11964abc1335511859a543e35786feaa1b08bc16d81eb064e09fca85c7e710014d8e38b9362a44b08e49125509a3be02b40418372aa0f4e6c08b81310625541622786ad21f5540e34290a0a16f1ca417290b70b29540622a90faa9ff116c01254fd8a1611642c650a7889e429a826c4e92099505e9a9881f055a0abc46594170fce00fc01d8286a9f7405c1b05417903e232c43e935b119221a49a986490e8653d43b4812f282e202483754f98da212daa7bc6af0476099aa7ac64929e74b9c40f516583d64594a6d53538d761a9440f864926a553c63ab879ea9df18f48b654ed846e53ae35786a0a9d310d420754e78e6e1924a6b50cb8d5e1154865547f8d9216dc04f947f0f35539628291b0a9c71a3438b879ea9c3006c11c936aa9bf1924a6e54138d4a18eca0994daa9bb0e4ca6b92db103d44ae276912aa9b718ec8b654d985b20de491e4afb8c922beaa6bc3310e921daa345c6cb0d1552fe11394bea86717b4a19534d8cde4d32976c5f125d950b620d942ca8071a3ca01400180820002916c5a7245949ce3aa9272a4ff1e3493f43d180920f42849c74f2125535603492fe821f018c08747098d061c2295fc755257d474603891d0a0b31a3c82c54d18daa53429d7c6bb275d446e022911a812302ec0485429885e50a2a3dc45928f54b6610192d8a2a704e48a9533782464cda995c44126554c561149314a4f70df493d51eb8e8a47aa92bc5ad24ad5176111945c88eb10fc23a54a1886a5282a1fc141287d50ae110942aa5fb08a497e54278876509aa2dc21d28b550d62ee9434a7b71a3c9ed535b8d4a4d6a61fc68f187d22fe36188bea4ef16dc93b48b58e9622d2451c74b114522563c78894910700cc44154bd818a52f2a69c13925fd000e01d8002809710bc0255401818a50029c4c43927b948de39f9236894710c4251507f838241fa83ec42f20f9424e1c49389212553463ae93c8a99f06140c48d6aa93f0b94a4f54cd857a4a7286fc39b21bd532e04f86cb072e16dc3cd88cb0fce20fc1438689094153262208586a98f29a454d838513f144461129110a98b1b64319430982760c22a61c42901861ea2a60c43d0b0552fe887867aa8bb10eca2e430986120c1aa5ec07925ea52ee36f80a4a9731b7c8fb454b8a5e1704a5c854b0ad152e6297849107f552de3b08634a96b1a4425b54b3825e44daa58c6af0df952be06491f6a95b1a6434f84baa957034423d92faa9531a3434c8266a94f1d6c2ac5041844e4102a52c089010e1a82a51c0d509f5528631084a70821519e0689466a93f0b8c012530383824c0aa4ec6ad0d41526e9f882f8a91b19d4a43c14b0049446e099911aa90b0a340648084a8ef111423354738e361c843c248ad8aa21d6c456854ea64317cc2f887250e3e153c97cc4310821387636e879d0e3e1a82153c06d26410a7e1538699053d365e11b82b90c5609aa242cd97090a2bda70ac8c7202e494a66ec44f0b2112166cb8597290e16343908505162612142da85b3166e421456c44859b2e521ca42859728ee163438d87290e4225ec2cf8ab10a16121409f8cdd0a0a523458990d11c3a36cc28b855f0a66383c5998e1525f251ca66ec1730a3203e450f8313062a0e9c1bd825d0f422a4466e838f166d526604f8d00a92f0ae41dc549585c20dec81154938d6a122aa48c65d0f11523e35a8482a04316d48104485a1a249240dd942301aa1212a46c133022a522e286858c890b1214918d2310911522624284890d62012aa43c59f089e2ac2a42c1410376033406a85970b3e51e45584d978b36365aa3fd47f034d520e0999192a903031c8e65021a5524084a3fc7d7119951f638b8723062551de09c80ff25fe039c2c94d978b2e1674554844f1b2e51f4a3b8b10a8fb0e0c1cd839d14aa2a144ee878f02920b6c44a88110ffe163490c8505160e4a3c579547b803a0084285814f0b2551de6cb83a70b3a2aa422785970b5e51dc0dd80d5019a51e635a8488a8ef04e48dacfa502ea3892885c4c72215365e2ce8aa9089e165c6cb858ca217027c6ca4d978b3a2aa422785970e42141457992cd236a2c448858acb0b5216449429049161a477c4ee8561013e365a8dac50515e616a4285850d0e421c6c2ce8aa9089e257c4ad859728ee16440a6802527960ec43c291b4a8ef141457985a90e4a1c8438d9347150a05241c78ecf0a1a053c03d947599be) (ReplayFast.packedGroup 6 0x4c64245843709f10aa694387eb0e4648a481593cb2c7e1e94b0b897b12ee287c56c90b501f20aa48ef949913c50aa63f587230f4a4f0c393922904761b7415c82a9213a4a6c18c933f04c952661c89498a6c30b849b05647911255fab22c40707a559063b093c8ac7f4a1c1be963f166e4a1cb228103072a590450f564585d2052c1b75643827e06eab20c0f91c1558fe9149286ab930e4cae4556b8abe1cc4ab5563d8572586aa9cd5392ad94a262829288ac770de4384c33107120b6c3a1878f27021c2428955e582922252809d2372ab2206c0f09013003a01ac11395e4ac7308bc0a48360ac6f08bc3649635829213dab19d601103d58c631c913aac5f23243cd562d803e053ab15c13729914afe2da92beac2b1414b0a900ea50f4a1c548838714bd588e2f6962aa1c3135c8705513aa26215aaf9c5050b2a588c83d5287a50e4e84af95287abe6297c9438a90aa435114134528785b61cc459b9521165a42f4463901702920d6c1bb9286aa4330ec16d87492a422cc440f86bb118e580480b8b292c5a3eec2d1844f0d620524b0f88950db2278ab16c48502923c140b7835aac57190cad4562996622cb44f196278c86589644a912322d9588e22785a2aa43297c16d961d0b46407c56c86c72142231c80b86af059a052444a835b13c60ddca90561f8d420524b0f561d8d9a17c4833822b029213dc36393ab15b1479e89d829f043a479aa4bc43f09e54a1e61d8a5f0e922cb485e88cb119222243ff8869250e2cc4321957722da0cb4a4b89e2a50f2cb452f82cd07725874196928713c5588622a94ecac3f08ac27b561d8da653b411b931120aa0a82b0dc23726b95866341879aabe71d94589857d2be5562e39886492b15145628a93858c924e149ad5617a7e6040c174836ea3b31cc48ec56158ec210349c89613a62615623f2c7e5050d55fe0f5957ea1bb1d0c86e5611859a45d2ad4c73109fe56a2b07c5f10ce631aaac8c4ff2b21583603d9454aad71ee442388b12ad5582e1cb90a097431b1c0a4838f0b6e2e843cd5609858a436ab03c74722314bce1c686c9045e4bcab02d4a5029d580e0a4838f1742428288cc73109fe157c3dc9118ac0319242f587430f1a1cc446588c910fa21a4ac588a6abff1aa494b9167039618e4a5486faabfb1a5c84547af8d9611143d755fb859a0ef2afcc6b30631568680f95a10b4557de39885670eda04ac09081a4abeb1a6413555f38abe3eda19cc7310ace0ce43b654ffa9fa53fc2c653ad8d8e4eb2af8c63d116957be357826aaadf17b4ab7461f8d82187aaf6c44f2115483e3a3855f09fe21544348539241e416aaf5c2650d66078aaf4c0c7014d579e5588ad909862cc2af2c09704c921ce4648872abc7422c34b90d6abc31aa4ae855df8d2e4032aeec75f0e55576e59b85b715b10c06180872aabb3167c55855d78b46407aaeac03500660c5aae9c6dd25ed4e5e0839396aba30cb41ed87311042212c94b916703961d9c18780f50a51573e20687610dae4f2216fc81f22de55b216ec2df05ba1e9c3ed81cea6e74dcc1f884370df157367118ff90a363f52ae5c1eb0c3d57063c695c0ab931b248504c5d8b6a3172ae3c64926b6145c3b455c581f2027c67f55c38da641a29c0c811270157063848715114e205c9c0c8c927011c263438708ab7f35dc0c68f00ab7b3e7c7c9851b1c0d53b636994ecab7710d42a855b98e361562adbc14d029642b2ab8d4a52ae156d67938e2302ca33d277eca1f1dfa297a9f8d3f129b156ce0a492d6ab633e946bb819f1ced568626b95a0ab5f14340a755ad886e0fc2651c171194556aea9793c890e321c42ea5523a9921104a9155a98e8e4b9482d547788720fc2448c89128ed21c643d8870ab4f00dc01a8614ab4b1d7c2a7527189fe49c29bbd16707b64ddaac8c55f2ad7416c94ad5910a3d1f360f087cd2ad64a52ad1c6551035568622586d10d5a12c48c0804b090e024c04a80a489c71224271848aab3f1a6c39550b785c642daaced49f0e55566e2b8875b25d5566603884f4a6a31c6c9a84e8d8c763a32acbc3db28ed565607c890eab271b7c25b55918c720f54813558f8e3a1c8c3c3558d8322366aac5c7690a224d6aac4c047009218daac3c69f04d1144e3a482d70a25561639f922aab0702644a35581838207e2abfc6b90c861d1430e557d8ebe4e52abdc147035155e6015802f0a4d55de32187450ed54fbe03493ee81cb0394081557588aa16428a8c02100464542ab9c4c328ed55c6983814eaa771cd4353953b22cd55a622795689127147c4278892aadf1b0c3d7505b8e62416aa98c7312a6146ae36f91aaaadb0f6c9ad460f8f9a0f54307556b87aa03d4293556989aa4ba636f84b08c1f1cc430783150c7203d4974505b8e8e416aab3c0712a4701bc33e52e9a5d2149244cc6bd0c921a941ed84c326b62264373536b83c2556400e936aaa4308dca91952120fe099aab2c6431671558e36a875d0c61144e3988512aac310e41f4555f8d221a7c136555d806a00c4132555b803a00840a752718e8e49c2271c4e307d9556691b881b08760fa2aabc6a70d4a2ada94ac73f25294a9e3a48a6ea0cf1ab48334efd8e924a9a701c761227d335e7018cd702ca3bf2aaac55f1645390e67f819f1b4935166a2819f1c853526724819f1a9138fe6a08e3f033e)) (q (ReplayFast.packedGroup 6 0x232431c88a7103613fc58c51b9857246e49c794e707820d144c454e7836e2622a4dc70128ae17a295fc6ad2c112efe3c687490e6213fc95f85b50216214c5df88a4a71f0e2416d878d0e921cc458e85b509fe4afc42988552c314df62f194c10bc946e61c482db2c66586c4bd8b189be7092412b86a083d3459c9ac876e800f1f3400381e9237237ca986c45b012d47e60af8cc0a3730b3449b4df3800e1d243c8809b065a0e2416d83a11f7a0ef40dc89370d5e45640558d851be61ffc46495c92142435636389d89be7067c1944937ac6e27e233fc3a1077907a63e682b9000e53941c482db0e92586c49b832d068a262455e8b3d07b619fc31c863d168e58540f48ae328a616dc7ec4937ac360f040db8989126e052440888c92a060d824c4c2372aba1abc36996092276099c8cc91b8926f2af459e859f02921aa41ed95d11f063afcaad83ee8d0f37cc3b546518c721c02003d4e50a0a0e2416d87910e621aecb19881f11962324463887b0ffe21a480b800723f20cb404d82ab0ca224dc49a8ab713a6475c44a8147216d194635390d50dd218e4321881b16724ab456e409b87420ee2003c2b90712207c46488690ffe232c43d82db2c661aeca7285050a561e343a4873123f20cd4199961b2aae26144c4814909ee1a1c11a8233114e140c28080070f4e20b495886430ca20ff404d8974a5631ba437394c30ed147e637187490eca0ca43b69577020e156c2a9876120262ce28dcc22322550a3e1e0828f077541ae27387009fd30b341e04efd8bda4c348b64df38c7244ac3804653858a0e8204dc5b70ca2194c1c4881f119a1f5c4648869119620fc35d82db0f1a1d2439884f72bee1a1c34482350466229c25085030a02026c8354bd3ac762872449c5eb07b6224a5dcd4d91425297e2cb901f0b3e2a924f1c6c91fd125ee1ca963e90e71ac42268873004925e611d938e92ef21a43ff87f70e921cc419882d701f2539ca6b95770eda0ca417d86390ab6041c0e585530aa21c5c3b094530c262ce24bacb392c2a2b72460c7610aa51fee358873f0ff521ce1f284828ff71cc4ac847cd83a2297a388c3312561191eaef90d68c8b1cc42f5953889930cc407c83791be50c6e3af850521ae4de490c86972a3a403416ad6132af90aa6310855883a30744154831b05a912fe3fd832685ab1d2415483830e621d9416a839d09922a443c784bf2be648640a39628897f15f44f184bf1625132615482d5073a0e0c3b286cf21ae15f44f18a910f1e2c4c2af8c61223112fe0a484ff0abe042c88c8bb917a50ce619880f906f2526ca6c431b87362cda16ac1d1166d0a162f8928883d31b649be41d18f221e343a482a907061cc414284bf073225e44ba8b3113c621cc35d881f1196232441f88890fee1ffc43485052afe2cb42f887612c2a2b64aed809f06362ca416a9585143e0cc4a6e80f906720c9c31c86510ca60bec0f281e90c6a07441f987dd093e13243d842d58be21c4c38882d51dfa1cfc944431b85520e0c40f88cd0fae232443488cb10fa1e343a4873129ea5804ac5831b2af65942262d54d03c21cfc9b044bf8f220a143c6874905520e0c3988a912cae2cc416d8a1f103e5804b2588c9165221a41c081e1103618e4a798769065a156c8eb830f26c61ca45fc8552850b0aa446083990c8a168caec86e30f221d241c1897912ea2ac44f188730d92572446588c910fa1f9c41f88890ffe407c56c95db013e1114250849d07e612fc262897716521aac3e6897b165a07ac8b68327050a191c19a82b492f71b343b086550c5d1f36425878d0e621c4c38882d51dfa0dec3e649778e6253bc8b38b2d0c721b349be48c18c8a595c50f8a9105b62ac42d195d90f221d24154838328f621cc0a4964d203e232c4638ad910fa20d480b844517420d841bb822b0d5e55648dc8b288c8b587415491f907321ab437187910e920e0c4bc897512f6278c4398b290d925724a8085ef119623243f3883f111221a4b2f8b2d03d645b431c86450c8e25dc3688ad9013e230414286891036127450f80c306720ad24bbc97712f6419ca82822b201e230456c565f8bde1b349d587610caa419c56c913f04560794460565d8be21b34853550192ee576caf986d12a01587615491f907325872b0fc5f10d9a419ab0ec6ad0e92278cae4844f11962224a778b2d0be21b3483951f9855247e41d2917506ee1d245488ad905b62e828fcd1f90f220e8415451f9a3f21b4c356844f152221cc594961d0bde2cb4360961ea3f31e4415491f90741596e198965981f20de417c5119845e0b6c3a4873109fe229c408889506b2058c0ad9118a3f347e4b2bd63b152147e650f965523f257cc43951f9889e1b4c35682a907061cc443981470f221d24b2b8a91165a5934360863d09ee587c340872723f1595e2f89289294a0b940a756558e32570ab29d4ef10ea4762b28c5eb2a9a3bf2ae3c7312b8d550e22a95432109593e0758118ac931abc37d56199192586445253858e620f6c9c2487396260aa41c188732c91593659b90bd0f2e2cb4b0a95daac971d942be82a907061cc459b8b311626207c27f855f119231844535649a57e2c4ab1fd2bf10e716d442a887297730b6c0a390c7112a2ee481f56178e7e55aa943c6cd241d0aa652f928706fa0aa2a4cc68d2931440636e9100a933) (q (ReplayFast.packedGroup 6 0x334196828ea703551c9579564a0d317c436c9068a043001c31c82f703de573c324864309962ce49c092ad20422c629c0c59d0b762b7427885ab2701573e003863905ee07bc59e863d168e573c9568b1d204306bc0a49020ab9f16742dd8ae309e216ac2609381a0663e6c0b585d0a1f3511436986fd0546034482a80970be201f217bc2f721f2232443480070e924b749c0881b0c72445e8c89116a703001c3a482db137e286436492f313c6058c0aa81472b9e21aa8d5c4c7157943e600383890e92207c85091072b9227e45e991830b4e195495689e085ef07bcb1e82370d6617bc00383890e9246ac17b8a130d8e16ac85088cb119a21ec3d590f92b8641a451a86d9098e28bc32186e70d0258d287cca110b3a130487c42f78d6608dc0f782b904ce072c1c4874905b60cc439993810fee0de417b538186f24e02ae7c5ab0b4e284c8078a1cab170ae411b800703de0e245138a1105f228d435786d304ce09ac0e58319054616bc97a91072356232c2f8887d145e18f4a795577859a1ad411b826703ba4db635a82cd202b4054135535b90d255da3d6c6d10f59171e40f88c910d242a42e3938c867300fc01e832a866b206c9b6935c800f0ce40f78353000e07bcac58a19066a1cbc580963d222f58dc4ee495d83c21acc9dc936b29c21a7c11e8674866b562c50c895912ba0e2440f88c7202e232443488cb10fa07bc3a482db2c6e277411b82b926ba2c040a493530d4a53d432490a926b64e341b08335066617f406184250466445aac5c389103e231c80b94d8a02b1b4c89d9609087e034433c85f120291a1e1968343068a1a1aa9cc5eb0d5255ea328c6cd2a210ce6ac581ef06a6001c57b833907121d2458595cf0d6e1b3436990a1119622245548b0713ba0b34273865122d90ce622e81ef0e920b6c58586ab0bde0ce495f94ed03c22774a9c8a18ab17562c0f78353000e2c0458595db2b9e2bdaaedc3890e921adc36686d32142232c44495d9960e53bc4ee55cf9552139ca88558b83de0d4c003958aab83110c2c65591859a1abc8ac558b96022bdc39781ef07121d2435485eb08ba2c2c16686af257e45640e58acb0d8e111485088cb10fa55ec2fe963113b9561634b848aaaf71e3c364822f111d55de2b195d10ed94b7646390170712536240cd2dd2b9d0f1e1c4881f119621f4464874905b61e3c2f5872f26a653d4854935b114e030c19a8333099e0f1c40c553986f24bcaa81c1af099616742e8538d8e5e4e32a80c4dd0bce0f048ac87010d225402a73d4e70781540690f932b84524caaa79c72f0d5217f2a6bd45d09050ce635782cd0d3e1a5c22d833904d54e3e35792bf859a0994a5492bea5e308dc13352bf84ce4bc4a88452d898214b20f7c37703de0e242d79107118e405c0a492528a5b16742969032a1c30fcc451486589ce4afa3f1c6d305450ce6a8884ef012d07be1c0833914321ccc0f7452d82a6174217cc4cb215107be1bb874907120b6cae0938110d21ffc3fb92f306720cc4a6b82f905ee1db4194832704120474216852d037e15a443287e303de1b04b01501580fa329a384c5ab202911a6206855886730e0419c874906ee0b6c384846914690ce61c08338a1ab1b448704d978b5e441a19cc33903a21d24398856306ee0e2416d938110d21da431c90d509931abc89d4339867213222d8c6c70b621e6a264c3770e120e04264433987020ce4398837707120b6c1668d9707121d2416d938f27e34fc48f4538f9742284a8f4c73105b6596a86ac74905b64bcc38489be9b2f1b446cb507588aa137480794af29f1365ea72848f08aa137480791592c2a1c0425881470d5618e41f9835b102621f444488a31576459c4ba4bd38d92435219cc37707121d2416d838108d21cc416d8339146911a635d960287c3381c6ee815502d6371497d8c94800f001c1f0846892ef08dc15144c992f62872234c97b17a50f8600387cd07c20b3423493f7076a132451a81490d760ae427b822f137d11a6a72850507121d9423493cd044a0ea45df835100e215cc09a85e70aa6154427a8761117a12a497d8d9712ed11a63c883bb05720e821f0c0070f9a1d941f081b708d241d41a882290e02176c84591b98d221a5c37d507588d206dc3c88bb99312026a234d3f7036e539428283890eca11a41d58351044208a410d8bb912ee1d84a54863097730a7ca22826488d353943c8809b099205241c482db142228d4353859f0d7658cc40f823709ee289c46588c70d1217bc3598835202e46ac1358bb9011a11a21f0c7cd000e0f8261cc379137d25de196924b12ee2d1c51a89f9249a03e40f58de887c30ef41e0879107420f844c4813518710f863b283c129ca0f841a88221043608dc13294a9288a0a8a1f0c765177e539428280710ae604d42a885e70aa6514c83a84f50e2e1d8480784a923d24bec11b826507c20a8a4bbc7490e62207ca7988c90c8625dc5174c398a0a01c42b985510bce154c26e8761117a556c2084bbf80d601a41a840078f9a001c5df91b90f220e8461c82cd271d30e61c482db0f1a1d24398881f1872232446388a7202e13fcaf289e0a9cf1c04a2b85e6977f1f343c891b901360d14196838905b61d241d08117077a06aca73938f177e27840a486af28fe456456a54e787120b6c3c687490e6258cc40f94f31872) (ReplayFast.packedGroup 6 0x175600382f70f1e219450083850b42319488c45038abe0c6a1f5c5a924e50bde0f3800707d60bda19ac15919e10bde17b833503a2158c3b281e70afa318217bc33503a2158c39880070e920b6c3c788a511661db41988b5314760f1c5a282f70d62140639f84698ac61cc44528468866b079c003833507d713fc5914335866a079c0038b230abe0fac2f68c6516a62b145a78c610bae315c2618ae908aa1b5c4a384b1288a514c5b9846118810fae3c782db0e92001c0f383351646157c39888a52b5222cc1f5953106620bde5a282f714750cd62d08c650636157c39880070e920b6c3c788a50f7222cc423953106622d4c51d83c70ff62d1218dc1e7000e2c8a141c38706c1079e19a81e70b2e578a0f3c33526f20cd490c83350ebe4124282874903ce0744af98563028e0c6c14186b90c86464445c88890c360fcc16a42838ac60cd43af90490e9227d41c286bf112a06bc4098811102a1f9c43487ab2322175425e84c70dca2b8414186db2b050c6e16d835313f2531c5a3822f03d6225436281af1026204440a87e70ffe1eac143832b033e173a0f3c3350ebe41243ce94e527421a3434b8383201a051c28081e70636589c9f889be86374fc451741e7866a1d7c82494e50f3a1a3428091bf0d2e40348ef800306a6556c0a393a107061cc43a487650a06190c18d95570ce60fbc7ed802f03ce1da480a96471171140e3b28abb15c2226459c838121f114069d083830eca2af44fc8b472ca64fc459e831b1469079e32186b90bda0cd43af85050e621d2416d878f0ab6159cabe855307e6041c30d88851116426c80b88a51006226c1b085030a020cac37386e9046a08cc3d381e729850c6e39f831aa02b27e44f6938513a50cd619a800714760de48f491050fe50cd600383350e621d9416d86af059a0e048508b4521924afc56281dd2bfe21dc406838702920d8444a822b202a2802864c3352142001c3b2835329ca07441c395f3222e568450083a123be2ba42d690c8a22f0e04abb50a1859a0e0491b81e126ba52a444f823d28ce5442810c6550c21365e28b8e108c8b18f48ec935923210cd600383350b3e166c6cb8ac4866b001c5a990210c8a07442b187f50e9228ec0d78335169e585457484c70baa21bc43491910c72206a19ac149070e158c3fa800714761d2416d86b90c86464445c88b310f6405c5e9836106ee08ac3408334a043001c32281d10eca158c3a49107168a428481096150ce542863b28b45035e19247958ffd20021dae86894628c8b1414003835329ca441c88b86450bde1dacb0a89b3136e2ba48a7838727e2130c51d873f21424a2417290b7029e53fc04085d90bae3c7c7f9818d1b29453e3b085050a9e102c003838727e2556451d476b8c8a53943b28007070e4fc43b58a3aa027141422a901f2722175c90f476b8702404a322d107222e001c3a48b45270a159c3538731000e1d2416d878f0c9255b432289b5136221dc410887d0a0614041c38149101a226c45c83610ed61a1411a823306661e9c9585117a9ca001c5625107800e2d4a882c80d17a543e69b5955903c258f480994e10d32102cb204891888a2242850c73f05c64a22810c5630d4a19249c6902115d1418e35290338c924e34810d37f0d793bf603484f485ef1acc398838105ed365ea7287cc90331ae4321881897a70b6c1c3923c8feb1cc43a4833123d21fd43b646bd8d7a131c3734abf870a27023f2c1eb0fca53ba3f4d1050fd114563988515078d278e3a486432afe47fc8c849678ebe1cac2ac9065026e259a49bc1e5065520669ce91908e5f190c77e45a78eda0cc451d452d85b6453a234c7b91166211c94a919087d71cc43248893157d0f1e2f592e527190ce6117835885f31d8423442f78eca078440d923726d6404ca70863928a61a6411b876b27920cb49b1428f87920faa0f7c6bb0dcd001e147800707121d240f7881f2142441cae486b717a6460c2d389f908aa17c44f086af103107be14780070e92232443491170f1e0b6c46483c70e5e1d242f588a709fa07bc22788c7202e0a3c31e864905ee0be4193c1470b290be61c482db13c60d844fa822b2c3d0bde147893683df232443488cb051e001c2dd874905b61e3c2d183c70bd61cbc45384fd03de57048c889dd2a722aa20f7c28f03de58dc4e941ef800e0bdc14783270c720b6c17c86af059a231c80b81ef07120ce422a86d1296213842ca814725f60d84115826a86730b6c1c486a90672232c4ec89e32a72051c2218594867316ac2ce88cb106a40cc26088cd0f56231c80b852d0ba205ac1ad42f9878e0b6c3a4838911921ffc19c828f05f224da1e3c28f05ee0c9eb1b89ec85f3001c1c482db05f258cc49983c6851f001c6cb81ef057208dc17b800707121d243b288c925ba21a414786b520d2099c19381dd2042464458092af26da2c2a810c2370d6a41a43b2957727010c9e5138a19145e18f48c8428f919221a4465887b25ba0bdc00381ef0e92562c14786a30d5e0c9c35d90210dce46442658aa8a04323343d588cb106a0bdc3249021156d0c9e585859b157a2cf4398935a851f4b7417b958b119221a43ff88cb10fa0ae411b800703de0e243a482db04ce48940e5828f23222c04a798aa8851f0ae411b826b288a099c3a4863921f24e042f886d920c601f40f28097064e))))) (q (q (q (ReplayFast.packedGroup 6 0x319636b939e98c30dac87d953d03ae42d2620c5a12a0a40925d2c041007e183a55bc02b005e14a2203c4070ab1298e2e785cd0256030419d498b87364aec90e497586f60dba420c39b06f6491a1cfc73f0e7a2d0458088410f9a25d45a2871714c6451c59e839f221227b44c58b38873f1b743cf839f17492a5ea8285a294c70e6c5d2498b93c6298a4bac73f0e7a2d0458088410f9a25d44f686c9035e16bc2cd886a92eb1cfc39e8b411602298c0e8925f152d210639f873d16822c045d2873f0e7a2d046208b450e86262c4c38b010e3a1c6c38c91b1156e0dec92f954b14c627b40a3839512ea2b74a84947f013e16dc22281ab1ae621040b384c31a122cf4aa78fe892eb298c1ca848f21962cf440f963f11962c64444957f12e9315e26e8645295e5404a734c418e7e31049198a9698831cfc580873d168207445314ba594c6074454b4b099196232443e886917492c0e16d8a6c95ff1d0c97390dc95fb2bf4584863d16052bee57d8afe984f2c2c586864916012f56321863b16812f0e038806f0cee1e225d2c7432b8d2dce36d84b0967f1c848424b1b8102472a517c4b1144f10cc2094a218b524ae2507c081029d257616695ee916710fca2648939b3e0614750489185ae1ce4452488b889e4032442c6ad14e9211e41f84a0907b045c088875b268120667b98df10a363dba407d1eb0c7a484a3fdc13901f9152e20f854a8feb090491747b98ac216942e690070ed11cc63698237057a5484151427f8d5a09fa397c5ef2c1d1c5639a92968e1f0594a67464589ba53e2087c05b021d16c63a685b08c3f1cd495b460f8e96187a2eac73522cd169e22093148387070ca15422d8d7e08b20edc34303b5145631c863d0c5e2d3a289c2b925e1143e035867c8a0718f459f450189862242271d17d1e4a37640b98cbe88d31a5c2c643eb8e2e43621e3c43d09e50bde0d781490b5a2254407904684ff139c37f41e78dae251a0edc223061d07463a482db0f1e079c0ed827f03a20bdc1e383310b3e28421e3c55f09fe1cc43b283ea85ef07440ed81e70b3e2aba0e8c2f703a2166c0ed42f784fe079c39887490eca0b6c3c783c709fe157c17b833107d754c445988a5184e31840a1952d06a10bde1e382f704fe1e3c8d89219238e1c843d08a2f137e0e0c2f69118878f09fc0ed81e70e621d2450e833106f203e43fa93b90a1e4fcc5d282db0f1e1c543fc92c086371c6c8d842f78636157c13f80070fea28ea13fc1db03ce001c3c7827f05ee167c90c91c7155e2aec4e985ed0a050bde2cf8ac484ff076c13f859b03a109fe22782f703b6165c0f387310e920d4c9dc947b243246c427e87210a1a43643ce868d0dba053c03d84e3078e157c13f43c78e920b6c3c78b1b13c21cbc58e42f783b6001c2cd87cd03ce2c8c2af84ff0e924ee40a382f7168a09fe1c086b123621ca49dc81e104fd0bde0f380071646157c27f81db0e621d2416d878f0bd614544538b531022219444a8a0084ff1cfc307954f062d077e0388efc83b7077c0e885630eca079c2be81db09fe0bdc631827f2432471c1e38b1b13c22c740f586cf20ce3d7c0e281fe878f48648e38b1b13c6278213fc1db09fe079c3a4876503be15f40e882f7155e09fc36785630e9248648e3879d1636278438b864503d62c647af86ab217607f213fcaaf0ac61d942be8b1d09961a9c7f6881909e22c6c3ae908483bf076c27f870f05ee079c3c781df143a0cc41bc91c70a262784408852c84931c5c3ce41df83ce0bdc0ed84ff09fa48648e391b1163627845578385045e594c0f586c51632077c40987e7111209fcabf916d05562c7431c86cf2891077e4b6896f112a14b40a3837712b9076e0ed82f703ce077c2af8c610292042c5ea94251785077e2f692191635076e0f387310e921d9416d878f114a214c0ef81d10afa158c0ed83eb078d076e16d87310f1e1d240ef81d1114a079c42982f707d61cc43c787b9108e158c28f88a51166464431c87650afa076c58e86cf0a02318c7fc8b190b4617e483386ad1e7a092437d41db8f1e158c1c081da83bf0b6c398878f0e92229445988a7107a0bdc2ea95a92a6218e419881df08d2289c90c8a2f0c8628d436786ab22924e9489d86f9142628444df84bd088a027c1fc86c30935140e1c2911888d318e42af87310bee224c31e92190a06169c50741df85b61e3c3a485d52b520bdc3fd81df08d21e3c1c39119238e27b20efc78f05b60bdc2ea95a90c72206c2af874905b61e3c90c81de8ff718e42af87310bee224c31e92191576169c0ef47a7843e0f022eac2f70e62079c3c7874905b6229c4088149112a471c4f045a78d9e4e92280c6ab0a0111a63559616878f1d2416d878f143a0cc43b688b318c222920efc7312a8e588c1e38b3883b71cc41e38b190e7e22943dc84691166211c346876d0ed2148c19686390c8603d41878b1b03be076c3ae8631209207da281ca21078e28aa17bc2f709fe0c6a17bc5030baa0bdc39880070e920b6c3c7831b158a169c3fa88930bda28ec5a295a3169d169e17b80070e621d243c7855f05b617545628893168a1aac452956b11661cfc2d345d58636140c17b81e7000e1d243b282db0fea28ec2ea81d10afa318435687310f1e229cad4886f0c721e9c9bd8b4f0c7a585c5a247a7897a135c2e685a515d1) (ReplayFast.packedGroup 6 0x21a43a191910c9e193439685630eda212c176859b156e246c531464181be1d0c3cb838f147913362d0848285ff1cfc39e871b0e321c5c35782cd2aba0f0417f8343068a1334a54912b09da1becac48678893b21f41fbc6af059a0e04aff4327819e4bea0d6c3db1a35037e06f873d035a0fac5aa41ad8e7a0fdc4fe81ad072629b2107c74f0f3506b61cf873d064e083c54f83f7035a037c38c849d163e2b0435489fd0f1a17ac325887711861ebc3208ae48c972b0435489fd0d921e3458685eb0baa18e48658ae5088a1a2c2db888f03ca232c70188af1695127639e839f064e2b043548b0d07b60fdc4fe86c9035a1e3406f85eb0e5a1c6c3a685b5254a232c464887d111e212c2ea8443088a18e4572849d166613743228595295e1c0224ec59909390c9e39e820f153e037c38c90cb0e7a2b941078a9f07ee27f40d680df0e360c9c58f873d29ca2ccc44a81af0e7a0fdc4fe820f153e51fc0a3954c864f2b94227852b0e9a16c446587e724ba0aac325832728fd192e0d581af1666139c2d0837b29360f02107c73d07ee27f43c68b0d073e17ac396820f163e1d3427f85b5254a232458188a6841f1cf439f80df035a0fdc10789fd029253942e88b3315ca16bc0d7947f208e1c34a7d87d28ba35394ad0420f8e7a0fdc4fe8b0d1352269406f839f0e7e0bb43968ac10ba22b9422a820f163e407c80785a309ba19142019013089341d48fb806b088f19e4380420f8f1a17ac3a684ff0b6a4a9446588c910fa54e4453861f0baa1124223820f05b9127627f849c8c834a8485e85b50b5e2d2c58f90131665174622285b72a72232c95044cd8d5e52a437f43f781be595439e839f035a2b041fb8ae501be1c64b10449d8aba147a1fbc6a90f1a17ac1fb446d8f1a1b1c222888f1026232c951835887ef1b1c222888f119640520d6c73d07ee2a7c1bd80df059a1cf41fb8a9f0e3a08ac1b9836d0706051c536874f0d022c344d489a5134e26ac06f86e3073e1cb438c86af219653dc135922515ca072c97a90b524ee53b483988cb13fa4c0c366887d28fe027c5a586030bfa06b40f583d90c822bbc6ab43f78d0a1a0439e8b0d01be0e7c38c822f13fa570ca7682bd158229b43a7838907024c440e5871526ae21da139c71b0e2e54642a7422daa2614fa06fc73d01be2c320d2c4cd08da02ec37640df81be127439e8b51034a2ccc11685b715c908b639e871b23622b041cf822d119621f42ea904b04e508b68d88ac1045a09ce2da8b1e845b115435d86a52096404c2ea953b169621dc410874b217a214444d90b111461b9c13a83f3097a4ba44fe41a58b5e127206fc73d01be2ccc864849d073e069454f925f14da27f495483951196233444487ab29b62d2c2cd81af245a174458f84c72c2a2b920d2c73d01be2ccc24e90c90d760e7c0d28ac1099616643c98ae5071e1e6446588cd10fa1eac2ea85cd2096157458f41a58e7a037c599849d2192113c39e859b045a1aec38d8595028e0692116c38914d906963cc88cd0f561f5c39e871b0e2e06bc91681a50b9e4e5c58f40df893a4324525839f0e7a1c6c41d8597214a2d2c87a8b1f0e9a42ac27f88c910aa167c5609025220a051c39e90ab1192215427f874d01be145c87c853a81bf0fdc1f990ab119a1f5c46488551096232c43d883f0fce21f4396839f0bd61d343c684ff114e1cf44d489a50d761a9438b85fb0c72192c317863514ca1b640f285250a7627f406f811d072e027c1168273050d43d639e883b29ca167c56050a58c7643d4465887d1112175445f8ac129ca2c7a41dc49d2192292c1cf873d0f262b04a728b1f2156232c44490a510762d2a852c49d2192292c39e839f0f262b04a728b1f215623343eb88c910aa232c43d84ff0e9a1c6c2d09025028e113c35d86a50e2e42941ea911707e643e429d8a650c721b9c25e948ea22f127485588c910aa1d3439e9104a14b127485588cd0fae232442a884b119621f427f874d073e4324352873d0e5a1c5c28f85fb0c72429453251058a7e43e60858a6c94cb1d3431786350db207944fe94cb072e027c29981a88f271aec35283db2ae620bc46188950f25292e35d839f0e7e1cf438d87171496232c43e8a6523622b041ed85d50c7218ec5a586d70c5e012c7ec4a658e7a2b92525c73d0f261d3c3a68a4b0e7a29948098a5894cb43d439e8a64a1931cf45a850a5a14a29b2825c6390c764ab45a55015a4ee29b244ac74f14d9216635d8798907718ec45f449d893a40541cf85eb0e7a1cb438d8717161a2d448d88b33112a1e9457285ad1076497cae98a9f163e13fc2ae8a6d0f1e0b6c085875510b120ee39e87170e3a27f441d8a9f06f6491241dc73d0e2e1e94572871b107629b244ac73d0e3646c4599844f161a0e7c1cd839d153e27f4536883b15ca40742cb8595028e06bc44a8813102a22243d594db14422d2cb0a8b1e907746c417b8b329063042c825449da02a1cf438b849d209227f224ec73d16a2405435f873d161a0e7c56083db0d4a42ec57284c3093a20ec418859f2ae5127639e809f088a1c6c38b849d093616cc1f98b1f2b4a15643ce86972626165285dc7172109428606b84f4a1370e0413250158e7a2d52204c4092791315e62b81b923ed401e36990669fd31c5c8244f3d8d92582a77ec435044619f26b9c44f0b29)) (q (ReplayFast.packedGroup 6 0x1c5c99f80810142053c00580e90aa615cc03a82b703ba426a17fc23301be026c2db871905fe53b422a83d685ff08cc1cf846b0d52026c06f85b70e8617ac1fb8a7d13b20bfc221957b11963cf217fc09b0b6e0fdc06f89d90e860bfc40b88cf1e790bfe04d85b707ee08cc53e89d908922b8436680df08ce16bc3e6871b0b1a16540a3822f071e0d741bb82ff0bb65442224c71b0b2a051c2c68597071e09cc235846701be0e7c8ec852710ee1c4c406916287ef09cc06f8467013616bc3e6873f0e7a1c6c22a901b05f2100c26e84490c8909ce119809b01be16d4545800714b508ce04d8467073e11ac1ed86a90e36037c2d787cd236216dc2da87430e7e1cf439687170d020fdc1bd925f20620b7c325823315c2465c4a5894d13b21b3452f954b1e7a052c46482732b5621a4ae8804b27963e0c1d486868d030e5c1ca925f139111ae04d871b01be119c2d787cd236216dc2da873d154a2abc17c8abb08d60e54521464b963a2b8c17c8b4687ef0fdc85e462f8e1a2a622e3c63d11450be69569391202658ac17c446b81be0e7c31e87430e5a1c6c38b846a8b3b18f49c14527873e037c31e84670e5a1c6c38b91d9238621dc2ad885121c2153a250c8c32185119e04d85af0942026c06f839f12b6257c57b89dd14aa001c1c98a8506f6552c0a585b50b6e2bcc565901308ce09ca250c0df24be192a24eca81000e294a235d2e1217a0fcc464854f10d24832233cb0707e618f497043f7a2de47621ebca7d000e29321abc5630f990b7637e8a9a846b001c5214233a036115462b8644813708cc04d80df0b3a171c3e6839f0e5a0b741ab83d724be08d21ebc72d073e037c2e3859d0f9a026c11982dd06ae1d0c86e8797072e497c4fc435795364374324868b2c022bfc46588c90abe1c4c43e884b15164ddca728a7485bb026c1ab82dd255228f216ec5c7073e026c16e8a750e5a127446542dd81be16742e387cd0b420b721abc0df0b3a171c3e6837b0e7e1cf4aa6823b0d5e0bfc16681b929a653dc13581dd00f6025c273827f0e021b3433c945d0882480a11ac0df0b3a171c3e6839f06ae0dec36488c910d2232c41f887d0466037c2ce85c70f9a1d0c1cf872d0e2e08d4ab683d72bc22b8ca98876d088a027c58e855b09420fcc10142358d9221ec43e82350d4a192457f86e90bfa0cb415581cb061e0994aa6823b0c5d0f5e465887d119255b48ec8b4720261b5c9078b1c86af232443488cb10fa27e4324956d20b6274ca7289e085bb026c06f859d0b8e1f343a1839f0e361c5c80e94e514fa2a2c36393ad0abe13fc81b88c9250e2a62119c5c70b3e0e7c06f85c705ba026c2ce87cd046a08cc51e8a7529ca25ec54542dd9612437211aca69157a25eca728b1c8467037c2e3859d0f9a08ecaa685970e7a0dec35782ff059a06e4a7b826b00f6025c273827f0e021a5c36694d684071c6c38b854e81370e3c04d92b501bd026e06f800706ae0e3c0a4809b0b8e0e7c176872d1196232446388cd10fa20d4444884b202e1f5c1ae835b0d021a2411a82330e26080c326864f05ba0f6c2cf861f0a4e55e42358467039e03dc05e81650fba1ec401d81a685bb0e7c06f863d07ed080e06f8007073e0bb439685d50bf617f401783d707ee2e94af8820305b90fde4e48a4320d2299a1abc09b01be1d0c364822f071a1e6c463901702920d720f4c4550c89026e06f859d0b8e1f341ab87090356037c2ce85c70f9a0d5c0f486af22b21cb41cf87430e2a4a94465887d07ee026c2af838f029251fc55294e515a91c560f480df0b8e0d5c2ce87cd000e1c240db837713122722384c37705fd026e04d81e9859a0d5a04dc0df0b3a171c3e68357073e0e3c1bb83530f221cb40f4886504fe1b3438a8709065a026a0f4c0df0b3a171c3e683570f2207a4196876e83d3037c2ce85c70f9a0d5c1cf838f000e1d0c3c8872d0e2e1c2438a86cd2b1207a43b7c377078206dc1a98bb883d30d0c1a28919148644ac380863903d11c5606f870d800e299a384c7430c7a1b043b792db0f350d5e1cf80df0b8e0d5c2b3868b0dfa037a1abc39f01be0e3c003835726a629a21abc0df0b8e1cb4176839f071e0d5c37ec00714d10d5e00387430d7658cca7a90a906ae084483780c3282e20243f782b08b8f037c2e3864b950a19060038a548b8f037c3a1925f13ba4a944658889073e0e5c52a95d910f621f4364837b0b3a2bdcaa6823b0c821b342e3464181be1d0c1cf873f0e7a1cb45858c270d4a1ba4a7a85fd05560cb40e58265061e18bea6a943c8b8f257c4ad871b245255343578c4118c11676320864b0c5e037c3a1839f0e321bf44ee92a1072e232c2e3888916162954aec86cd0b3a429c55446fda4be18ba320c62f24be037c325874313ba0e5c37e81470c8206bca3f464181be192c4ee92a1119622241cf8a552bb22b2c32085612c2a2bca320c64125411bf6aa6862e8c97037c2cd864b0c5e497c4e481af0d9221aa345c74321ba4b6c9c6464b8b36037c2b192a90c834044466462f81be1d0c1cf87170c824aa41ca80071192233443487ab0c96158cb1f9191271a2a6c54586390c7a2a64366913f255a18bc0f28a7d07e6532c4e782c50b36173438484bd110a1bf2325c0df0c82001c542464194aa190446687ab0c962322342c6cd0db227e2325c0df073e) (q (ReplayFast.packedGroup 6 0x1c6c04e91b10f9a09cc04d41a58136000438d809d2362037c12787cd073e1c5c84281a4813b092413d809c8493092400042738b520b7a0d2cae10c7a069204ec0df049e026c2af874700020e7c396871721b22a949c2809c846700041f5872d073e037c127809b0abe08cc24780010e361c5c18d87cd06be22648d8827286bf157c90b809c86371cb41cf80df049e026c2af848f0e8e000438b85a520c6027436a82dfa41e21bc2cd81af144109ce16f8aba813b2d1c1198ae28137037c127835f0f9a0d84000839f05da1cb404d81d104e629340e88917123602749bc8a6884e70d848df80008137000438b809b131628f204dc0df049e0d84000827301364de41ae427381be1d24127835f06ae1f3418d8001073e1a944f1903324660d8418d827114fa09cc54c435f86c20c6c138824f0002037c1cf873f0e7a1c6c38b937913161e7490c868d0d3219cc1ae835f0c92074454c81eb1ec60e0478481fc86c3037c127809b05fd0d7e35f86a5237e17ac51e8a4d0f1e08bc8d895e31486165c1ed850085ff0bfc52d435d94d2074454d431b849e000406f8717209227240e88841139d0bfe0e88a8a813b16b42b18649013909ee85d8000849f295404d8a85049e27741c280df045e00041cf8717210a2b2c365809f0fca485c583424f9fd20002119c74707f21b0c2ce409b9082000604d80011621080e26e85de836710d420841b18d5e533207ac68d0961027635286bd098e226c450882110d21eac2fd85fd0ee2174c1ec820d036206cc19d400181be00041ab87cd01ea0e7c04d8b530d4a02742cd81af034a2c8c1018ae90d7a131c43842038e7e1cf4b0a901f0ce63ff43b58f2a834b06bc2cd905b24822882000c31b073e03d404d8b530d4a027406f873f0e7a1cb438d8ac50baa0f6c127889910ee21fc410887d0f9a2ba44288837109e226c45c901d20b6165c59182330406404c3398b4f1fae1d1435c880f2162186c2dc81a50dce081c20e800110cd03d604d80df0e5a0e7c04e80f5158a093c3e685d510fa22e482d8b2310ee0f6c354873f0e7a1c7438d82031fb60bfc13d925f06ba100c807901309ba251c33c814d00d602921aeca0107b62ba404f8d8d06fe542213dcc4510a21a5c35b86d10d9a1b4c2ca8ae9169e28048ef84450e8a1874ab7827b1b190bfe07a809b01be02741cf8ac50baa21f445c905b1646080c43b86a915420d7417f42038e7e012ca3b820286bb1e3c36886cd0da62ba45a78a01088a08bcab742ff85fe1c64a75839f013603d456283db1542167c0a48fd50b163b4217fc09b01be1cb41cf809d01ea2b1412787cd0baa21f445c905b16460f6c39f871b0e2e1a4c34c869f26e6422c2ca8fd9010e08ec0a780e90aa63a1c2ec81891e1d093e2ea887d1172158c2cc91910e16470a07ac09b01be0d841ea82ff0f9a03d426b8ae90b36026c06f87cd0b5a12f41ab809d0b9a21bc43492a7232105ee0a4835e81eb026c06f836107aa0bfc1ab87cd06ba1a7c356809d0e5a1c6424184870b2e4cfc0d780f50ed222ec3d585cf0b5a460457440f58f9a06bc2cb83570e161d143a38b4f16464eac57485ad0b9e21bc436884b10d21f3c291877101ea0cb40bd824f061d05ee046859706ee05ec0a4837b15410d8606f840506ae1f341ae809b0e7e1cb4115823b046e2a84500838b0b3606bc0a4836110da28842e78b230b5a17445744361a02e21241b087130a3d10161ae869f0d321ab427385a10912092c13f435d8e32026c38d90670d9a1b4c5a78a0106ba46c459b435d8136037c3a2809d073e464445c888929de29ba17fc6ad09ce0be622784cc8513074452742818d5e45020e7c7e72131035e7b785f91e5d027606f809b162202743e6859b01ad06f655081d114dd035e06f809b162202741ab87cd073e19245a9863d169e1b3431c871701ae2ba495690d516462b143a385a91099035e06f809b162202741ab87cd0e7e1c5c1cf82f900960fcc3248b530c7218f45a7913f0d9a06f420280d70df21ab49008ac481af037c04d8b110f9a1c64b2485ad097a123c0f282ab01ae13cc833822b05122804365809f093e1fa414041bd87e61c5c366809b1622037c1cf872d16461d1c27f85a50a7206f442a882905be21bc45886ad0f7106f62af87471099027606f839f0c92026c5a9863d169e194404d80df073e19245a984e7158a13745748b110d5212f438b86390c7a2d3c89f86cd136626dc35784c90df60864895809d0b3e565a04ec11b0136280436584450e2e037c1cf864916a618e431e8b4f227e0be41f98b11136226d4327864d05da20cc41788211072187c24d809d0f661f7c0e781bd03ed0be631e864916a62d3c366851485bf026c1248aab01be0b7c53b81d11489092636a824885bf1c5c04d8ac50daa4e2c56242738e361c5c63242338ace03dc294409b813616dc23380df073e11ac11982ff05f21154139835d05be0fde1cb838f139d0d761cf80df08ce026c2db846b04660bfc17c845504e616d439e871b1536192c22489f885f329f4571838f05bd09ce04d871b0b1a09cc06f84670b5e1f3438b86df244e1b7c38d873d013609cc17c82ff046611ac2db85b508ce037c1cf83f300920d744a384bd07ee192c54c838f21510fde8ec88750b8d0d7604d871b01be119c2d787cd04e6100c11985950e32) (ReplayFast.packedGroup 6 0x10f447b807491eb089445c814306a223d415c89fa91eb1a3c45c81b30d2a1be489d82d3228610f447b9044919f1a3c44d81b30d2a1a7445dc5ef0bea1bec281834d068e505244dc1b318d6228446783a3075e06cc42688bb181e226c61d48bb8bde17c44fb89fb0c7627ba45cc1b30e3e1c643c088bb1171233e34a869d075e0e8c15048bb83661a3c34a91409173140c63548b18c7630c23ccc8b117c9140e3cc85ef0be22d442818b4891632f6430c8bee914317c42fa93d2910b2cdc2cd8b108fdf17bc2f887ee90eb0c0c9e6487198d6310c2fc8bfe8fa71f4c60d41b38be22214438877f0bde06cc8f6843f10ea0ec42f34885910a21c41a393e70d3a1a3c1334885845217c42fa81fb0d3a1c9c1d483af06da221460382b9113329bc50083851541225655f8a0c910b29bc442888f8be22d3a442c1eb096b0ae450041b390e21dfc34781b3110a12d41a782d3269912d638f86950d361c942f88045008601244cd84b50aaa253c87b8970836721c443a877f0be217d411481fb0d1e45640d9888f112a17c40228921133623dc9f581eb12e230345d68533181122564388347111e19bc43a86950d1e1bfc27785f10bea08a40fd8f17208a247c4cc88f512c207acaca8b8e911f21d434a868f10e21bfc277869d23320d3c9a64875911e1a5443a869d0be217d411481fb220522162f785f1087e4fea43ac8710efe17c42fa822903f617bc4478347069e2254442843f23da226443a88a1187521d647a8874914317bc2f8843f23da1bdc44dc275183d22662f885f5045207ec60748958e4e17c459789e514c207ac60383850fd62a4a447c8710d3a1a3c1a383a907464f9c133484184521c7c2f785f10e3247b488f8840910b21c41a393e70efe1a7434785cb07620ed4133487591ee4f6c9da48718be217bc33982290e8e1a54a88486f948a2aac56181d114ed21b62208866906f20dc435c16502a62e22434c2290e8d219e1138404909b1a54347911490931a7434782cd04cd210634a868f0dfd20ee9f08ba6907308740fc4837a2be2e2a41ac20d04222fd2418c5f10bea20c2419c82307f520c616882c503f120be5fd8c2305e62e5a414c6950d1e1bea410c71f0e321e1240bc5f10be6151c209480f97c62f5a3f7d52916891fa60d78b368fbf17bc2f887de8fcb088c16a844125011f7e514863b14611f4e5c8851b18291f3e5ff8c2905e62e9a3dcc21d11191ebe2f785f100da01ac33b41b38be217cc0d947998be21e64324863b16991e662f785f116762d0a3cbc6e5183d1e4e2f885ef0ce61c7c38c83c10ee31e1422091ae8edf03a4a08476d888219da3b5d4370ed310f427c47158e2a2cca3a3c43f08091d1651d80f916211cfe34986990df51cf621f85e68e2b1f3457c470d8e1a3ac40b08cc08e1b055c0b68cae8dfb1bf46ee816d19291bf60b486fc8e1710f489585868e1310f488946fd82e63302373c68d29691b565ba8ba702ca2fc235ec66f0ce201d235cc68d28951ade26a84b28d173654343c4971fb91a067f98fe50926367a328c05b00be15fa327c75f0a0a1912262c4550989192e36d844b097518d636880490086112c875461d99de3b640ac8e1a8c171d6432b8634897f1b543ae9588880710cc21e84b085ab00d4a21413585aa2a6c09a8b530b6a2c7209acb53026a16bc5984135a9ca4b4c2db899f16162b8c22a9013201e100c5a3874b0c3a0d8c1b5864b07e2427435986df2a7a4dac4fc81cb0c1628d409a80f90e7229a45a882d703d60cc425f82fa8c97403c1b1814d20262d1c22a8b0b29ca2af44d185052c8a523432593f3146a03e43268b3d07b638043278399191629a44fc816b03d6373c6f583ad26060992327d44528aa340c0c68dce8c9b1acc0ec94e08c9700040eb93608c3b403c0a6814b134614141be823b0c3a0db2322c0450092156230fd1690f1104d62828595029a052c3ad959b0ae20114088939500c604d41f990ad0f0e1cac31c82e70c3a4b84a978ade8c3b0b9c81685fa8bfb16d42db8ad08bf71c8ca8d45d3857209a22e8c6b521d1171e1ed859f0a3d0b562e382d5151e16a42d68a89237e29ea16ac5c70ba229ec2d98a890ebe141490c90d70d2e4034aad82d5082201c4219919e8ba31b6c22a8a83243244bcaa1908508862a645a885d10e2e46c4534955b14e6471c4e69653152a5474a8b84d90961174659f8a83236229cc8e39219225e27345348a9916a2594c3598a948b8f0e6c2e345cfa15a0004395850b272600922e3c5c70b9b0df492145c78b8e16cca208a7a8b8f4e8454445b9872e51fa2d2c52f0a663a822cec0970d5e01f22ccc04928d50ede5df83b68acf0b844ba4539a1de542c1434527a01a1a5c97b452385b620c216ac75f0a0a0b5228fc0f91c1914561c3925a8a03059466a4247814a47dc12344cd82fe3602262c6db0975127e218841284e70e74139449b8e9a16d43cd446b8ea20c22233c0010d36116cace4449ab3e1652221c7210f3910162f885ef0cf10e7e1c493ae84e708dc139436184520d421afc00126bd0c6e1b18e0a86131b0c84b42df82064fcc965427b8d9e437a139c6dd2205093e35a907084930dfc262423380f600920d2c357166a157459040df80020b84aea91a4813b00041888309062d026e31b8efd0c61000611987170002069436a80df049e)))) (q (q (ReplayFast.packedGroup 6 0x2fb44da82910a6e11943cc848b15591f6e05e8c588b27316438f87250bba2de451685588a2f1c7c392855316ea02ec05881bf1242164c3ed897313c620bc5d585db12f6145c5de49e3924217c45f48b811836176c4da829112f6316c62f8465155925ce49083d50d361a3c24585db17e120be2dd80bb016206fc0278053124217bc2f8882f16f22f6c5f289b505220f14299879907fa2ab458b882307b621742b4482f9242176c4bd851718cd1f6e2c98b75016202f434a869b176e2dfc62984b10fb5145e2328517154d1f6e0578195239a2f422c9cb75016202f449085f10be620a4a2c8bb716fe314462a8c530a6206545e887c11736146c4f741ed827206ea0dfc0b9037e07b45ad818916dd07b605c81bf141a2dac4da8b7101662d5c1488b63145a2da430c859300861dbc0f64593924217bc2f8803512fe17e45b041ed817206fc5ae818316dd06fe50680c1015e164c4f18259008601e41488c2f181606fc0f68bd1144a060461a41ed84aa2ff44b992d9173506fe0608593141a09545fe89e30522302c0df807904b2014405787db105e2edc0f68a31064230d41d48c24905f00c4119882f27f128c602880af064a07b22c9c0b30b262e12516c4a91451164e2c994ab119d164e03c869b0e4a4ffc2c94a298be217cc97c4a25852a02924dac43f136928861e283fa941b02fc60f49ff82d2055c5c889731795260e38f871913051ee606487b893f713ac3d749f7845242e24f7c71f0e322bb43c08af0905f011441749e58852134c430856893c70304a07427f980609fc611499b8be228944f182d30c9228aa490cc4312424e2438f86950d361c942f7804b0a9e12c46278c5918c631a4248899a93c717c45168a24906320c459949219242310a4f0c71f0bde17c438c84e70bba19cc8f68784936b17bc2f889b4939b107ca5949b58dee46ba4d7c6e30ced26ae10e82a293534fa45a8879798d61e5c62c499b8a5e2b524ccc141021d262e38f87250e4e1c6422449838f0a1a542f7868f0be219cc43386fe917322e46298493189925ee4c1897b0a5e14c45da497b989214dc5dd497582664aca119c04501d208ca490c43727b9246e5c58beb02e62d7a488c0d5121b05040dd48f7819a06ea467c69b0e4a163245dc139237922e624a8497188d205e21988169163011402485549143010c941488f887a501a446c47b0b4520c62f785f1164920be07090ac8f83010c3e048298be217cc24f4807818e06ea119c5f50be600c4119429184320a4444647ef87024f9a3dcc29523ed18fe114877f0e8d094e393871904a60c4c97741b38d2a1a3c41881b30f721bea0d9c1b30d1e44ecb048503843a1d1a0d9c71f0e3222840d942d38c7a18ec5a841b38c7e1e0a06dc1b3185229bc06d831d0be217d416980db070606cc2818c6b0d2a1a742f785f10c7e0a8416287710ce509fe1928bb081b729bc06d827f074a30ea3b8c71f0bde17c438c87710f051fa62f885f5043207ea3efc8cf17b91e4e3c98c0084ff09fc06d838114751f0601985f50be6020407180248e630d8c507427f85da1a7434a87c101b606cc347827f0e621f7c1d387ef27ce18fc2e982a3288a4bd4b088957020a1fa44d747ef83661c7c38c88290f061cba3efc6950d3a0a8431f8c368e63140c3e0427f8f82036c0d987df05da09fc281872e84ff1a5434786fb04fe4f9c31f87308fbf0bb438f86950d3a1a3c38c87850f064b449f3863f0ba620bc15183a725ea4884a22450383661c7c34787190c7244ec3c185028f8322e4500479386422eba31fc5f10bea12d610e81fa81b722e444784b51856036c393869d06e606cc610863f06621c7c2f885f50e32478c0ff89ff0f0a301498988ba8c7f06cc31f872723c6270231fc727184217c438c8311062641543f740db83661c9c38c87df1766036c5fc831281b723dc3ef8bb313821e4c60980db017e02d405d8bdf16fa2d9c09992c925ea0444074900e81b706cc61088f713821f7c5d987931826084450680db0fda0ac206dc1b3184227043c98c1304222fe45ca8127122224342f788070f8218fc89b8341186210643b281d1080a03ec03780db02211e4e2f78a2903660eb41628793116228da31fc90d145218fc89b47df91ee06cc61087270bde17c42fa8719007a0c840908c0503f607fc14d905320aa080410e8b7d18260c4461880b5121a28a43ef863f056523de0d985f10bea0bb447b8c0503f607fc14d905500de2df45fb8a331766064407e8bce91ef06cc61082ed0bde17d41908bb311ee0444037813103c62e3247bc2ed036630842f785f10bea17cc07080e9171a4f9c0f18c3100e618646168411201e104a25ac4b511721c9c50091e311eb28ec1bc8aa0896b22e40d987270e320c4447a85f10e3206cc393831120aa0c4c34e81dd096a500c1b98bf911ee052455048f797922ea41908bcc91eb17c482a86950d3a010c47b82b90545233e9eb8bd88fdf2fe43f748bb86422eca45cc5f10bea09c40ff8c0f03d6223a44dcc2117ba059c5b2897317251fbe5d9832118090b4e0ff8c0e837b06f458841b3836631ac44d81b30d2a1a7434788bb05a61fbc44d832d0d3a1c9c2f882ab07520db41668b4914d62a743a986c5070a5432169c7ef113622e40a181b30d2a1c9c3478719119e089447a83472baa140c37c913b05a6) (ReplayFast.packedGroup 6 0x19c3f486b30cf6184233cc5930cf22504157894300c2019c22e84f500ca19dc49f863b125919e625c82af0cf2239c261806100ce164c22e84f50c7a003c90c84110dda1a1c7f946ed8972002403085930152365233cc6790dd30abc4cf467980c2019c157859308ba13d400484b9015200d42618679013e354233cc0331c3614b41798f850a5a0bd47cd8031076233bc0b28f1e8b27009c4d986790b260aac0188035141919e60058009029e550a2c9c593225e1e1a2c9c2af133e12e447886bf0db61e8c1c1839b123224a42c992191329164e3a9950c8a5b14b425c88d5004e243c0308009001a019484280a911f648640fc88ff013e23e40f58d5e8a5b0abc48084b911aa009c487800d00ca019c3ae875703f223fc481867b234e23e21f5c757210a019c00792190822018c005857127610abe4c189ef06fa0abc4f78377123214b448a80270d56569c1f585928a5b12e44768925130214b489189988c7b009c4d942af804e26cc2fb806500ce1abc1669145243219e2156c2ad119d013e0278d891b1612446c342ad8c9218f44c640d78da213749c34027945a00cc01a8027135a2464494822f000e227c4f189a6804f242401389a70e6622744cf8a2d006a00dc52989870d6629643084027804e00cc01a80d7055a379a06bc89d0fd2261c39b899f0d4a035c0138a2d0d9200c401a89190e9e430c51888cb125221f443d837d144a180c3768cc308c224d2156c2ad004e28b401a82f114660ea448c83931e750ab606b8027006a3cba06bc027145a1b24155955d06ee0df4494838d045e0b6451887950e0a1fcc52282fc804f22744cf88d3145a1b240198027006e035c15582ad055e55741bb837d070224a4484838d045e1d0c84982d914621e544d387050fe61fa44c3895b01f259647088e0b07b20e9c8418ddc8943056475d40d78e5a28b43648033006a035c48489ad068e2464494830f045e0ddc84940d78e5a22744cf8a2d0972003403287e9130e1a9406b822b045e24a41be940903ee246434690c31196222443d94db12a6265431c953281af22744cf872d0fd2261c3528033006e035c250889712a617e470882f505e63e4c1d78f8281af22744cf872d0fd2261c3528a2d0d9200cc01a80371be2557406b82f506fa1ba44948897071a1e52396c72d134d227e44f8a2c8e5b22744cf8a2d0e5a261c52593528e5b22744cf8a2d006a00dc35992370c2a1844484872d14b318e4a6e891894a71ccca6f8918894328b4250891894970e4c48c4a4581f2256a519c033006a3ccc17a8dfc94630b64979489f8d9226b448c9093125122760188035113e1abc44e9143134d227601880350e86227449447438e860ddc51692f305b20e044844a2d897223c2512c031006a08ec1be93c4941b0df413249ef806200d444f49e386ee45c24ccc035006e1aac30889990c7245b44c849ad806600d4000837b2051266601a80372041260e357914291430b5c450482f8e76260a25cc82f097224a20f7c8cb10f607ba4b9c001242912e64ad8973006600c40058009006a00dc11b84b905721fa44c3838104d2242407c86b5126a0f6c0a781491b7d260e01a80370d6218524a9c6bb0dd11fa601a80370fd1248e0a98151192924564a9891503a2248a28fc3db0a3d25fe28d8fd292e7256c4d3879924be1e1c032806306a2242401980f91bf90a961529081053d258601e91d2925b00c401b891f99f23f6c2308ff4919f190c4bf48a18bd64492417c37d097120ae0cc81911c99203e6a681951a1d1fa639d92348fbf00cc01a914c8fb7321c6e581531b751f4e3af92ea866b3b7419a8e1e8f3324640e889288f0f24644848331134d164e48f8961135a074449645178822156225cc2b92ab90f462da85b712750a461e28057105a4c041fd428f843a10d4314867684ff0df40a741f1885e0a3a0dfc277056102be9688001060d023e35493b280a735cc2d1404f809e3f242498fc2809f125c24a8fc0800b013c2c98005119e176c446404f8b260014057804f00a624841ea868f288a0be4b21404f800a02bc34d8725009e4bec2ca404f92420f5434782f9009d014649083d51075013e2c980af0376013c00285930282016c03887270e3200c438f85f1012642b44cc83d1059a25ec3b8898327d22c7a027c593000a02bc38f86950d361c9c2f8871900a2013c97a808f037643440a0810f07a212c2047c92107aa1a3c17c4053876a0146a028b7b016e3062027c0310bea17cc450400596ea02ec28b882f0fb64fac4148005182e2ebc05d8c1b0a6606fc5ed80af03da02ec0588b7b015e24841ea8b910fa605640478bcb07ba123c8e640058fb620bc9f5882916ea02c40df80af12420f542f785f1136a09fc00287e9076a2eac5bc8be917de2f643cc8be5064a14cc5f08b17052a203c8fb8305106d001613f8b75016206fc0028291076a2de2002c27f0fb626d441793eb105206fc027805300a224843c383b517d22f643cc8be5078a14cc1fe84b9105600140f8478784fe06fc1da8baa84ff1f6c41781bf04fe1c7c4da87190f0e4fac41493e912f6296213fc7e90fbe09fc5e28321181d09fe3f483ad04fd1f6e3ed8b74905f145c057890d0b2706fc5f8451796ea02ec05880bd037e24841ea869b0d1e17c428b85930fb6177441485d717562de45ed8be517d6)) (q (ReplayFast.packedGroup 6 0x18e4335866d0c06245c36088d10a4a232c4638889202e22d445f916d03ca252447780a1036e0ae41df83c107320ddc5e9892681431b7c03a82c309be0284151869f096d180e360874b0bff0cb41a38907122e0b5c1ca810b224e149217dc73b0ae21d6c9458785120e0cb448b82fb119249dc2ff894885f70b5c016802b0fee0bec39c89588c030b5c87f45ff8e7615c43ad87810f0a19ac336834f0c0201242ff88ec8c031d6c2b885088bff24948f845358cce452227ec57109f911ae1c9846a86470c8c4d244fd8eb64e52191c4fd0646264a292c5b520850c8e1918753122d0c8e48b83230e6a2562191c6a9005a00bc301887f109e0c8c2ff895886472564354802f005a180c31d89b110ee214444087f90c1e1e2431c88a307e622d4360887f109e230c017802b0c0223bc19188ad0f3625ac29785350a49183e016802b065a0d1c38489068c031e3444087f910ee2144461887d0bda07ac1c9916d0c1e22bc31c86010f120d1c483463b805a413c8b588ef282626722ffc02f0056156c2b8852509fe25aa27ec993134a24cc48b84fd209e26c4432899d0c761a942ff887710a2228c1f9874b216222043fc88c310fa1b043c685ed06461e6c3008907251625ac1fc9569129118061f9802d00561cdc16b87bb05f614d4196896b0ae222b2191c02d00560c8c1c4831d124e497c483873705f513f627e88ee8613180418444fd935a26c4a72896b09fa22da300c1eb122d13f6464884b119621f4016802f005646c44ac871b09fa1c8439a8525242218024d6c02d22d625644ce89170e6a504a384c2d705f517fe016802f0c7617fa004c0090e111dbe004876e90830024420470b80121c2a35ec0090d79173e00485ce88cf00242334599801216621bac00906e91c0e0048702934f002454b47ad80121eb2439c00910e5267e004954a93330024a7f4995801254ba4c8c0092099263600490b69313002489549878012446a4c1c009293d2606004948c92db0024888495b801252fa4a9c009205d252e0049040928700249da494180124e9a49fc00926a924d600490b2925b002497649298012468a161c0090585249600491ee9233002487d491580124162487c00921d9242600491329207002480449018012443a47fc009200923ee00490be91f3002485a444d80121132478c009215919d6004867491db002483040258012009203ac00900e9239e00486af26a911ae0f5846a91c708141088f4a91c300a415a429188360a422d8c26b047a08ec0a7446b88d642bc2d848dd8ae2177a46dc5eb0e6e0b5c45248d98e4a1c8438d93d491ab46ec0ce818b1c9d148e1c385228e5b038c39648d387224a3a30dc61b2605164e0a08592919f01044e645fb8e5217ea24ec7cd093909160438244916710fc4f0489f826606ea296c0cb0a59189e20d8a2080cb0b840324457843a189a01bc457006d141e28396448e870e743a1489d800248ea44bc00124550c460008310862f000418b431380020c4a3a0c0010e81221e01e8ea090f30b341be94f6905f1a5ca4c47e9857a26223efc0232a3d1e6600095068f2b1ce49604787805e50b23a1c23722011cce0048441044e4482396c13901fa497c0a747078e0e3c1479481a31a9d1c1e3838fbd0316367a383c18f031a3612382ce9d1b3a061479346ed82fe348a0dfc20523ca06fa374c1af0b71155602480450a0a1d6c2aa46878092011428294a689273a2c2498e908cf301240218f1d1a9a124c78a463d89aa472425994bd263109160048245290d186e82a865d09910c5600083148c2719848aa44f380124112041d1a10156029c27c84f301061b4ca4e4611801222ca2c9d0d10b0914b625480a68a53128c9dd4521812e096c03e44b981d221e224cc06d00d619ea1f5c61b110e12621c2c0090e421e04a39822924450abe015802918fd02be09e80ae855b0024adb934e8153020482b408b85724a6c14f907f2951019e703816519b50196000837f0621018e35a823d012609a2030c00105ca0c5a01bc2430146022a01ac5290e0e1482019c241054100c600480752222089c3c140278012011489a400fa79e122a006c65f0df1002e346869904d90026005800d0011002e0048037246e002c166899e8017002400582ab001b0e04aae400b930e1b8c0328067001619f425c88f10d7e009c4d98009001a01944d6892903ee246411783852ac645944ca400b8fbe002631e84b9001e00cc018800b001223c2018c035006e184ca718610801300cc0068065097218f4007910903f200c400440338c7a003c88482af00ca019c343867680633efc13e8f62801718f400791090dd20abc156800b132218ec4c04009801e002403084b90b2602a46c1800d00ca12e431e800f221207e400480610b2602a42968033006a35746a98d0b04ea0bd41798d651aea0ebc6b6400f8c7a0e6c00589a70f32256a005c4b911e219e449a800b00c2019c2c982af07d613e431e8031006e4ccc86b400b80ce164c31e891900c6002c08884b9001a003c20794d10dd90fae48c863d00c6002c08886e924320fac376859300ce003c2088679055e12e403288db11b2238c46e882f07f2042c47086771d191bb62c98067001e10444ca800900c212e42c980a9129625b404f83f90216347233cc63d243219e4157863d24321a1e01a803700ca) (q (ReplayFast.packedGroup 6 0x1acca8a4bb3993a05946d84baf997605cc78d4ba98302061c71b4ba58896524a5cdcc8f02da385a5cbc16502d2339a5cac30b04d109b6347869d04d92e4e6f18ee702ca33125c8c68f0d3a09aa5c7d48f012d2e363489254971301ac8e64b178d1a57d2387cb89162e1c3c63f81771bad2e265c4816b02ce05bc6484b8999ae05a40b68c868e1f05d43878cbc962f32d43878dca956719243218ab295f32be458b4b85826e4d0a12fc43308290936126825e97031b741514b7f9cca3de41928f4896fb0984a374b7b8d22561a5bccec51f6206646bd4b6797aa551459c4029805600bc0148c8a969b0c349828b4c95bf2b7c5b34aab80822aaa5b8c41d08463a0a58bcb171b4a04846e44b6b96d606040be8e6096d73adc0c38e2a96d3104c5b94adf817e2b7a5b3cadf018602ec65d402d805600b40148c8096cb061c7044b57896610cc5ab4b6396c63df473c83211ea92d8e5b18e69063a396a5b1c31f064a3d2a581cb031a8d23c610882051dd103ce07988f096c317cc8a84b43807a2d0a5adcd31030a38b25abc6db096e12cc2298412969300f45a44af9824a2be25a6c5f50e552d26020803f1cb12d0e01f803b1a212cee023821900e92cd659a8e5105ea399259ac2f105e6394a0e7c6bf039d2cbe5978eb7033a38aa597c19703223982592cef31ace061473149c39de605f473148d591aa361478281851d0126164c289c28253049c0948f86962f049c092811d1c7928fe0218a3e96132c247fa84211fb92c26215841d1fcd2c1610f8225061d2b7e56f80b90182332a56fccb1017a3bba058cadf1a7a02c46584ac390562b0a581ce47033e3c7257fcd95030a3a4a57cc12b023e369a578c043018a01d2576cd3d1c76067c7784adf817202cc6394ad7832a3dda55fc1211b69294e1088abf0242294a568ced91e3e05f47494a93824a2a4a561ccfd1b6e06146d14abfa51a0ac255bc477284d2ab6024842f00e92aae01d8d1c954f02d405d8c70953b03740864a999d4606146d04a97831a06146d94a95830a327a549c129023a3922096c11f025a36ba45fc0cb117d2a3e359873b204d0b1689d82c50c552a260a094508e130d0c38442099512082410982051e9908265448f4104123d92544c207042a08447a24a839e9e08147b34a8185e20bd47984a7b843207da292c74d0a49271e1cb8395138d22a63ed816b115129de0ad815f18fd1f6e75387da9057118c415880f82fa060c692446388c620ac40744639a5238a40cf8eae88bf29dc2318cf508be3392231c46108c63f5253bcfcd19de11947f74a738d0212542488d9089431284666453983d616cc1fc8538920719cc21a907d2a2922fe21b84fa908f3c9c0bb8cc090033c9c0ae8ddc85a322fc27684ef120613cc16883be8c2304fc06a86108d9708dc344c5ef0d661a82180c0010601182693390c28a73027c36590ef0a72200434488468013010c004444d88fe4bea149c1c10526011c21d86091be611349b44905920a15cc4a54a6ba6824e8a533c1410afd299636c953494c729a41988b50905705fc4154a619b5a374c0c28d048937536480c849a94bf13fc3aa926a94b336f475481651951071e0e381fa820f041c8bb817d030a34d2529c12702563692525cea1063e3e32522c15902a6373251fc0c900e928ce6ee8dc502fa36d2518ced9145b054470d4a25944a33cc649815d195928965128edf02e6370a512c15902c23882510c0c701920efa506c1490b5a4b5a4f7c3f32415278e023821d00e905ee0d78149160a05ea4f0c1af2b6527463ac8784881b10348c249cd82e205ac6ec48af89be136403a440d8eb615444b58781081a47b2280c501196e3bec0b88dcc8a0314040b388ae93874c947f949bb99b238140b28efe937305ac65749b39b3e067475049b19d763b644d6c6e51dc9269606396429327066c0d08e3892d71d6c4b549858b8a170c7f6496bab761e024acc395072e26e24a4c39107160e5c51f487793a20e544e1446d8b5611b239bc5ad0b522b5a1edc5af18b90d6639b82d90d5217541ed887726ea20343448358928301cc037857e92670a648d086a0924f14144a08594924b1b444a349178b5e2162483cf351ef20bcc6ff48ef9c464b447fc45018a0237fa461c1b9036e230c35e85790bba1c0a461c1b9036e250c35e84ed276d22fe27784ed09e61e2437b83be88cf1414aee439f88b2119a183ce15073d027604e800100de08841838312916f059c66048b58d8a572a457cdcd02d6322244acdc702d6320a440c071247d21fe11182290629219621d83cd07d90e2644a8389072626ea42bc22504420992428c31105c607da23ec07d08f9213e348869708e201f4a2a47f98bde1cec39547bb871a4b0a384c3b9043e0c42352c73b0f05012e025863c8c7704bc19d4217842e5602307c029005a00bc0158de5190211fc6f04603873649b49e046018eae1e122ffc0d109e90c8e6508cf10a6633a2184c07b029d0bee0ef85e08143264c19189a5130a1cec05089b1225e413c3ab894911de0bec93a87810f0a241c31c832d122e0e4430042fb8ab615c44ac896b0ea20fe42d9908d10ae222418440a1934a264c19189850e961b0417d896b0142256427f855b122e14962da810b21821492050c993134a0c8c4c282fb12d61b043a580a10bfe1e22050c2fb12d6) (ReplayFast.packedGroup 6 0x13a6928801509d2421439086e30b0a02b480e4585a43200548e384e9210a1c7c36d8b5717962f52274c4e90b0a0b8c62988d48b0b13a40a080d30b0a17640dd458589d20eb41a044e9a432471c00a86e30afa2f2c5e480ab09d216140568c2c8b0b4df4acc85e489d300542be86e324322f24a1f85d908d32fbc5d4817317c510e67278f29033e353a1e6cd671eee068c7b643418f421e8c3908468860310f485042e395a2471489641d39266021208ac0bb017a3dc2033c0671e0102b621e85d70b0902466178bd8805b45744918c0b1b89005600a8347005901de7498ff3033e3652016c015000200b43ab92190dc60c3c3c182230882078433b402d8eae1ed434a8015225e1b8c0568aa7068e074c18a872923621d5c3da8695002a1b8c897928500022e140568aa7209e48641a381d3062a0b8c0ff82e50e522a2457c8783074a180c21c845d05da097c3b28941104e1da441786770156014c2fb814f00ee00b40488b02805b2b7c5a4802d15f234542748a730682202487384cf083a045452441d386020f3435240918eca2edc5c98bb911c60d0440287bd0fba02440e98cc891e332840b28db4815b4a141d280ac89d308341038f2c822b30847ad40ad802a00043da8695225e4a1482787570dc60d1c30183a70f06494422080ad23be4c1caad814f2ac2004408a857b1766316c06c80750402036401480150002494490c912f04be2aac0588af90eae1e0c22082ed0eca345447883411012439c5b88c3114c104562d18c1c815b4a1492883a701e5005689780ad250a0ea41d286e30f6a005455386990eae045423994fd0d4a4f1208ad12f015a4a141d483a507361b8c3da8015154e1a5c34c87572632168432893c50d4a0074011955b0ce902b6371912f0f6a00545538439151202b41e081430afe4a141cd811509d2168498c41158872050c2bf834d287650e40a793b8815b1b8c89787b5002a2a9c08a8a89250a0e8c1cd87b50d321a34827912f0eae09a4352801d2ab602b440746a5aa6e4c243524aa78d2e1a3460284870bae2ed2058caa701612ed64138768822b1d5c09b8115004203b40758c2495131a5c3468c43104e2a245da4c438bb2177498c4015a50a310ca1280150f720eb4629c3a5182b3054aa98e3e982b30540b58167152e31b260acd3f1a2e26ea576c16b02ce325200ad2851886509490c912f04be1ed482787570eca1b8c629839b23be315c62d8c5d0af215ec05080d915be556c2c4956111e2036434c868d0dc609a46178223002923c6555876517b22bb4783877f13c623c468a8c1515f20cfa62ec5a318ad316e2eb84f098af314c60e4bb389c6315c6a581891765315e62b818d031205a467d4c57992e05ccaa84c55824a047c6da4421884e10847e24c53a50a1ed434c868d074e09aa628c5d90b193136092812b1bf931266ca81991fe5311671c81891dc52d765ae815302a23212621cc45188617642bd87b50d2e1654286811501e5311e7708e2302b233d2622c5a318871ed434b8590986305946184bb7976e3bba620d3e300e930ee1128a7680cb09249b38064986f39ac7804c3588721232618cc9b030a31da54cca991e5530be5f78165175130b65ec8a99164a1b9457f4c2b82de381a613c1751e0130963fc953698471c644ab878298430c847474c1d8dfa56d260dc2e7004914e61c88538983301ec1b2814e95ff2bfc78f4c179e3e33bc0b28e1a982b3be472783211dd928ce00b890890031b947e641579466200471181571b8930363728da097b705440b38ec2945b04740938e6c85d72f644d882eb02a228b24ffcbdb13fe3072553c0bf154d28ce400815102d23b82400c8011d6103ce5198c0d22b501e6021933f00f203ca609c15902b6336a607c6b504d530365198151181705946574c099d46398c3728e92980f1b947df4c058d1a5612601c32506423e02600ce811cbe0c747364bfd868e0c425fdcd951db206447494bf797ce243a5facfa31dc2057c67a4ad1852a44b2018c0cf0061270e5ec89b102fa2b444e186e51d452fae5f58eb11c9e064c7824bef999a33e43728cee97d72fac76781871c712fae0c0920697532ea46f84585910216125d4ce270dca386a5b5c9b116d62ea40c086e51f652fa61d7877086070004181878297c73fbc7ba86e520012d6e7558b5b02fe05f468d4bbb9eea37c428e8f6e901f118c4078bba97c31b8c2f885ef0eda1e5a5ddcd39030a38e2407c17f101d28c6064803091571bf44554a2d9be21b9471349c393863aea376ca311e3d041e5dd81070dda45da455c8ab1e4d0bae4d88a2d17b1005603a943b0cee005417587f88ccb199403a4bd9a0be3bca5ebcedf02fa3a6a5eac085014a1a4400e8a2e97532ea4766817d1cfd2f4e76981891c5d11462468439091a0074228923097a3466c2ca41c7a0aa071c18a4bcf8d1e1a6c241448b8d1e1a6c24542f988720be2079c7270e4a03ca5e6c98306252dc620e8b7128da06146c34aab807a2aaa1e5c43907952ef60398bbc979701b403485829793110433d8bbd80de160a5ddc1071c652ee66fb8165199d2ede66581651bd92ed63b48486915722ac6e08153192129de0a183509153374c0b88cba8fb722a43ed8a77194636da5aecca502ca36e25acc16702d6323a435c379147920de41b8b5f10d62d640a88b5c8d67)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xff621083fc956b2ad462643fd842602fc02080290f521ec4411881d07be0ff2544cfe5031a063c6c88faf10571da406584ab03a50ff667281651c210f7e1e283df07f9150e1b3857723262aca1b3c48b0eb61b8c0be854306ce2f622a1c17d0eb6122c3718b6b06cf168c15384790ed212ac04084a50a5a0d9c2ac871b2ae10c0e18192d089171b8c2a1848b0f2e1ebc49083d5179e319c87892fb2076121460e448b8a8624841ea86e3087a2a244158b5b0916528a5b8c92107aa4c7424584f090571b8c6338bf10e5e20c42df8c688a8720ac2a18b71088251825b8c82b16e22e14a1b95ed25f52e162a1882b299204f40ab4439a39a0a9e153843896e3150c41594c9027a30725adc0cd12192c265fc8c1c9127067c0d08d84854f0a9c4494a739e7e0bcc7124543905650dc5ad890d14e6150caf692fb0b1d29ce5848a7316b52dae307818918112d6e584882b286e24345f78be302da2f62584c82b0dc6407c3b5482b90562c243bc8aa6905720ac584877f077e15dc24281bb018e2d5e7dd8e9d033a3672584ca8917c620ac3ad8485077e2f64282877d068e2ad43958b6b06ca2c22559cbd91362060c307482b874e1d6c28280af10561de49a48b57156630725abc80f267e3072415c3a7151220aa584d30723c12c0e38f8c228e6f16bc39b4aff823a4cd254ec11d15392b0e09c88f6825b0494096476f8e4202ba283c0430edd114e2298506837f00fc0df45d3846e174a361c13d28610fae36183ea951315d43718ac3203e13c498e8a889587407c5614adf9ac2344c0c98d2c95a30d8c1df4ac38aea1b8c98e8a490eb602bc60e4ab9980e3eca55ac77d154d2ace395930718312aae03a898310fd2a9e2bb883c87bb3c641ee8f0e854307cc1504a89a712122a530c2230391292621e8a3381aa13e2517c7172b711e1e71287871f191276599849d0e291da6065876892471a6c34a84b691c710cc20846199d163a7c30c8e5c90033f6c4008f6e905f55d48cd85908ee711043b985828f0f0bcc79f470d9d3a3eec0c98ee08c1f3fcc98b8f7681eb183c5bd80f48d4b3bfc79281751bb11a2e702816f1c4111fe5cb847e85c72acc171460f96f609a434c84b08c0717cc2f8869b0d2a28ba2c2c68d0d260a8206cc0d918811486184870e89d30da41d0447f991a05b4709440388062ebc6e94403973605940b48cea84bf006c0e288c4802b005409e825f225e1b6c2c18455080511de23b8bd70306062471944779d5a392c0ca8f2482fb05f47588e4f032a3ca2238c0cb23ed05f6622817d03063a82180c70d1e4e33d40a98ee085c72ae455a425f802a4f44180825f20760b8a12fc30104be0054a69857d0bb20eb487e430184be005409e94c10dc648645e4830120764f444e1430184be005409e86e324322f24a6087970afa17641804463a00606547514301a9a602bc390858e85331104145d5150ce5097e3da86950eae02bc00a4107868e0f0205bc0d50bba1da2056cc491db100569288107015a180c90c8015020e02b423d8299090211c4145940d16ae097c23f845d0b2e13a43719285074a0ea457c8d15060209543078a99042a2bfc21c8c37016e17140b38e24860311043bc91af04aa185205bcaab15fe2c2405b40ad820e005490c86e3060244bc0568b57238e5032180c0150532033c97d84e905c70b8c407410789d21a2c1808a610602005414c84e905c611dc23788e3020e2b0c0b4846288ef13a43458a3286031a2c00a8299019e13a418090850db61c7c290428ba38a0a2c70e43018dc60c0451942a7831a0624693429989d2005437186a5054e248c90c86e308ee4bd4a5e80c5281a4214a2082990e3e4cc497d8bc9138511de90c86e3179230b2153c6a5151211dc5248477210a1c7c36d8a89087a005435284e9054e486499f882e88ef2a2421e80150d4a13a415392190dc6097c97a84f5164a11745e4847708de2a6421c87dd0e0e084c05f8787100a0d8c2c24a898d4a13a45194a73a67e30b2530ca33149313542be4a338bca15f2491c47b0159238e2e68584905f415c04b482b97b22ea40b48be28f0f041c561882b08c62d6c0928bd30a3a1e1a352d12f002a1d5c97a87b50d2a4a1427486e30d1620bc3528c2d0ef24c1c18483690b124b8a417c47b18b51a96897801525ea13a4407468b8f6a1a5c00a9285073616442c2c07b2916053a274c4e9075a4a142c983ad0f421c843d1869718a113a63458585002a164c2ec84e900f617340a7844f291513a6371858524322f24a1f85930bb213a2345c585002a033497d80970b2601fc3454585905e1ed434b868d0dc6005489786a5250a0e9c066814103761764241858529524c24111801704dd16164178141002a03340dd86e3225e1a943da86970bb24a143ab83ab0d1a120c90c87650142117412f91c7281a1612417c0150f6a1a5c066814125f606ec345c5d90b21161655585790b762ea43c18b09145a01dc39d858507da0804519468194e61a2c34048099dee0bcc6ed40b794e6211406080b71a9d20164028c2b1bb920160b48c268fbb367474e819f1ffd1ef65488379143d1a9621e85dd263916165398845016e030c6b342a7854e03442f244e997522f8c0ae89b0802b161427480150c0716842be45cd873617322fbc7170f4116162748015183a0504a1f8c350b05) (ReplayFast.packedGroup 6 0xb1e36991e68583349c13b8e5e83e72d946d941b5888210f4380406383e60a8a01ac37d00c61d6c01a871905821e0c33881b30d2a1a7434785770aea45ac0da86ff00120a8c8de83a1077d0b063bf884c80c700d434a90d7006a15d49ee869b0d1e0b0480f8b710906018a160c575006a2fa42d183810d0e0b1caf985f100ae2d1c06d87190eb61e0c16087af12190b1e1a684f3012a2452160cbe90e4a1a7434787190eb61e0c1df86390fde0e0c13484b90ab20fcc9704299862a1fbc3c1427f8086012425941cda95e1c1a0dac3b3074a2404022804311a905ee16082c700e900d62ba8577006a1a1c4874179869201d207bc657151d00d601a80f70b46578a07bc035218a46fc3ad857511164864aad931304fd00d61be838102f605e43ad8035015e0ddc07b85750eb60a6435791570b4615dc57b8aa9150a257c580918f039a1af435481b523162774565838d045e11b207bc17b0eb600d42d180af01ee07362bb857503990a6639d860d24362d84ab040f7806a05ec0bc857706ee06d433394770b461d6c05780f7053106d635791570da608dc8cc81b50d790a665588a1f0b8e2ca207bc5a301ee57f4a8840f78b46199c2cd94770eb602bc07b89d3137e147c4f640f78ce215dc00485a3203e166c3ad80af286a03da0bdc03502f20a641c0857706ee1ab48ab917515ee28645428acb12be2c1c16c85ab02f61d2c264833913b90a6601a86ad22ae45d40bc875b015e15dc2ba837707020bf40bd87012372132427584f30f061c6c8448377070224348e0835b01ee287c5488b2d05322b621adc9cf137e276414c89f481ef0d6c07b8a130b5627821adca7d141606bcae24339871a1eec80c833885fb2534485899712560a6616c874b174105e61be8178839b1abc380873f0df646f436883c721c601ac45582692ab60fa430681e30397006cb1640f781f203da0dac6af0da60aecb0440f785b203da0bdc6af0cce1af427580952a224ccc34c941b04d105e61c08aa1166e221401a83770ab628ec3a282d911de168cae18a0101ef08bc0bd4035806a018e1c0805716162cc42cd85a30ab628d407c88ee806b0df41c0848b00ae0ddc5988a351616166c01a81ab01f22a6c03188150fa205240bc406395360a64a6c4035961628d407c8a9b05b2268c968875b0aea0ddc2ad8063006a0efc19684f30f2a0a6404a87f31b9a3224406815306b500d62cd80f90e720b644ce89a106ee0e8c250878310221cec42587f7167a00d417e83d9039a17e440481b51bdd018e58580f90e720b643ad83770ef21dfc1df84a110221fdc17e81cb00c603dc0d781491b6d12861c194d88917015c5a94299871e2a6a02bc057053217bc2f886e3075e1dc45b3872e889723c472743fda3360a321efc04314610afe3188516855b0c7c6fe429987be575c02b83df05320ab41d783a51442112c80794af01020afc36f828d09621ac42a2859901ee15dc3a043df855a015c8e795f2860706047de42ad80ae0e941d988d5026e464caf942998532015c371843d11fa0ecc80f86e3264623f42258479054e12aca424299a6261b8c02b843d201e23f2092c1991a8501761c3839310ed015e24580570e3e01743cb843d053217bc2f887192be6049463582ad16ce0f7c5f842ad978a062463441258dc61e5c21e931f27121a5434d852b102e141c9a584bb08ba292460f8c6b17e22e9c627812507f90a66181940680bb1b8c02b93890e321a3c2f882990eca255c22087af13c617bc34a87e500ba169c38f869d0e4e57cc81d90d7055a243413483bf046600141d08271183e30a43e78a5280f3461c13a82791abd015e245807900ae0504a6495f30eb61de42d18505089e4a4c48680f72ab61282303c1a10346349a2a1ce8111263ef2250c6b500c64c2492744219c1633840ac8ece879b12846f8436785520d9c0c981971a4d0d9e69c819d1c710aa66c28e8103223b3a079cb2f15bd01e624586e300ae01e40798367088250dca64952325f6113412e806f026e1ac430a82510cf61c5c38d82a926610d9e24585a301e6015c03c94c902860efc1b186e3088201bc33d8761026e548c3588505089e58542ac876b0c42121c3039570814f029c40740f380ae01e4a64813702f901e602b8779154e015c3ad87790d8603cc1b38079101d0d9e03d80f681e70a9c3ad80570ef21b0c079808101ed09fe208908681ef4c1c0a78365269d015e24580f70dc610f402b94370b0e04dc0a1876b28c60a9c21e84fb08f212ac0e983be81ef09fc1b38b5b01ee2aca1b3c27f00ae2fe4a1b890d01210a460ac89b084ff015c3078c09286e24340c48bd881ef03a403d827e80af15dc02b91bd06ce015c07b860f0aee0a441d383cc85230a440cc919313610f7e1d8878286cf302402b80f70c1e0d9c1eec19f1acd0d9e0cf8291981a365207bc577100d015e2bb875b0aea122c29583670a8e10842d183030dc62f6498f845d08e60a440588f0d055e37747958ef31e523c647878d4f0426125c02b80f707b90a465ec800904021b8c3b4848f055e33046ee8ef31e323c3c1ee80bb01ee0a4202bc0410f62015c40e882d07bd0a4602082908843122c2d186e30aea122c2a1931f06ce151c3ad83030a56117423c847315122ad421083fd1eee06340c78d6710563db2210d003031a063c6d0882b1f7d)) (q (ReplayFast.packedGroup 6 0x3e42533c0791eda3d1c13e8d6694bb1a4c8a54a598da21b9c37f49e1883e10947e240cf819e2782529cb7f063e0c7472a49e193c254fa524c629107111f6068847c948b14142a885530ec222f250bca171bf124a66638de902ca3baa3fbc5510aa61d8420847ef99c60594707412d825a1fba306c69b0fed098e3068a1284a3094413186a0880f0094494840694831c5c38d855292ff38844bf8ff6947b08dc520826894130c7c4b045418a8a1502430c0cb14111fbe54987ef02463692213ca3d10c23fac2138fc68fa31f443148498947b10a451e4a41a53641fc14f4289851229fa504c4a9141128f6211842b1f9d2186212842d1f9515b621484d310c215b2518c5770aea01d2332c6630cc922a65ac88a89443502c5ef42ef9502377c1778df484bf070412f4a1b899e49a21aec35d1615279e321864913cd285e77a816519a1285621487b6821f041408192d1021d15b6214856c941310c427c49f5884a06fe05a81be93db3e742998e7493c3092c99841599bfa3afc0ac8cd293bb050c2bf495f8862528a3e6c95f14e115762ae87cc8c83190454244c1898246aa4e6c73b0cd647ea4dfc52f0a6e39ca452d4751f711d366fc8cd102e63e221dbd2fb0b922f2c2f3432b83d60e4c36085ed05ae1d341db88a528661ff429b832a91431d5445043b78d920e4c16b92652c5d0b2e16583b6937702f442243e1a7e64bec1f0488b9e02336c0a98ec285ff2c7c17f8af287c30f84445806693472fe401649a199ea3e8c0b88e22933b5164259498d96ce55224c2c381121e041a003ca07000e28e2320c6411619257e551800714810a2657382891599255e03a89010c2524567cb8f950a6239c21ebc3d715c9244e48783be91ff14c42978e8891fb1c8c3c248ef9f3e39dc2988fa4811f1cd404743eb87f20faa45bc7590e764dc2416cb5d1059224e23f8f12911705c445b48858eaa0b6c4534877a7f22f7a432c6d3057a543a426ce071e020544761416d99b605b47d1484b97da2e8c0b28b6e8c6b18d45f3484794b2291465b8151191120b66e48cb302b23a92402c82d13751aa640286a91f4520b64e68cbf02ce324a415cf7f1cfa0c847ab481d84f209f47a1481780020c4c3918782902b014c2c7480d8c56436a404c43d14cd201e55c8f6c85232ea41488bee8fef1a4434b844f2a7d1fce298852f1c89158e563856315a51fbe0968a931ba91f9610382111e8d1f4621a941f13c51f365648561158d1eee038806909f11dee3bd85630aba286a3bdca150ac2285a3bac7750ef639ec0c88d7c8ef7064c0cb8d20893b12743bd47b18d9608dc88e449d930a12723bdc9851e451dae3b58edc86070c0c79447158e2a3b8a3bacd331d8e0674718476b9f3e056c70f47159c4a056c7d24041808200ec6c7470f896252e4259443b8876278a352c52d003a51a2345c275040a49a232bc91302162542266c6570302133232bcecb031634da290c77b0eea1caa24ecf290b823c7a1afceb11a9e065c78241879f7a061c750416f952e3422007c34b001e0d7c47f816f029a052ca7e8779004a115417390c70b1a478c38a8721093a49bc9f9449d8e1e5034382416f82de038c1af834b0ef211542c6876b0e2905be007835f029a052ca7e802505ce431c8f1870f281a30dc0ba816f1c850d7e00788ff1ffe003c24e814d029653f401281d706bd12769f987b10d4a05d43454477847625721f8ccbf152a31e20f3cd811cfa0614781400f8696003c0f395750ef1079e007834b07e2079c7d043f18696003c3de81e708ee4f449cd82bb931a0c4a0f3c591089e0fc2054c081186d003e15d94fd06961eec2908347093a02a4007877908aa1634394850d26a22194811814f174a4bfc040888103ce2552054c81b23ae0784aac86570cd6260caaf8265001651e405488fc801f53f43e6844f0d6a003ca3c47cd87e23c947d0816b19e514861a587cd0ef211542c6850d27e614823e6c34b0f7a4fcc57b8fa11f3a146470247bb8e2a3e947ff816f1e510aee1a582ba8f633e8477f93f302d2381238acb330e2a1f342da8aea85770aec3cacb330f9a2bda15dc6af059a57ec1e09157069e0e8426486d32c120aec35e477987b62c542d98ada8ed71c84a39926f069e04020b6c16d1e01127618480ef01c6408c24e43f19562167c57b43ef87e20fbc03994188ed3147470f46c3908e05ac0b78cf48d53201479381671c45171e96985c68c63113c22a84f08c1b0de453e45f98dbe1b2a2e4c0d125f5143e036850e8b8f4984534438992b20e2450445bf951a2bd452e81d1164116ae12083992219169e93787232045166e21b843107a5147e1c783951479145e37b83c0837b06f45aa423594ea08d4560450785460e82031c23f00c513ae34982a2891730e44e741a5834a2bd42b0855d161d0d2e245850682f30d2c0bc44e589d6139403a423984720092283cf271ff2170c7ff44a181c65812245c48b1e5217247fd448b8b7a16fc79142f39c123dfc1798f38890735340ce8e4c88db1a4434b86fe888f20c439743d99d9638240ac8cde878f389467b81651e510e367718cf702b2389219cc3391bb232fc0ac8eae86b733b470c81591dad0d261a4827504f234aa1a4cd2f04ee3aca19cc3391b86054c649433982ca05446564315836a111a041c0cb01050bf674d958d1dbd) (ReplayFast.packedGroup 6 0x20a43e092ff0976077a06cc051000a1a5434e868f01b213b437d8405044609a409dc71f0e4a1c9c38c94ab089103662eb80d880a301440b4813b00a2176436a413b80a204ec0b4d03b131504ee028868f02761a54002872702d2095443683170df21f3c028813b02d209543938317000a30ea0b4c0510276176434a868f264e0f0400285f10bde19cc2fa93d30416168411980050e3e1a5439285f3288a4bec1db892300da0afa09dc25900a2047c3cb86950d1e4c9c002837d15290366002892107aa20ec06c872e823f001434a85ef0d1e17c437f867281b300142f785f115f60362028c5e700a2534c4c54051823e179c0288727172230fc1da8312823f179c594898a80a30ec41d9805081b300142f785f115f9014600286950bde1a3c2f886ff0ce626a201ac5dd122100c66198ba705ea2ffa017c5710069001602880050282036494f80d900a200140178b5b172100be028800501b200d44048695000a1a3c1d986ff000a014406c871f0bde17c438c924907621db43c1400580a20014017803120762882018c02f0e4e00c408f825517f9047e0178106806301449688004805f0144002813d006210f406c80350afd0016028802f000a246c018820b295610f406c86950e4e407c98e811f062e0c4c12a863f2c91047e002835e805f0014018820b00a210f406c871f0e3219444a089dd280626d43c1400580a20364018843d006a047c4ee86c304ba194456f89ff124217c42f98a2702d2106c2bf813727da001408d8921005e2c0c37181b302760ad20b4cbe5173205a4625411f823e212c41b80310d2a1ed406d85f10be6014406c8035144e10f438f869b0e4e1c641ed84bb008611c4065820502f20a62102c71f0d1e1c6427985d327ce1e0a08fc0d9111a00c608f871f0e3200c43c183470409047e49083d5006230f402880d90eca00bc38f87250d3a1a3c2f885f3090e00d432285750aee246c1058233000a15642088923281a03145788271056e0804784943d162a088408f889b24d21e4c19f448780a2036434a87b5090e036a018c0310e3e1c943938719161e1122018c0510d2a1ed406d80d90062246c42580350c060f6a018c0510d2a1ed406d84410efe036438f87250e4e1c6424380350c8a15dc1058313006201ec9f38876890f180c167c3db18d108169688050827708141674051904201441a393cc80a31c7c38c878500a204ec036805901aa21048ce413b81b21c7c38c96430f09014634d87250b1a17bc38f87190f0217c43c2813b1aaa47b411489b501b2168c8ba89fb00a104ee09d80d912420f5434d868f090e168a09dc98b01b21c7c39285f10be622341198553027651648ce413b8e4a1c7c11985530b9624841ea86950d362c9c258897b25ea2b3c45c8b8303122dda06cc71f0e4a1c9c38c80d9116617f406c871f0bde17c438c87810f0a3554114813b23da2b6c4c445fd9602179a167c8351821036634d87250b1a0b3c51485d910961c7c34a879d01b615c42eb86030d1e20dc48d83d101b21be42fe812b0f2d03662bc857b0efe0364480877081b3175c2ec86950d3a1a3c99387af239a0362514ca2916030b3c5804a298bce1c7c2f7868f0be21c643c087851aaa26d411491ed22b213bc028d3211452009c4bd87190e3e1e14279805112a122ce81d8448859f1a6c392858d0e4a46c4459857113161c7c34a879d01b6175c30192fb064e01ac1678be10bfa31a2459c98b00f624841ea871f0d361c645908b2d019a58345c788b30f012cb62f18b2193162c84594c5a12c192c864c594ab0bcd2c5601f803d175921de34a869d0d1e1bfc3d788c4841721dc9fc8bc702b62e2a102c20b040a2fca510d40b14422d7c0af8bc6961f1c7c38c903b2a9e1e12580c7190e3e1e141d883b517212bd61d5836c95db017c02c84fa95d703a41844adb80262b6a573ccff02e231c256fc2590d8518ae34a868f0c561bea095cbf1174e059412c8b74823f047c5ee81211755047e08f812b17612b6e02d80fe90d31a5434786fb077e18ae43486fe858f18ac1634a838c4a19ca424d2c906cd1f96a2c866111d9158e600831f0649128634c8693094115762ae856286bf1a5442482cd27ce592216fc23b05bd062e3f28a8283030d7c0c581811a712b6658b8265171a42740f1491ba7be2d7c5ef817117151b0e5b6891a82db1b0c0b647ad8036004400c823d0f592a367ac8c031d012a161d68366909b21345468a851bb92b36038807306a12b261fb88f4957f11ec8714ab98e024ca437f4893a86e243223fc89308fe37440b98cb8956b17c422a92c49567038c1844ab180ae0052445c0d303d905560aa888a954f0334b21499ba49a266c5344aa38eb615445208553009225ac1c245998b32154a54ac35d16a12a4e70481651e052a065408fec82f71b4c0bd9326945b28b455f4a8f8856108c7ed4a7f8b823e124dcc02b005e38424d0d03d27e64b44082807114890c961928f4e82ab05548fc8eb082ab05544dc417793422a4c0bb81751929058e5478a7f02c605d46e24a9399b605cc7034a8f9d86381c0ae8fa294a752ac033499b94a62dfc73783211ea11f3e39787cf13352a365ed815b1d61019e0338a8995da33040b88ddc950b05546e24a818dca3ff253fce231dc2056c7d14a098242282251ec62b147929c67058ce102e2))) (q (q (ReplayFast.packedGroup 6 0x165400f81e316f5054e59185a10bce29bc08586b915d2077c2d9811702a63934a5592ff0f591ae65918a6f02161d5458884ff09b2137c27994732036431c1fe86b9154228ec89493f30e8a1e3c1c3873929b22e1c81f47f5aab600723edc5950c1a1f6a3e7c511059a46a2378c5110de11f0626e84ed09de13cca48892709fa1e2420886f70616556a3d7d0c707b51eb664f81651b651bd686382a68de30c2c1bd86f10dea24641dd479986f6267a3cbc72b054d1db65fc876c8c37470414e86f884d30e844bb861b04d112862ca872507a6431c12284a102891e4eacd850527221dbc80d478183be1a823b8c55109520a9a3b7c0e9232647cc8e8476d805a1654068930c8d431cac35046a5a4be0dec8e0899f0d43464c153450b83be17fc8c9802c894f137c26c850b05c2009c1bd830b0622154425386a08897137c86382a723ee020435284d90002142c1db802101c6180c0a2844b0ec62aac14d94c48e8f11c4153472f8b2a4684407472b8196473210bc21702f901c62af84f500e2045c21c817c88970f1c22581a1213d1ae626c84df09e60ff43c4825d24fa185630a814510fe22ba30ad55b25fe55644aa43fd8f1201949f9814512960c2e56883c08467042c1fe8c9f02d6059473a8db3014e4bfc071800124de49f41858955076e50bc35c861482a708cc17593d102a51c9e5fc83c6800b00143d64725800a4cb223ec00508f9128600284a08a8300142a040cf800a033a128c00504a1148600285208e3f00148034719800a5812389c0052525074e00281d28df700145be424d800a093237cc00512651b560028a6a88cf00142334293800a0a4a04ec00501391b0e002884e8a53001429446c1800a1fd2350c0051be5020e00280828d3b00143b740af800a02ba2cec0050b391a6e00294848d2b00149a7468f800a20f2328c00512cd039600280e48c8b0014ae14641800a529231fc005267918be00294ec8c57001444b407d800a01f2252c00509490a36002828c8c0700149834297800a0a5a2fec005268117d6002933e8be700149a345f1800a4d122f7c0052531173e00292e2810b001404245cb800a329a2e2c0050d411606002872a8aeb0baca5583c68abf01a40658117054d009e5fc84770686009a032c78924fa0192288c343068a2622285c343068a22ba283c9cb13ae27140e889d48a07340c2888d068a031aec3608b4688b31264048401d803a008c22c8674859f0b3c28044cd96a62d545378b4f14761d1432183311bf5126e5868b1f14da28e42da810b01f236ca243c45525d111de1bd889c823f1c4c08f44499ad235641908d18888f0bfc2af864083631abc11b82bd172a06c2206cb070baa2ce2202c62f169d0ff608590c71c99085e9e8821682df05bcaa84103a25a001406483fc814f2fe4082810327e601a400c850d2036029a1edc3db1a9206340c48d2087b73a5c79043b781024ce2167c2cf10090e3e1ca8385872e27221afc21324d10cfe22a9592856f001415b42eb84660ce212cc2eb109a0964016430597f214142a985510ec210d433d8a4500de4bfa0a9ce35193e054c72642cf831e068c16742f5949a284c1988ae485a30014092933f0672211c2db839514990b3e5738d40856f079c99f826c83e707cc6ec41818b6e16d45234041942e01040c0425388aa406c25b86e70a161a641294181842249a2092c181056e0b3c0928ea8859f060c0c68d2e856f1334781429996aa55545884031963a2a6c0188a34842f08cc01640f5896203d436b821685071b9c129426d9526337a12ec71d11f908cea22823284a72ad44ce4233901e045c9f78118834b16ec0d2422d91860b42105d64f0f3108161968a2c83670b6c14140518aea01420bcc5a90b0105a61be847682770b842e7412b9482103208fc7510459036e38d838481b316cc52f4051948225aa018c38f0935001634d87250b1a03640188051111605e406d812b0062014400281b3027605a408f41b38d2a1a3c119417981b20ecc06c83af01b604ac0288005023f4fa412e8b3281b704ac06c8051000a1a5434d89b510ce10d4258871f0e4a153c34a879d059e036a06cc03101b204e408f412b80620144002871f0e4a15f4a03843317f2156208fc1790061036606c803100a2001434a868f0df606cc5f8888f18d231ac63185c3106103662f7811f000a036208fc0050be217bc3398869023e0dec00286950be217bc339868f0dfe140c38f879d0d3a00c434d87250b2a1f04283411f800a17c42f7867300621a5438f868f0dfe1d1c03787250e4e1c6407e8448806300c4095811f076a094c1d9826c806304ac08f825502760ecc10286950d1e1be401842058256047c028800521a2219a08fc051023e001438f86950d1e1e7437d80db18d231ac2d78830823f04ac0288005023e49243a3412b8416246c095820484bb31a45f885c318c508ce37c81b284170144102813b059a06ca102c051040a04ec36a42058d2a1a3c37f81b3800a111c6348c590b8a2fc2018cc6b000a24841ea87270bde17c443883170062288a06cc5f10ce618ac1e0405181b20b340284169860a09b2028c05102d201440d985db123604ec02841b381b201442ed812a81b3001402880d902d21a3c34a86fb09da101403781798d361c9497f859482d316842eb86950d361c945fc93eb0b2a) (ReplayFast.packedGroup 6 0x4561ea8f6f083a16ec2ec8f771ee60f747bb94d31be23dc42fa93bd29023334247811506661174a298486866710a429880dd023a00ac01e84d3108a15b442187c7021a0ccc0d08f6707563db21eac3d529a60fac40c85d917750faea698df1023a10747b884670b76124c20285f5199a04540b98f750bb23ddc1f58f728927123ca408d67092a3dda233c45d08c2119a20ec5db1eee3dd420e80a31be1119eb068ccc8147067c0ca8d671d764ef4a4080a30e5910760cf8173083a359a225c4151de5111e5fc8e62882b105473181891eed10762fa8ccc882b3ddc0c681831ace3aec07491f3010206ac185814e881b2fe46f84005a7fe4c7c55f86af000910166b3819f1eed0ff62d081ba87d714c44f243b7845223b21acc4931a4908960dc81b700e9080e2b8875b040644f438d88b10f12089438084ed09de13ca112c3590ae2080c3c482250eb644f438d88b1069e00c44c483b686b315c41ac42038ae2197433783eb09fa566c45e820301d20ff2101c571040619bc338865d11ba178c4c3878a87fb48e401843eb8ae215521acc35911850f864ed8391149d013e027917b0a363f821dbc789076a17a21c7cd5f0642349a050c10b01410dd62fe908e85b32fe4407425b8062178a10cc21905b1033e12d80ce86bb1074230862d0c4d0d660229194867347ccac74331897622fc258431b802a49d2183c00108cd0c1601885e08607262448086fe85d7214c29f42d9a606214203cc0791ed90b4e1cd9440856f0adc16989f10c9227ca168c8c925510ade4f589e713d108f6000875b068e49bc3c185770d7908e611e823882ff05fc6ec8cff033236da0bfc2b71a1205fc6e142b7831a060c67e42998ade15cc480426994ba0a8a11ac3031dc508ce4a384b30dae289a116c6b72976472210bcf8d1df2062473641f387761ee41e041ef87d605f20efc1891e09074e2e78090837b17d415341539f7a3c140c48e80828b0fdc44c412d96d62f62087c6ab229219548ac866912b502c6432862f234246da050c7490e2101c616c80f927e90196529884c808324544df89ec8063168401885e7004e471c020864700e24364390806480e347040ef8117101d01062f380270062471c8e085a10f024de437a40318bce009c26c84df2a8651048df9219238e0e6c8fb87f508261312013c5a10bce054c0188027008201c42778505014216dc1eb85ff014e0bd4347859505a21a943ed40a18bce054c013804100e213bc28287cf014e02842ca860d06710286a55858b0e56028428f826d0c5e0e82050c8050b560d8c1c7826c80e3077c28286a100cb1db40be40418bce009c0a98031201e52ac02080652c2a403c22a84dd09b212f403884a7014e019c3b8836323ea427c1df818f22724772038c2350a3e0d74202881f0d4e190c0f740658bce009c80794ab00ca029c1e3406589be01941e340418bce403ca55859700e213745a8900f028e585422a84df09b229b41ca80a1094e1fd454f804115120c1a050ca6d072a58545a5874b0bda2c3480781470f1a029c51c873901f20b5c050919300de02c407487f5153e053c1f4837929b202049fa8811031a140c45340b194da2d2c93d837d03fa27f40f58895125102862a884a92aa206240c68cfa80832d445fc830500822a64aac8b6680e3179c80794ab0e4e1dc2032cbf9054e05f4020c0e3076d009e2d085e702a600c40138071232e1f3c05382eb218e1cac1ed849b0142111a013c5e709be00c40a980410b6a2bcc17f8a5b004e0e540538a1d042e0f8407c831a8083179c02080a70ae901062f38031042e52ac22540318bce00c43ad9279021e168427e84310f82566c3c9850a8063179c2d0803109de13b426e8943045a13cc3c4947329221bdc37986ef0cce145c20a859d03a656b4250869f06fa09a2018c5e702a61684032803103be045c082812d232e028417587f50a3e52ac39582b7100a0f6c1d183a1074a1e2450b827101622c9421f821107d2103c15880290fda010446784251f8502868cb82eb295620141b182b703e60e5452a80f9140d00c62f381530b4201943b284bd0b2e136426f845509e61e24a39901b2956431c9f983fd028a1fd403a866513c6252c4898413040219b411180a116920f041c183a106ee09c481c85d301321a8c28083e9218e4fcc09681470c7200c40de8aaf148616d411941bda31206f42da8af3151628741ac8b18837b1e6c46588cd10fa222443d87d7081a1bac0d388a3017e49a420d87ee80cb49bc93e83470e461c843c4843f00ca06f42af84f4837b406c863861482a70a64282815316aa179c53781bd099a13bc2ff89a114760cc4347859506ea267c352c60d074620b2347d4ab02d117fe3cc858b0de113362f38153053213340de8a6f16aa16840ef85ff134228ec198868f232604441ba899f00320e8c9ff882c8d1f14143cb872e8bff133435281bc899b06f426c84dd201e585401389a10ee247d4185913909990a660a985e70b2e0a645918b5514de06f42ff8799004e1cac3d745ff962228ec053874505ae2e745cf9606804f137c26c8799004e497c1f5d1f7054d054e2d08ac50bce12f40a984ef09da13743e084f315d22c8c3c494910b66111431c8b4f0ea20faa0a9c5a10bce054c27e843124f2566c282879303be13d42ff90a10d1e464c088806b0e76)) (q (ReplayFast.packedGroup 6 0x14e67bf819f1ad1099e133879487f347cc1e04267a37e191c8b585050ebe48649cc85fd0ede1564028841080cb019411b86b5181e099c04a81dd0071047e29c810b0b660fe408f466589e2316c32a465d8002105232bc50d004919562ed80308c9f3e94325ce2502e233da324c14d07a10a060ad8efe8127024c140464382ea30da204c5af23a901d6204823900e9102636b84088c6b15c418245d38b523fea006c00d0d9a174c0358302801b1b34276800c8c5f29742f6873e8c5b1ffc3ea46158a0a41ec2ca85d708d918461fa8ab88bff1a6434980cb01091746a9294250a1a406a253c39924be0ae404585f50799012e02585d08023004425344938022124a12dc01104b508960088224860b0044182423d802208f211cc0110471043e008810e82f700440bd45118022144214cc011053117f600887f4804f0044013430380220c0a018c01100610076008801c8577004415d45ed802218422f3c0110cc9178e0088a30880f004420345e1802226122e9c01112ad003e008800e89cb004427245ab80222f322cec011120915fe00888ae8aef0044461456d802227da06dc01101b5091600882448abf004447345578022517a2aac0110e6514de008870a8a67004435e413b802204ea1cfc011073d037e00880de8a17004438144f98022269a27ac01110e513ce008899e897f00444cc4467802226421fac01113110f6e008898287a300444c04393802225b21acc011284509be008826e858700444a942bd8022252a140c011127d09fe0088934845b004485c4075802224b2032c0110585017e008890e80b70044484405980222402024c01111f5011600888f88087004433a40258022009201cc01100e9005e00884f280270194354401180b2012400883d1002609fc01c850b045a010c14085db009201142a88931002e017c56d83e912a2167c4bf404387ea00e6009804900861314024804507a215444b780490022004c02c8039045a09fc1e880450b6a24e44b1859f00b6176c47f8fdf0a6e3a5202dc3d10092010c02283db0fe614bc298818d1a3900e60098049008a0f442a8803908ce016c2da85a912f9016e4b285af12e1004e024804507a2154401c805b00b2017c1ac81bb09f2004c15e849d12c90af62d985a91279004e02c805f00720d6427c805b0376012402283d10aa20af40d78965002624f21acc393097e0fd2009c3d10092004c0088043008a3f841ac85330216363c04f8191033a3b4c2b6814f0732235a1c9c4bf00be00e402c839309ea012402283d10aa2004c0088043126224ec4b483590986364c04f8191033a237c76b91790732053a25fc049008a0f442a8896f0b6625321c9c049008a0f442a8896f23621c849dc80130022053c1c983f587a215da1c9c049008a0f442a8855707250f4602c804900220fd425f822d07a112fe02d805f0b0e1a1c2bf43d187a20fd4a728393097e25341fa805f00b653942c1801300224ee40a78adb0092010c022917b06b2525432b80f9121512fe02180450bba0a9a1e8c03900b60124021805f097e131432780150b06263c3da86dd007200541e843f58502016c02c81bb0bba17641fa8011012e005c02f83e908bd0fd60228043054e016c02c8049008606ec2ee84b30d0224ba1e8c96911d615544a2439387a2253c2d98970857b01240228f151c9a3c8433c91308503010c02282a681e71d8c31540478312350a01cc0f3123a010c2d588f304760df413d89b707261d3c0b48635129a2f9c16688d10dc6016c02c80470072011404f85b724ee232c444965d132e157c45a916d195634441fa863904260424577906b037634ea079c2bd0026004449588f3059a053c0a480f3074212fc36789970502247431c962481e7011c021804501e515de02480450aeb3fec2d28fe4857b08dc15e86d3233115b602480451f5a39f42998fb4880b0484202455f91e6265c0f5891c8aab027c0248043235909a636982688a3f124468f450b80b60164021804503760a9a281c52106c1134e4d1817c899b0e641d693bd162e2e3425b44b18ea622d2256c5050eb61fe2253c0ef1836053a250cd45031a062468d449b9e0a3b3c0c18fbc8663424419844938002260c2c044678086012413f864b15d9118635a85f0888716442c78697088511763bd8ff8889711844dd44479e16362c0c28e84885f3b2c1d38eae80fb3be475f81831f1900de03e80368693031c0f6417f901e2fe40bf416b9d5e3b040b3816b1b8632b45fc841c81e70d24079441d8bea203a20ad23925921d7c2fe437586ea1524928411182662fe408882e5062510360b28d0c880b081c190896087d710a409787b2822b17d40aa40a3882a3bcc08a8e631eee067c0d08d671eda17d40518ccd1be205c41d38f6887bb1d6c3c2900b11590456099811503760f741d38f6d29063aec06381971acd0f767b494831d7603840ad8df0879b099458b8b8d0f610386070932e822b045473183cd08190f5621f89e2879b0f347ba815d1d76112c08a94831cc50f361e68f730bb2112a1e6c1151cc601142ad80311eee0f342fa8d6707aa066475d43d5ac1a53944ba43cd822a398c022855b00620f54a4183cc87ab111c08ac11508950cceaad8233288d045608a8ad71d750456202841d277a520424385f5290212b41ea8f6f085e107408a948928a5) (q (ReplayFast.packedGroup 6 0x81a020c2250016177c2188437036e0ae4020801b075a29ec02490650a121fac38b830d01c101261d683b30016008496494fd0092433c81593c3002101062aa82bd0bbd002e0608041001617641d681810fc217dc07041818182010400585d90bb6006c15c83b3075a1d0407094412742442420a912d00aa098c34084172ab60d9a070c1b70036041415c83b3076a0eb40a281f3049628e2060c041036e006c08282b907660eb406093a104aa0712060c2b9008206dc00d810507660eb4060940d258e51040e240c1808203040e592c91509030615c8041036e006c08283b3075a095406087170f420712060c01b043e010400585db036e0ecc069830d155a12cc02fc28d0041012614982568083002c2ec85db00360ae41d980d3075a4f2c1238a7b0082017c06081f70e3a0ba491c85532852038437390270092087c5a6404987660eb42ed93cb03ee0ba4070804901a60ae412384b70d320dc437381b707fa54f2070c3b3075a4f2c02f80c100160ae453d80410bb207dc17492390aa650a438e924301a6091c0db801b020a0ed4164830d01c206048cb8a3a830307cc0d081a3166a33ea02fc05f01831c8c0fb405f83ee09fc1d683b3279601049e1804507a20f4c2d080d3075a0ecc9e180970bb201042a792c90572002c12385db248606dc00d8105076a017c1f183ef01c212cc06081810342068c1f0851f1a3906060608395030107de1d687ea80831ca4020400b87660eb40058729053601062c4836e8017089c11280d3036e23b433a801b05720ecc1d680410cb20a6c9e5902b0fd607dc0f1872305d218dc00587df00f6009214dc2270572034c02083ad221206dc47686750bb2176c00d8105076a0c82020c0d3044e06dc47686750bb2176c00d810505720ecc1da83ad00820a6c964948320ca0dbc190c14505df3e047058fb71f523ebc7d9812f0a360f142a58fbc85370ecc01080410bb2034c11381b711da0ae42ed83b3075a0b3433982ef0536095e2a8801b14de095c2da857485df010415c905101a6089c0db88ed0bb60ecc1d6867305260a6e123902b047612cc370858b0d110a4e15c83b5075a051454640fb81f63a02020c2b901a6089c0db88ed0bb2176c00d83b3075a51049d09243225a4b24020828d8d02098a12bc86b1409010602082fe84973e047db87671f7d081e02a81772c1a081a106c36f05d248e2103cac903b507ce177890683b73b3c0ad8e0a838b00845648ce102e2382a0c1c1991b09006e15c81b707660ed41d68111003652bc97f830f04aa227418987230f4204360a280c18cce19a40b8807599be31d40cf8c98803704341d68567076a0ecc08882b9036e034c00d80c101fe006405281450551006e0698111028a0aa496380a50036006407f8313061e2c1439181c504ae01d40c141c58e521c8c2cc85fa83071d8c00085f3057504361d687a10f461c84a9540fb86423d62070cf8d212a29cc51c40dd87660082060c5a7102e076c02d40bf89561be42ff84a481731d6c0178784816711044f140839e5202e467b4021804201540598f0080ab0a4c2fa802119b602ec7b480c11cee3e941d6824a80430a4c02a85bb01c23e7c7d285c11f36008420c841f040e020a010c0e11f3e01547d285c11f36032c2de8fa30b863c0406088ef0b7639dc0f98e07023a00ac01e80bf2b7a10dc2398c7d0042020ca2983c30f52123c4198f98817f03847cf80551f4a17047cd91a10b7a3e8c2e18f01018223bc2dd8e770306123c25484ab1f32154406e83ff07f6189c30b83c31f2611cc19893d9017e1aac1468ec281bb038406088ef1f3e39dc0f98e0701ba0474015803d104a208c3df885d01f615ac0868f7b066e1ea20c1c0c11cee52041064021886e0804010813f0071015607080c111de030473b8055021a35dc61b819d0305043623780c10c5239da02ac05501c23e7c0608e7703e6381c06e811d005600f47bd84051ea604343db8863141214641ab8f911f4600c47d295b1032a031c14d91f71d8504367bd80e11f3e030473b81f31c0e04740108f932b7a15a442e885f0f861efc54e832f266d01560708f9f018239dc0f98e0701ba047402a8429084a10b420f83c91f363e4c7d38f99002617b47bd81c5021a1f2c3e2880b0f7e19e48b08aff0aca0cf233cd427156e11cc0bb41c5818239dc19081c51ea518a67d283ab0495060e1d58f9081c3060c07080c103e61764ad885f502ed0a4e06095b081c3030414980e088df07cc2fa80668527030448680c72b610a360608e7729024ef42558fa50df2092e0d08f9083e7030473b81f3017e3b0a10ac5db237908360ca8ec283e7534c0c1c0c101c339dc78081891f4902ce05c80b319b503060608f011f4a56fc0c18ec323ea07ca060c0e11f4a08346bb81990181083670385f518260302103c4a91f310306a418ec280433dec10680211e6d02fe0ca8fa48167030405f80b31f363da46bb94450d6a11bc12584a5051a5002010cf7b040e084410a8f531ed23e9c149802126110f2620f84251f320f247c944a386861e9c18844758eb21d842c141c58792528423a945b0c52071425185c48ceb089c11646718bb22432337c1730cd338246d4819f1a01199e7c78e6f033e35c20f3c66703ce06240c68c990bea34620f3c1e70bea337a333cf031c8232dc0cf85f51a85) (ReplayFast.packedGroup 6 0x57b406e845c82d706dc23385a10bbd04ee004807b2c1a033411d943d00a203ec30694d308ee0e6498185f5001e078c012827f07ca53f48d894ab11ee1e5408d80d3814626e407280d31fe63d846cf812b885206fa072cfd11ebe36647f68423037d034e2e08f5d1f9a27d46ca408f9f0e29fc7c64051827e0eac110922906a1003e00480cd0476003c81888c4801f13cc004960d028223dc066867129fa00d4130800f05f200e2026c22304dd003e0ea80448013003c026823b181e2e3413284f30296423c028858d01ca09fc2bd857903aa08942f28009054d01462798107001e013411d95ef181e25e413294770b1201442ec83c110ae1ddc987877d1699014611d8265171a303c072400f801e08ec4bc826503860db41d5823b12f2099400781c306e6220c033400f809a014400783c080a309949e59229219e2b64111958e809f28742da8a3a801f08ec026825d06e604ac00785df0b2e09943c482230c7205acaf78c0f12f20d4c08391e3036e089426681b929061fec9de822d0bce23b4028804f0d022b2a027c207011e013c56a84ff15c2284c4ec8a4d035a1ce4069408f826a04ec56a84450986023c58c413b8b6616d4574412b801e013411d95ef162e25e4132878904ba088c1b98107099a520c18c81e3230a008ca7490d12501003e026813b0f1209944bc823b001e070c57a400f827601343c4826512f208ec60795ef02d601340eb81c304760dcc8fa825b09e204ac00741d78476303c01885a2827725e41328223087e08ecaf7867702d6303c09d8225294504ee12d84f10b4658540074107809a041caa6804d29a65252026c1d7009a227411d813b0e460dcca6983c083af08ec09d872306e60134140823b02761c8c1b991e3009a0f049de87212bde303c5c68b1703ae09ac25d81db12bd075e11d813b0e460dcc02683c1290609944bc831923c64ef4051827d040a00840eb820916861c846078b8d03ee16342d185d907de00a421382b517de05c45d4426b847657bc6078b8d0cca16320ebc23b02761c8c1b991e3009a0f049de826512f257bc13582231dfa5194259868105ea09f209dc1d705be04ea140c7fb0781075e5c6954d04ca075c315827fa0620f442c494fc84fb008466981711bf907c65a88a6914c628dc5958a2b0c1226f209dc04d113a09944bc8b17047657bc18c809b131a013444e826512f22c5c11d95ef0632026c339802119f205c4713404d847625e413281c306da0dcc8fa83ab23c6013409d8bbf03dd01361328979162e08ec60795ef02d6215c0e1836d06e601348fa876304fa07c4a3b855084fb05ac1328979162e08ec60795ef10ae070c1b68373009a1d8c8f183ab23ea0a9c0f791df177e114c0eb8044809b070c8f193030756026c3b0827d02864aac026863284fb096c020413b8002180c1538081027505fe8fb91df08e201b45b4416b962e0e6c0b5416faaa22a5c67d818902dd05ae86990ce81cb13cc0a590310b4653f42c680250e361c840eb80e502ed05460b5817f02a20a0212bc0c9167509560718ab30b61094e01c834308ed083610695cc848f117c55442278a72399a10cc3ab20f1083628c8d96835b29bc5918ae9168a2804085809f0359081e1038aae830b31d464c8185196d081e5528ac51486274c2358aba840755841f484370bbd01662bc857b00b2080c2ec916b0bae1c04a2b8865236507de06180bb19dd03de30280f7096907ce4f08fd108363f8a055c0ab0da202120edc1050b19073e7ab8f6b04ee36020e2c2cd06f6041a00dc13f003506063c78884817b02f41ae4175a01e094a09dc37f027501160228648806f190401b410f8a6a043a082c5d70ca903ee1dc800b0775038601f868a81a71e341954055871e35ba020c5a3001d006e0a08bc2801701041d983ad2486034c00581ed00820ecc1da83ad01c20ecc02a801b10d6281a070c3130e461e82020c0410766015400580d3075a07b407082b9028a076c9de854281c3034c02083b300360eb415c82470a860e1453740dd9c460bc47c540c194963ef200dc00b01a607b400d405b8ac62a3200dc3b3076a0eb402d801b2796030454682b914f50306a41820c80370ae402d83b5075a3e041d9802100b6006c1d983b5075a030407082f11415030600d80c100b60eb416d80dd01f6079408240fb81f6520c0ad8ece820b0bc4155815b22c6204c16681cf1469037602d83b3076a0eb407040c180b60ecc1da83ad0182037424580e18432044407d40c180b60ed41d68f8080b70ecc06983b5075a016c15c80c100420384a419239003203ac052836f1e9e3afc6b7835504fa273a070c3ad076a0ecc02d82b901820c9473640c194f641449e5910900bb017444c405b8572006c02d82f101b9016e18e831f07660ed41d6805b08ee4f2c4ac8a7b0722270495e94831cbd016e1c38391139d01262f387890a8e52da00dc01b0083002c069889e80370eb47058db5076a0ab2005c1b700360ae406983b5075a002c94282c900b609743f58145020a034c02d8789057a19d447682ee80170b2400582cd00360ae41d983b5075a0894020856f2592012406093cb219e1ca417484be818306dc00d810505720ecc1d681450042382c0ba8fba80934424921801520a2266a020c00b075a0d040db800b0bbe119c15c801b020a0ecc1d680412796))))) (q (q (q (ReplayFast.packedGroup 6 0x539402e960d00921b8c2cb901f29fa080c03e80b7048e53940248597203e578c03e805d0dc602dc2b9856f005a534ca40908b01121a5c34f94fd2c1a566c2cf800b002206e411284690166088c15181c9008a21bc3e683a1028a16dc452407da9fa407c28288c10aa24be42ef405d805a539412d903b00ba04142e48c1c80bb0124a72805d288a0a9a02ec05d005a17942c5825b20760124acd82a72c2a1b8c03e8297095e1a6c0488237093247da03ec6e3090e1c3ca57845880bb00b42f2858b04b60124acd903b0dc60a9c08191cd23be024428784990db21b2a016c0492b365394282901b20f61654082869100ba00c42b783cb005a270c081880e805b1b8c03e841d005901f696880af00021d84145405d8a0a165434886e320f6406c024959b0bb22304520855112060414005860f181206544d840498dc6097c28281cf2036191c03e94e504b2165422d945517f20414099800b052248e40758049003e57a42ec86970d3e29bc0dc826b0a9a115c1518b8d06fa0e9c02e828907b2046c5bc426b8a121a5421a88ed0e82196c45e4049826614142ca901b09fa1484a0e8435117a06e4024426189e60e9c815425980fa5394371825f0a0a073c80d8647020a2fe456286ed09862ba203ec6e304be14140e7901b0b2a116c0828bf904c209ac018863504b215cc847854901d60574281807d0b6e130c7f9407d85ea01f2135cbf90dc6097c08281cf0a0a406ca7282610b2a116ca2a923901d6002c148863904de1d3c1ca826b1596428c21088cb075621f40ac85d515ba12b41eb847705e909be526826b8b6e130c1ad4261a9ca14140e7901b0b2a116c5fc8aa50b6e476ca2a838c84bf539480f907b29064c4c17d919284bb0df427941cfa9064c4c12d41c18382073a120c4410e7908860ca81991a45086e46c880e841748e41fc405780ae15f2104c0d50e4a1154a4b40a7a7ee029a103d1c702ff46fc36d84552a8617f40bf81f5928e127c26241e383ea0a7a030c0ef00c1077614f82c507aa20320ebc7a121fa1c8402940378dbe00da038c14900e1075600a825a838b4bfc1894143808204c40e28305093a1e52098c2cd038a0b840208a5d06e61c04000903b0626515c43f828504920c52020d25f02620b8410580410626050c3a3954c8287002c1d5862f20f10106020806f25fe13ca020c04102720fd48de4041a4be01048e0813104160a9a020c1d50262050c27084dd09b6075c01c81390081075e17081d683b30d141a1803883af492425141d585c20e6c9d4827b24c603ec38493bf0e421a7c1a280390b360912098c2e104760dcc098887912ba077406884e525f5070e018908a80c3038c03082210625070640e8d5b04ea358a098c34501f6070412085ff06d60d1423b81310272203a0e0c2e124be070498183450621070617081c106e6050c1a284770272145c1858e030a5215420e0c2e106e647d4098889c835b020429685508083135c26e804082870b840d6902305c206b41898143062e088429b41bf82de059c0b88c96835b04f40d6853705c2454c25141ada2a6071208ac115101d062e299870082d75734246824682c32fe40ab4051827e01420aec62b0bfa124a0add4e508aa168435893b9236243a431e84d5091253f403d80f107ce17c427a83cf047e503209dc6e30f7504a600580a2823712542488d7881cb05840ae8c9481a734d40cf8e3280f31a34275405180f20144b0688f7019a0ff407280d306b21ad417c85de81cb01e402888f72c1a034c233405181ca01e43fd83b1075604a40289483250a04341d881018016005a07bcba917de05c401040e580f20ec42fa8051277901e608d85f50236034c1ac83b10756002c07b80792952056a03cc00b0756040414f902b00f20392080c11b019a040406983590762002c12f83510cc64f4a07bc11b019a04042b683ab02760c640e080f706cd04ee1d883ab2056002c09d8021053e01e65648079091504ee1d592850253034c1a84101823604a406983b1154e002c08083b1075640ac01093cd0275056ea788acc827749345d4815b13610406066821508ce025c00c810102c504a608d8aa70762002c094870120d60fd4110938e8253046c553857706c1046e0698351076201441d5800b279a039458b92cf29e22b2421040d381a60ec4010821b044201ac1d883ab10ae002ca1e85f5047608dc09440d3869a086c1d883ab0016046c81580d3281a0084094ca670915046e1a883b110ad03961d8802081a70ec41d5800b0442086c2c2851280ab520404095af2039014600583ab0799008e5a881352129005e004823b001e008c09480cd287a583402893cb245203ec5e089cd002d0146004823b001e008c09480cd287a0eac3c4822306d2534c811947307324c0ca41960d0bea18340b5858d11ee1134a55811b01a6008405189b900aa0394028819f08523a4a069c0d324062bda094c37106e60eac12e402389e60024066823b287a008c03781d511ee0024b0680cd0c1a09fc8d840238296008a06ed0950c1e2d42028c0210146062c4dc805500a23e347b08205037d01566c68d6f1b320154686851b05e2280a028cb43016a067c6da82c1025249a2011c009019a08eca1e80512c1a03eca69847707324c0c2fa800f0276008c0ec816b11ee43443ca848502360fb401080d3000a) (ReplayFast.packedGroup 6 0x1f9c1c5828703d648645a54201a37e2c7a087c39b021d07fe1d280a283e300041ba41e98b5e4b52089d1c5021f0d049d09441021e17640898706821f510408791092742041401887a1250a07240c0955b082e002c0e5868103fe079e5338506821f043c9638030823f047c58e41df8e8e05f208fca6913f22b8c08f8b46839321240924187877a4ef453341818e460e6c3f5411f83d61b1408f415782ae06e4413415783da1a742ec815682ff3b8c75081911b3d055e09c92ff0b1d03961a380fa812f38e40d08ee280ff03940ab80cd012e01fc2c8417b9dc638e40cf8d3881cb03946234047833e011a0b4c21d240a42042f7414d95360b6c534413f8942111a09ac657092504c604580c5079902a630180a9029d048e24d8235031e066c75841138226477c5f5411b941628e450c81d1140d001e0038a0a821f470496385e881cb03946e28173195d040e0818b370b522c8a081c5af0b6a2c4a05fc0bf0c3503ae9858d4281af1cdc3bc404380c6171438c8243047e010a064c4ff0e6a060205bd179023635ec24b8faa816742143ae817e811b0e8407d4089874e0082041cad3158e29e40e88a4680d70834ae687691fa1006e09f89d10035018e00f80190c06010a01fc37d007d01761cc837d011500fe080825a80470b745a9400d801a141401f8023039e1f4c02e85512b3617f4016825b00fa002c0dc81b7074e0ec4082808d0e0210d44f187f714ba549c9de892480bb00fc0e7800d0aa201749d0803f004600b4a72825b01f601f4b0694d3001606e40db83b7020a1c042e38a7080bb00fc006825b039e017401183a1007e0034016825b039e534c0db83ab25be0c4c3f4924d004100fe006850520f6165401886c300162e34016907b0c8e041428285950d2e1a44006803100161bfc1d383b1007e566c046403f805a008c282907b0b2a191c08286970d220034018800b0dfe171c1d386c3004f2fe42104023801a4314011907b205613cc1d380268047003412d80230296003491c807c8047052c862800d004e4cbc0e781b9036e1544011847704a60dec20082450431008e00694e5218a009cb068169001a431401381cf0aa200b41a981050016566c0288023086a5394a2985050aa6290446086b31505008e3808022801b53942828571001a00fc3b0825d039e052c0a68559132a0b9c34a80890e8100fe006825d007e152438b800d218a0d4c2b9856f0ae200b4a7285052076052c035908b203e12fc34886970796020c2ee800b290258340dc822504a601442368063278e04d40f8874c810753942f285c9010604d4271406b801a0df42c585d9001a4314082903b007e151439183530ae615bc2b8802d29ca478c059830b016e04c403540b786a604d4402944525f612cc5df86e10df60c5a059c2cd17ee04d4402403f801a15bc2b885050c5609740a6803f0e261a54008836929fa03ec2ec8bbf07260ef201fc571001a1d04a7281cf0296053401f840701130df4326403f8a0a073c2ac8571001a1d0438e862b218a15bc208903529fa04142ec806b06fa478c01f406b8ae615bc14c850b25fa0c2a01fc6e1213900362b785050bfa00343af90852432191c2089313145e1942006c5fd0ae615bc2b8850500d6022414c8615039e15640068411021e07a43a08081007d003604485730d5e0032044c571005a02da035c571005a1d8403580b70ae615bc14c8089211604142ec850b0cfe0f04995817a81131a4434b846d23720c0c01a82290a2d01ae2a287610ae615bc2b8802d011202cc1d083a5016e035c30a86d30c2201ac8e680c9020a422c34f89ab23710326285821d04d102de5348b51220e2a6a059c5490ae200b40468299077e17742ec846d211502365348b51220e04d406040898a8a1d842b9856f0ae200b41d183af0112171c0a280d70c2a1b4c1638b890c21022643a83b10746152484f83b1074602340f3408389da13bc84586970d3e1a44a7e901f0a0a01f42b983f50112020c391861325f21562044c6970d3e020c8dc83d514c1020e2ce8b3b043e0afc39181c880bb1f4c2ec95e28093031ca408bd0808b01140c38f28808b06840c78e4e807f004434a402d8dc60114348908b00ba1764024959b005a00fc2b9856f0d1a1a4c02d86890e8219cc904828508ea18dc205801080b70204153403f805a0114348805d2076422c2ec868d020a539401f832717b22ea41288167004100fe01680450d22017481d908b0bb215cc2b781050d1a0124a7285bb0a560224041848f0dce51c402d8a3f04ae00a47498ca11d0e397c7278201151e00fc62a844a810700b4022869100ba422c2ec8049239e0a9a02dc68d0dce51c43dc80c9147e095c1c9820115f2016c0418a9d1c4a06847054083807a1f240598ff3010651b47ec40b38342077a044c02d008a1a4402e903b21161764082809080bb0114348908b020a00b4024959b29ca14142dd852b0aa6154401894532c1a534c02e800b181200f42138029014620045d48c0903ee2a04091851b15521edc109891e80bb1a3434986910dc61a245414045805a0124acd86e329ca141402e960d008a230452085530aa201f408294d328a65474541808929a6247c57d80b30dca04a2059ce1b1f9a146c7f6408995520b8c7fe8e270a363f6a022c045005a017402485d9203e52043ee4045805a)) (q (ReplayFast.packedGroup 6 0x96c1bd94d309e5041e58e85b50eaa024c4fc92a51192215459881791615024e58e85b5020e2a6c16888550125041e92f80d981422c7451a8b0b05ae0e542da878d02161d5427f873924fe03645a389f90d0a041c0f290ef0ffa1ffc44888c90d06083a083c7590eaa299431b8b3d07e6236c17540a1872a2c742da8b51020e28d405087ff11920492083c10716a2497c16e4107963a2d444fc85b50eaa4a94464810b10aa49c458540d985ae16d43c6810b0eaa4a9446487ff10aa2284469853f167a27bc5a340938ffe29a45858b1d02f22cc427f810b0eaa0d4c1c382db0126145454a8329167a0794196810715c616cc06c410794d22c740858755225e2d4c2da853b0a7e156c1f988b704662d1c30c866d0cd6083206cc7ff0a2a079442a810b0eaa13fc06c80930a7e2d1c59e83f30c15008e5348353163a1584011814905b6042c3aa81070a7a0fcc08b89f9045e148c04c809f098a2b8a08bc38702161d0c139809903ca06a43168514820f16a41c3810b10a6216c80b87d91006458c0d981a90a2a27e4115809903ca0ae45c040e781ce0b4c8978a9481cf044c073875d073a047a073c79d24321b7408f40c9a50a0e745348a9b13f202cc57180c905ee2cc2064c00d0191033e36d81f48173017c07d4007800e28ea056c477074102162b881c2806315c4018405f874a002c042815500be0b64426408580160e94042825b2076019c35485a1064d02163dc82cd074a0ea400580850026019c35480cf015a4c4c24e8795218e4c4c3c4876f0c4222b2056c00b054d021600587b917f20a9a02fc2952819014e81d849c808703ec09183be805f00bc1d890d12492187c05c401d8b662c8a002c48501ce001409981bb018e00740e481071f72366c0cb8ede803b001409981bb018e4344924898717f2039c00e804300a61e543b585c10159014e021800507564344924813306b2261c5fc848528e6014c08b83dd02d5010eaf98120803b00145fc80e70e29001607390d1001606940a880532be6168c38d87290e42007428685f30086021402f8005049d017e13083ab0626048400e800b01ba05d4a74805e810b010c0a895f30242014c38d81a507561c843c2879504c2039c286801d0b464344005824f08f6120411c85f1096616a42d680828087054402985a3089e069400580c70d6a02140214151890a05420b1d3f702c5069607381c9090a03ec5538bf481cf12141d383b10452039c0dd81ed026657cc124805328e609840eb8795034a17d41c682518b5216bc2df4249a1fa3ffcaba80d681cf57cc034811700d20e9c242824901fe039c029870c8493031c24282490e42014c0694249819a031c11483b1074e121462387a100a651cc0d28794842703b440a41a58eea0aa410981a4839357cc02985a304920722127c239181d0926227800b018e17d435a8b170085021634c85f5074e303a021c7210e36171404282c30085091e029850d2be604640be4097812e3b3a122c479017d090ea69932f0032039c80d95e8847f51f40ae40dd8e021e2406e4233a18e236480d412590b24ad45a84123824a0e940058123218e0112092c125074a002c02241258a0a0e9400582330b2a403c22d90f3024908d68c9931311021272119c3a500160df458d870684530484007802f1125084e2d78ee30327064c75041578d261a341504121801e4b3208ec121023a37e203fc9b31f79003e00781b90bb21774006815728f601fc02a82330666084c97d820308be1a045524213a36203c40a7830908a1061e8cb8131958a167c588407fa77201fa007c00b001d01ce03985d9001606e41d8805103b215bc0ab800f02c605dc084c3092c1a03c48d840dfa32e2ba203ac66f00e901ce4888073043e164a061c1a10c1d01ce028800100e60ec40a0929f04520eac09880df018644248df924b258e299a061c9490185037e06f92632496061a061c141253e028c3808fb31f7e201c1ba80c30856084c5348e81007a4a7c051810911ee238467041318146000438093a102623ecc7df880706ea030c215821314d223944748e8102120aca098c001028a498c83c82e10a824ef4a568681138a0e541f04073846a0ec40a0929f075604c411a8141047e01cc1a68586847f178c53b4235828206ec1a39436845311040a0877f0b0d088616681b70fca1c0210fc34700a108662d18176801f0df4007420d844a096a100c64724321dba0e7d3650f39054e1cd8112808b01140a941519d3a3ffc0ca8ee0821f00342c14107820e34d40cd8d7e820f068c0cc8ec881a70bf411080d28193486408f40938bd60322012c6b5244a024c012402d8b46164200bc10f13fa29b41c881eb04762d549d7874f1196233444487ab005a553412481471682536c5a58017166606bc2d785b92a062b941278ac0802f07ac01682ab002e55341be8107281a073c153402d94da27f41c8810f16aa4ebc46487ff03d60df41558a3905ae080400b8009281a00b40a8800d041900b62da802d163d08361c88b1f218e042c87782771a49005e1be801684032ccc00b8408821f27f4536839103d60aac0c0837d021e0e6c59980170f4a06bc78185ad15c907ae4fe81eb153e29b40a4822f0d7e13dc5aa41eb93fa1afc54f8a6d029208bc0d988110ffe0b6c1c581eb04ee027c877820115c907ae11781b31026) (q (ReplayFast.packedGroup 6 0xd7c7954071808e032c0188057014a029c05a8c1703fe00ec58d83a3042e0844727803d198202ec79482af006230742cb8af907060ddc791849d0a622a4450f80711429032e05380a5183a02d41d1803b141e03c407783830062048c0528047014e0ddc2cb80cb0b9e02fc24e80d39522287c0388af6817f10fc05f40cb81221e2421e80bf8196091409240b58e0e00ec58d8044806302940538031020a307202dca0f23420322018c0a5008e029c01d8031060a15ec09b80690bca01140f782a70b16017c11b829d01221a2414240318076029c02380a52ab60c142f28589016a024405f80310b9e509402d8010817f029c02380a5060a02d40488241021d02d601d82b900be0732052d3f30075011e023829300760534074871923ea0efc0a8815b0741011e149814d014e00ec05a906d074602c4052816f017e05940c2804707e102fe05f8047090502fe075826c814b02048ef81a5014902d6149803b077e0a9c055c14d017e0a340d9815523bd029e01d809b95d606f2023c047031e068c687403b814e026c010803b01560e9c05a8d390336361205ac19903463b3a01dc0ab01a601440d5809b01c23af47608d370076002c114842f1d723b6c0ce8279042202d471a82b1207a04cc3f88dc3042a00ac1f58ed681c3026c01080ab074e02f67de81971b3d02ae05e809b0042031c0a683a7016202aa05ec05101a6031c33880bd0bea1e2404d8021074e04a4121838d0842056419a819b034204bc6e28caf1c7200ac05d8133042a179c30e842901c23ad410e933b03f502f62fa809b00420e9c06380bd03760d24099838d1326108205ec09b004204a400583a701a6031c33880510b76176c0db824303ee0e3421081590c3a0cd4148819b025e10a46e28caf0056038475a827308763b5476884910a5e02f2069c0d3018e20ba069c09b01a608a401040d3aaea163c83d859119ba1c6c390800527ee1a4434f86970f3a1b542ef847d01a6061c512408d83520232066c05101f5026e053805101360a4c1bb80cd036e079407d81750e4206441d040cd800a029a04dc0a7000a06e4005837702c617f40ba871b0e42143428286d50472026c30685f50b2203342ed8bfa813705d439093f7171a099458b85910d12176c18c80f70136041a0bac2a10b29058e007800b00a20ddca398163053e16520b1c37702c50336066860d0b2a1c84282871b0daa12f400593b90436130c13180a302ea1b9423189ac843729d41bc8a10814f029c15188152be6086c2fa824711550a8e151880f04b6003492842a38bea134a150c58f053f1b0c5c6429b809604c214cc00d01bd08361f985a51d3215d20edc237051a076c104820c80471f8c01140a18dc6028211ac6e3046908861108022805f1b8c01742098412008a00dc6e300350106020802281371b8c04d41438286008a0eec1dd0045062e0c5802280b301640114297ab22008a055c0ab004502c60588022847b08f401142958a22008a05cc6e301710a4e1668022851f1b8c15b41b18362008a146c86500450a2e55c8022850f194c01142858dc6559a140ca59004509fe52e802284f71b8c43042778dc628ca13ad0cd004509ce37187d084df1b8c45f426b8e3e008a134c46d0045097e4ae802284b31b8caf341b5836a008a12bd50f0045094e37194a2849f1b8c35942498aee008a117d1b9004508ae2af8022841f1b8c147420d8992008a100c4f9004507d69bc802283db582401141e58fd2008a0edc6450045075eb08802283931b8ca8e41c387ea008a0d9d511004506a68b58022834b45cc0114191a1b2008a0c0c6e30cf505e6330802282d7197c011415b8da6008a0aac6d1004505463678022829b1abc01141498d5a008a092c6e309f5047e2738022822f1b8c33e41078dc619ca073c4dd004503663808022805b1154016401b8282006a064c50d03b5011e0d0804680830dec02040b98ede431a050d285073644bc3ab82010a0a1f4c90c85590bfa238a025c5a102b6012a049c0b9078101761be84a68047008c049805d004616bc2d68b53237e2b8a02ec0a116a6008c28280c915c61b1c534800d0e9e0e548218b311196232441f87ff00ba165434f8697089e18c455e84c11dae463492b8fb1013206444fc805f07320a8c0a6893680bb02845a980c915c61b1c5349043118e405c011800d072a051c06c89f900ba2a6c16e925316a2008c3ad83770a0a17f49268001073e180c84582b9004a168a02ec0d913f2051c0508b5301922b8c3638a69208623343eb8023001a2cc41ca81af034e026402e40d9828e008c0068b3101422d4c534874f01921ba457140c9819227e40508b5300465854280901f0b2e403c0a38a69001a0e548218b31119a06bc3eb81a701320cfc25e81e88193008c807814701422d4cb0a8b470e964a9446687d7119622241cb8501203e165c534800d09622cc41f981af034e026425984bd25a9028601191bf01422a6c5348023001a2cc43af904913f20bdc57140a180461d7c82489f914d20e441cd82d30a4e4a445714093801a2cc2011ca69163a024c5a980e7166216a4011818121ca0e6c884879f0db6047a011c0e716622a6c064802316a1024e58e87550b6a0e5404989f9254a231c80b80a115360534b1c40a1820e2c7404989f90d9203640508b0b09fe14942ad834708ee) (ReplayFast.packedGroup 6 0x39c8e0816f088653f4101870525f604fc28e8aa908ca325c1f88189031a31ba04bc02704ea06a43ca809702a2026c04f820103220e74391804903be1272024c3a70756534c024409f83521e5404b819105261c841a5858d0d3e113c1348209045d026e0fa90c681330574003409782a2435c0d4857c80930c4c0034027813209740038027011a026401383a70092025c0ca81991a4e00842fa815f1941009e02480970336065404d85f5004e3a0204dc049012e066c0c140978132025c5fc809b074e1c5204dc09717f2026c2fa838c813702f402440978092064c7de8099074e00840bf804902be17d467b401d81be465c00e404981360264002800d1d9e3b8c04b81a3274634e4076901b0091026e04c800507560e9c1308007001a0aec9e8824302f502661518004811b0eac1d38110800b00140be82132be60462044c04300be0c2a02ec03501f500f60d4831b0b9a001a018c2b9295d002602e803500be00242fa80750476024c01e8031101d00f601e8075006a024c5df805d073247d40f7405d80ea00d401e902b00ba0b2c8fb870680eb00d4080404fa0da1fec18540478c861c1201dc25b0ba200ea01ed54d06fe497c11d907900be052c105803d03de0a9c0628008807b55340a5823b06fe41e41d5932f113900ee5e581ee806b0e041be800680270eac0be83a32a9e004a018c23123e5001e01d803100a21fec003803d074e00d402393bd011a013c3de848b00ea23d40598263013e16b46b58d0905e2046a03ac047000e1e441d0404f806202240034047806a00c401e81da806b001c018803d074e4344924800b00ea24342ab80c7008e00c401e8075121a031c86892490aae00d400383a7001600843de848b162e251c0274075800e00c401e90d12492014401d955b039601d404c83a10f120284059860129d21ceca6889ae813300c400383a70042001c018803d073a014403a87890c7243441c181ab0076556c0a387bd11ea16bc48b88cb119a21ec3eb936f034e086c04c863f20d2098c20882770d0101d60038031007a0e9c005838300761fec02881ab0042028c3de807504e20e7447a94830b5e1aec7508887236a3e34712811d03d2084401584d1143501d601e8031000e0e9c01087bd0016028c8689249070600ec3fd805103564ef424581eb0d7e013c05988f50b5e46d484a81e9097a01f2027c26304ee442a01ec031000e0e9c010800700620e9c005803b007a4ef43fd848b009e162c2d081052c1a086c58b84b70366098c04f84c31a0a05c463b404f800e00c41d3803b0ff605dc0188109007500f60188007007600f402a800b074e06e402383090c1a0292023d29d04ca57e403c403d8062002c01d80310b42583408280070b161fec0e583a7036e08dc0f2804701ed00be1d381b70372003411080f705aa0992003c03b006201440e5800b013608a403a858b000e06e42d081052c1a00bc05882372a4e00f451e9481163617e410780ba807b06e4005870f290228f2017d60d022606dc114800b0ff601449de802f007a481405c403d87ee0e2401e80f9009e292441c80f523261544311824d0f0e1a0406f404f97520362017c229005d00f64ef838b150d00be9de811300161fec0289483001a05141138669024e00ac7de802f08922d8c0cf8e571cf604ac730402f805e29442da8a56805f03e40274007807601d42c58031013608a400580512ab6072c92490d10b4600f431f9441277a00bc4c380070f1205a40a280b5038220ac4e440b5807a02d4a208102800f02d401d80750b46026c01e863f2882162c06486d7049a001a064c031013601d42d1803d03ae18fc00580a303d649248688051288208a40c08145049502d601d955b00ea072c01880510136168c01e863f277a00bc63e924921a2261c06a81d7288208a40058aa3148258540fe824f03020514533828f1f7d00be0eb94410c7e43449248229001612cc4a386990dae118401781f9030202d201ec03121a2492401d800b2ab6072ca40803d04ea4a149d09109238a07ec13b840f0d02079a01ec03b0062520c01e40b58f2a03742d780b4807b00ec018948100ea43449248589013608a41bb800b0356556c0e587f701ae3ef401e8237054900f61fb803c8177302406e81a1017102d65338a00807b00f450040a7a77a520c0a28fbd017201f43fb80d680fb0a044a386d70301001e0a2803b00621fec028810305e6001a03ac031016a121405a8031013608a4005803b0ff6072c0dc80550bbe029c03e807525361a5c0648309147901d60898075089e18340988455030e0fdc452407582260324184814500e902e640380d8816b00c401d81cb00aa2d5c053c97501d2141425f40a581e2163204dc0cd006101c6884944f019d00f65748b37141a2a82018c0b50076026c02f8031007a019a023cb1704ca1a249f2403d806200ec0e580fd00de57ac12a4031817202d405380a50dfa377401e82a71e5200c40238377007602ec2d780cb00e21d12065c0b9016a3ca41bb80310746029c05286fd1df202ec2d785ad1bba1d1490c820705e902ee1c180d2817300f405280a7078e06342068c7a80e3486405c403d814a029c01d8b1b007a0f1c0c488f0807b00ec0538047014a00c405a8c1d07462c6c57c82af03fe393c66080bb007a01c4238827b048a09bc05f82711e1a)))) (q (q (ReplayFast.packedGroup 6 0x45200fc01b0272492403a80070056008407f801f03f649f43ac80ae805704e483b87570be5008600d8349001601d401583a1158601e494e401b8042087c07d802100ea001c10f830f03c20c4c3918001007a434405689730b4e006c032804d043100ae10f80fa804300842d186a880432134354802100560104a55858900590106003803106d6017c607402b80421aa40028041109a1624a4a802a808311e424088a880570d1caad8313005608fc077964f03e22bac19c86410bf65284454402d81260d1c003803106d2017c290802c807b028401e403f808e05ba016cbd902ce2ea2014c027000e07c407491931636127438c806f284201e4b0a81c6804b168c002c025089e005425e80050b1200a43ca849d00a615f492c9437005a07c4020854527fa18ac0158057008600fc1d040418e1e10e2016c00714ee0222014c029004a12f40168031000d00b60028007005a47d4044402d800a0d8c1b485890126017c290812d01b100a60128035005100ae11f807b01023052012c02d002a00941d38075000e0484002955b29a601241ed85a700f61e5401082510c950096012802d002a01d43ca82512592001c17690d12492048400584bd000a556c443858929a601041d880a7007e133c2688129011e03047fd8e25042200ac31d4041800a534c03a955b0f2a09449648007001600bc2d58aa70c9d00be00281cb010e01ec040802f0219009603a80070016087c002955b0b12534c01a823f00320092016c4bd002a00b201fc14903d900b62828075000e4344924800b005a00fc002955b29a6520c3fb92df2a82012418981d903ae031c025403f8a0a048c1d383b12492434403a800724f20014aad94830fee230401c818103ad00b6114814121a201d4003803f00ca0e8200ac4bd012e173401680150ebe57b42828007060e010432e855925be10cc050946280831d7c22780970b9a001c000806304ce403424e8ab12076001c0008a0f06124c4c0df80a8802b025c00a84bd005a01042e6803d0f2a131c2ae85d30105010659f917f0082025c00a844f16e6173480d955b0102001c0088099000241743ab84130f2a434424e40418b9a1d7c807850501020262016c5cd097a010436d894708aa001c2d1802d00021634507872100c5010604b8259012e00ee26584c7154900c6004803b006200d41de4031a05600c402191f511a900c6018902a807f08a4039403b843e0172017c07b010200bc92482a4807302ec06c402f91aa2fe41674029868e024a011c13b237900765f180d8801f0024559400d841a15d474785311fc5000e017801d004e52040dc81b700060a4c04b94d3007600344ba800f0bb6047c2e4804103860a540e5802303ba0e9c18980610e5212fa011c3a1028a00a2007c03b001a0004017801d004e520400781b9036e000c1498249012e177c06c827f0b1200e4079931b03961d8c25a8581004613a40a280b701060a2428385b5038100ee001801d04920142001c01d001a000c013812129a600fc00380350b4d00a65ab81871149000e004800d003a00bc00382ed004e4b24aad94810396002c0db81b90242534c00180a300660e9c1d58021062616ac187872905ca01ec25f827d020a081410881f701ee0b54111822d0d0200a40f9808306760c8c106810b02e236aa019c07f0c0e36140cf8e80803b003400e81d5012d007600e8033005e009c8e6872b060a179402c8bca803b00cc013802f0e560c1401d92f520760074402403b805e00cc013872b060a47340348081239e4bd401d81cb2ab6283c003813501c61dcc048403b804e0d9401780330e560c148e691cf25ea00ec2c4903b03a62f2a01dc027005e00cc3958305239a01b497a94fd081e00ec23f84e30806124414c403ba076009a019c2a7218e009a017c02f02260b4c1ce80b2805f00bc0068085004e00eca698033075602b4028404b80fa02c2019c033052e00340178085007606e4013897500164ef40258455128e1b9c38786d700b6072408380b080b70004028c009000d00ce006802f010a00ec090802712ea534c9de804b2c1a0414a7e820300d62d5c14d89c71c1605cc670402f801a1154119802f067e40e4153810509b253f480e84130e521c84019800b03c60892019c4d9073208941d3809d000d00be0068297004e021404085f500661ee41cc80070396556c507805b026a038c2438763005e18940484033810a0a5c0068233008a009c04086df0242002c0db80b5020a1624243803301321d8c31280b08067002c090925f0066014478880ba816b009c040845529fa01542ef86c107a2055c2bf40b19812030c4034085804e021405c85790af602d42f04085817215ec22a80b5010a001c9598035016102e612d80b5817202d408284d909be036c80e40b5817a001c00680270172556c0e58455016a031c040870f026a1d64a2c91fc816b02f4003800d004e534c05c80b52ab6251c34c80e505060ec43c440bd807e02e62b88120816b0e9c2d340b18af215ec049834d0eee1df42bf85e50b1216041b483bd07be2352052c63910362d9a039c07301f5027e0b0841d0601026e56581d1149900e60bc816b0071025e0a880970f3a1c8c0a98113013606dc1d383ab004e0714003409b812e471c1499219035207d40a881cf04b606d49288bbd1796160c145813d0bae) (ReplayFast.packedGroup 4 0x2c002801b002e173488480130146081ca40800c802f00142e680070002003c00f801d002d007e00d80050b9a1e54003800f003e442405284c721a249242d6827703023fc200fc0050b9a026c53e401d8b9a556c0088070802f1054009400d8116005a002c01b001e4344924800b00ea001c00283b1074e08a401394832ab6072c019808100aa031ca4081350b16003401c870f0c4a0602006c01b000a009c0078075074e520c0198229035a09ec00682fe800b006c00780750f2a001c86880272906556c00e801100660e841d5800504ee094c23c88bb006e16aa002d483003e0012008c075000e020406383490022590c189401f80660cfc1d04005a90201dc002803a803b003c03a80272906006c005924921a2015401983a1003e121400e401f801e434413b863f04a50076003801d16ae045cb0d83a0802703ec4d28366801f006c004802700361e5400781af1e5216a401294ab003e00841538045035a02fc00991dd163d008600d800f0f2a06bc0128021232608d48e5813b08f200da00fd03b003d00960128f1e804311c40ef87072326431c1d091bf0275007e00d805700cd003e007816d001e027c5848c1d054e01140718730801f027c2fa800f0e0e12e4153400f813e006c00786a8803700d400f8093003e006c1a3903d20da)) (q (ReplayFast.packedGroup 3 0x4004800d004e002c1d08007156606c2006c009004e002c0718a0f17f22352005c0270012000400583a1050e056c006807b0b96034412b400d806a019a005c045004e47d40218027232601a486391f50012001c001800107420a1c11e815b00521e52004c0090002009c018836302860dac00180890526013c055825f23ea0d3c01f8027000252ac0c580950b45001613583a08003000c0078005001a0e9ca208023000a006c006800f0b9a48641d3800b07622ac4003800121a2492420a818100710036006800f000a1734003808d21a20e742e68027277a0054059827700ed003600285cd000e00040078415001e) (q (ReplayFast.packedGroup 1 0xd4003800329a6003401780870009001e013960d006a0004aad8293000e000c0068019045500360139483000e053c00880f101c608fc1d580328017) (ReplayFast.packedGroup 0 0x2002403a80018002025c00580010526009ca41955b012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32066 : (runProg 6 (evenMask 217) (s32066,get4 s32066 0) p32066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h86 h91 h96 h106 h109 h111 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s32066 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R (R Z7851 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z970,(R (R Z5312 u62 62) u126 126),Z970,Z970⟩,⟨Z1793,Z6402,Z1793,Z1793⟩,⟨Z2584,Z7129,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z212 65),Z3783,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1152,(R Z5544 u106 106),Z1152,Z1152⟩,⟨Z1970,Z6734,Z1970,Z1970⟩,⟨(R u53 Z2725 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4298,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1319,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1319,Z1319⟩,⟨(R u57 Z2091 57),Z6892,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2910 u128 128),(R (R Z7452 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4682,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z6082,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R Z2291 u106 106),(R Z7006 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3099 u128 128),(R (R Z7704 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z5403,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z6494,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,(R Z7167 u111 111),Z2645,Z2645⟩⟩,⟨⟨Z317,Z3831,Z317,Z317⟩,⟨Z1177,(R (R Z5586 u62 62) u126 126),Z1177,Z1177⟩,⟨Z2003,(R (R Z6763 u64 64) u128 128),Z2003,Z2003⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R (R Z7291 u64 64) u111 111) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4368 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,Z5815,Z1349,Z1349⟩,⟨Z2158,Z6912,Z2158,Z2158⟩,⟨(R u121 Z2937 121),(R Z7480 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4715 u62 62) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6154,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u109 Z2376 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7763 u111 111),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3686,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5443 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),(R (R Z6625 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2670,Z7193,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z352 4),Z3875,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1215,(R (R Z5705 u62 62) u126 126),Z1215,Z1215⟩,⟨Z2032,(R (R Z6792 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u53 Z2817 53),(R Z7359 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4534,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),(R (R Z5860 u62 62) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2217,Z6936,Z2217,Z2217⟩,⟨(R (R Z2998 u106 106) u126 126),Z7567,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z840 65),Z5207,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6222 u111 111),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2459,Z7064,Z2459,Z2459⟩,⟨Z3415,Z7797,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1121 86),(R Z5493 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1937,(R (R Z6685 u64 64) u128 128),Z1937,Z1937⟩,⟨Z2699,Z7229,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z415 65),Z4230,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R Z5745 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2066,(R (R Z6855 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2857,(R (R Z7394 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u14 Z661 14),(R Z4586 u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1473,Z5974,Z1473,Z1473⟩,⟨Z2248,Z6973,Z2248,Z2248⟩,⟨(R u121 Z3039 121),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z5283 u62 62) u126 126),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1736,Z6314,Z1736,Z1736⟩,⟨(R Z2502 u111 111),Z7087,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3498,(R Z7824 u111 111),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z5326 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1803,Z6422,Z1803,Z1803⟩,⟨Z2602,(R Z7142 u111 111),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z219 65),Z3789,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1156,Z5555,Z1156,Z1156⟩,⟨Z1974,Z6739,Z1974,Z1974⟩,⟨(R u53 Z2735 53),Z7274,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4306 u62 62) u126 126),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1330,(R Z5783 u106 106),Z1330,Z1330⟩,⟨(R u121 Z2125 121),(R Z6898 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),Z7462,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4687 u62 62) u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1566,Z6106,Z1566,Z1566⟩,⟨(R u109 Z2328 109),Z7010,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3103 u128 128),(R Z7727 u111 111),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),Z5407,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R (R Z6530 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z7173,Z2649,Z2649⟩⟩,⟨⟨Z330,Z3839,Z330,Z330⟩,⟨Z1181,(R (R (R Z5670 u62 62) u106 106) u126 126),Z1181,Z1181⟩,⟨Z2010,Z6770,Z2010,Z2010⟩,⟨(R u53 Z2759 53),Z7298,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4414 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1364,(R (R Z5841 u62 62) u126 126),Z1364,Z1364⟩,⟨Z2162,Z6917,Z2162,Z2162⟩,⟨(R u121 Z2944 121),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4723 u62 62) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1637 96),Z6170,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2408 15),Z7044,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3327,(R (R Z7775 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3708,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1103 86),(R Z5457 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u53 Z1881 53),Z6634,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2677,Z7197,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z366 68),Z3883,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5714 u106 106),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2040,Z6812,Z2040,Z2040⟩,⟨(R u53 Z2821 53),Z7366,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z4545 u62 62) u126 126),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1435,Z5865,Z1435,Z1435⟩,⟨Z2225,Z6941,Z2225,Z2225⟩,⟨(R u57 Z3003 57),Z7578,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z859,(R (R (R Z5220 u62 62) u91 91) u126 126),Z859,Z859⟩,⟨(R u65 Z1689 65),Z6242,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,Z7071,Z2467,Z2467⟩,⟨Z3427,(R Z7805 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3756,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1125 86),(R (R (R Z5504 u62 62) u91 91) u126 126),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1948,(R (R (R Z6706 u64 64) u111 111) u128 128),Z1948,Z1948⟩,⟨Z2704,Z7242,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z424 65),Z4239,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R Z5752 u62 62) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,(R (R Z6868 u64 64) u128 128),Z2071,Z2071⟩,⟨(R Z2881 u64 64),Z7412,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z665 14),Z4608,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1485,Z6002,Z1485,Z1485⟩,⟨Z2264,Z6983,Z2264,Z2264⟩,⟨(R Z3073 u64 64),(R (R Z7651 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z928,Z5299,Z928,Z928⟩,⟨(R Z1760 u106 106),Z6330,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2506 u128 128),Z7097,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3542,(R Z7834 u111 111),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z5361 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1814,Z6450,Z1814,Z1814⟩,⟨Z2609,(R (R Z7151 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R Z251 u22 22),Z3808,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1161,(R (R Z5570 u62 62) u126 126),Z1161,Z1161⟩,⟨Z1982,Z6744,Z1982,Z1982⟩,⟨(R u117 Z2740 117),(R Z7280 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4311,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1336,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1336,Z1336⟩,⟨Z2138,Z6904,Z2138,Z2138⟩,⟨(R u57 Z2927 57),Z7468,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4698,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1570 15),Z6122,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z7021 u64 64) u128 128),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3211,(R (R Z7740 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3672,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1039 53),Z5411,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1851 68),Z6562,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,Z7183,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z335 4),Z3858,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5691 u62 62) u126 126),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2024 u111 111),Z6781,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2785 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4480,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1398,(R (R Z5848 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2196,Z6924,Z2196,Z2196⟩,⟨(R u57 Z2949 57),Z7513,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4729 u62 62) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1644 96),Z6190,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2418,Z7049,Z2418,Z2418⟩,⟨Z3351,(R Z7784 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3716,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1110 86),(R (R Z5464 u91 91) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1907 117),Z6654,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2683,Z7204,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3966 u62 62) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1226 96),Z5721,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2050,(R Z6836 u111 111),Z2050,Z2050⟩,⟨(R u117 Z2835 117),(R (R Z7376 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4556 u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1444 u91 91),(R (R Z5869 u62 62) u126 126),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2237 u111 111),Z6953,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3013 57),Z7588,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z887 u22 22),Z5234,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u65 Z1700 65),Z6270,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2478 u64 64),Z7075,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3456,(R (R Z7811 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3761,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,Z5521,Z1129,Z1129⟩,⟨Z1959,Z6716,Z1959,Z1959⟩,⟨Z2710,Z7250,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4246 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1300,(R Z5758 u106 106),Z1300,Z1300⟩,⟨Z2077,(R (R Z6877 u64 64) u128 128),Z2077,Z2077⟩,⟨Z2895,(R Z7431 u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u14 Z669 14),Z4620,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1497 u125 125),Z6022,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2274,Z6992,Z2274,Z2274⟩,⟨(R Z3078 u64 64),(R (R Z7677 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z941,Z5303,Z941,Z941⟩,⟨(R Z1764 u106 106),(R (R Z6346 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,(R Z7840 u111 111),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z6470,Z1818,Z1818⟩,⟨Z2623,(R Z7160 u111 111),Z2623,Z2623⟩⟩,⟨⟨Z281,Z3827,Z281,Z281⟩,⟨Z1169,(R (R Z5579 u62 62) u126 126),Z1169,Z1169⟩,⟨Z1998,Z6755,Z1998,Z1998⟩,⟨(R u117 Z2745 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4362 u62 62) u91 91) u126 126),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1340,(R (R Z5805 u62 62) u126 126),Z1340,Z1340⟩,⟨Z2149,Z6908,Z2149,Z2149⟩,⟨(R u121 Z2932 121),(R (R Z7473 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4706,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1581 96),Z6142,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2359,(R (R Z7030 u64 64) u128 128),Z2359,Z2359⟩,⟨(R Z3235 u64 64),(R (R Z7753 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5415 u62 62) u126 126),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1859 68),(R (R Z6597 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,(R (R Z7187 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3862,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5699,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R Z2028 u111 111),Z6786,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2807 53),(R Z7340 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4512,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1410,(R (R Z5855 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2210,(R (R Z6931 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u57 Z2956 57),(R Z7536 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z5193 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6213,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2422 u45 45),Z7057,(R Z2422 u45 45),(R Z2422 u45 45)⟩,⟨Z3357,(R Z7791 u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3722,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1116 86),(R Z5478 u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z6670 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2695,Z7220,Z2695,Z2695⟩⟩,⟨⟨Z384,Z4206,Z384,Z384⟩,⟨(R u57 Z1242 57),(R (R Z5736 u62 62) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,(R Z6845 u111 111),Z2061,Z2061⟩,⟨(R u117 Z2845 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1469,Z5958,Z1469,Z1469⟩,⟨(R Z2241 u111 111),Z6962,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3027 121),(R (R Z7604 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z5266 u62 62) u126 126),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1726,Z6298,Z1726,Z1726⟩,⟨Z2493,(R Z7079 u111 111),Z2493,Z2493⟩,⟨Z3467,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3776,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,Z5533,Z1137,Z1137⟩,⟨Z1964,(R Z6728 u111 111),Z1964,Z1964⟩,⟨Z2716,Z7259,Z2716,Z2716⟩⟩,⟨⟨(R u14 Z459 14),(R Z4254 u91 91),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1311,(R Z5773 u106 106),Z1311,Z1311⟩,⟨Z2081,(R (R Z6883 u64 64) u128 128),Z2081,Z2081⟩,⟨(R Z2906 u128 128),(R (R Z7443 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4667 u62 62) u126 126),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u14 Z1506 14),Z6042,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2285,Z7002,Z2285,Z2285⟩,⟨Z3092,Z7688,Z3092,Z3092⟩⟩,⟨⟨Z966,(R (R Z5308 u62 62) u126 126),Z966,Z966⟩,⟨Z1782,Z6362,Z1782,Z1782⟩,⟨Z2576,(R Z7125 u111 111),Z2576,Z2576⟩,⟨Z3570,(R (R Z7845 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R Z5317 u91 91) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1796,Z6406,Z1796,Z1796⟩,⟨Z2585,Z7133,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z213 65),Z3784,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R Z5547 u106 106),Z1153,Z1153⟩,⟨Z1971,Z6735,Z1971,Z1971⟩,⟨(R u53 Z2726 53),Z7265,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4302,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1326,(R Z5779 u106 106),Z1326,Z1326⟩,⟨(R u57 Z2093 57),Z6893,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2911 u128 128),(R Z7458 u111 111),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4683,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1553,(R Z6090 u111 111),Z1553,Z1553⟩,⟨(R Z2292 u106 106),Z7007,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3100 u128 128),(R (R Z7711 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z5404,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z6498,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2646,(R (R Z7169 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨Z323,Z3833,Z323,Z323⟩,⟨Z1178,Z5660,Z1178,Z1178⟩,⟨Z2004,Z6764,Z2004,Z2004⟩,⟨Z2753,(R (R Z7292 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z555 4),Z4398,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1352,(R (R Z5816 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2159,Z6913,Z2159,Z2159⟩,⟨(R u121 Z2938 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4716 u62 62) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1633 96),(R Z6158 u111 111),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7037,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7765 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5452 u62 62) u91 91) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,(R (R Z6626 u64 64) u128 128),Z1871,Z1871⟩,⟨Z2671,Z7194,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z353 4),Z3880,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),Z5706,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2033,Z6796,Z2033,Z2033⟩,⟨(R u53 Z2818 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4538,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1431 96),Z5861,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2219,Z6937,Z2219,Z2219⟩,⟨(R u57 Z3000 57),(R Z7575 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5208 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,(R (R Z6229 u64 64) u128 128),Z1659,Z1659⟩,⟨Z2461,(R Z7065 u111 111),Z2461,Z2461⟩,⟨Z3422,(R Z7800 u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1122 86),(R (R (R Z5497 u62 62) u91 91) u126 126),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1939,(R (R Z6686 u64 64) u128 128),Z1939,Z1939⟩,⟨Z2700,(R (R Z7237 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z418 65),Z4234,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z5748 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2067,(R Z6860 u111 111),Z2067,Z2067⟩,⟨Z2859,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u14 Z662 14),(R Z4588 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1476,Z5978,Z1476,Z1476⟩,⟨Z2254,(R Z6979 u111 111),Z2254,Z2254⟩,⟨(R Z3050 u91 91),(R (R Z7632 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z914,(R (R Z5296 u62 62) u126 126),Z914,Z914⟩,⟨Z1741,Z6318,Z1741,Z1741⟩,⟨(R (R Z2503 u111 111) u128 128),Z7089,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3505,(R (R Z7826 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z5338 u62 62) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,Z6426,Z1805,Z1805⟩,⟨Z2606,(R (R Z7144 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨Z225,Z3792,Z225,Z225⟩,⟨Z1157,(R (R Z5557 u62 62) u126 126),Z1157,Z1157⟩,⟨Z1975,Z6740,Z1975,Z1975⟩,⟨(R u53 Z2736 53),(R Z7275 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4308 u62 62) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1331,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1331,Z1331⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6899,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2921 57),(R Z7465 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4688 u62 62) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1567 15),Z6110,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u109 Z2330 109),(R Z7013 u111 111),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3104 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3649,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z5408,Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z6534,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z7176,Z2658,Z2658⟩⟩,⟨⟨(R Z332 u79 79),Z3840,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1182,(R Z5671 u106 106),Z1182,Z1182⟩,⟨Z2013,Z6775,Z2013,Z2013⟩,⟨(R u117 Z2780 117),Z7299,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4416 u62 62) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,Z5843,Z1367,Z1367⟩,⟨Z2189,Z6919,Z2189,Z2189⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7488 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z758,(R (R Z4724 u62 62) u126 126),Z758,Z758⟩,⟨(R u96 Z1638 96),Z6174,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2409,Z7046,Z2409,Z2409⟩,⟨Z3337,Z7776,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3710,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1105 86),(R Z5461 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1900 117),Z6638,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2679,Z7198,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z367 68),Z3884,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R (R Z5715 u62 62) u106 106) u126 126),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2044,Z6823,Z2044,Z2044⟩,⟨(R u53 Z2822 53),(R Z7367 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4546 u62 62) u126 126),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1436,(R (R Z5866 u62 62) u126 126),Z1436,Z1436⟩,⟨Z2230,Z6942,Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z7582,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z864,Z5224,Z864,Z864⟩,⟨(R u65 Z1692 65),Z6246,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z7072,Z2472,Z2472⟩,⟨Z3428,Z7806,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3758,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1126 86),(R Z5505 u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1949,(R (R Z6710 u64 64) u128 128),Z1949,Z1949⟩,⟨Z2706,(R Z7245 u111 111),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z427 65),Z4240,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u91 91),(R Z5754 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2072,Z6870,Z2072,Z2072⟩,⟨Z2882,Z7413,Z2882,Z2882⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4613 u62 62) u126 126),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1487,Z6006,Z1487,Z1487⟩,⟨Z2266,(R Z6989 u111 111),Z2266,Z2266⟩,⟨(R Z3074 u64 64),(R Z7657 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z935,Z5300,Z935,Z935⟩,⟨Z1761,Z6334,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7099,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3543,Z7835,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z5371 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,Z6454,Z1815,Z1815⟩,⟨Z2610,Z7154,Z2610,Z2610⟩⟩,⟨⟨(R u86 Z264 86),Z3809,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1162,Z5571,Z1162,Z1162⟩,⟨Z1984,(R Z6745 u111 111),Z1984,Z1984⟩,⟨(R u117 Z2741 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4332 u91 91) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1337,(R (R Z5800 u62 62) u126 126),Z1337,Z1337⟩,⟨Z2140,Z6905,Z2140,Z2140⟩,⟨(R u57 Z2928 57),Z7470,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4701 u62 62) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1571,Z6126,Z1571,Z1571⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7024 u111 111),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3232 u64 64),(R (R Z7747 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3674,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),Z5412,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),(R (R Z6566 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2662,Z7184,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z339 4),Z3859,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1207 u32 32),Z5693,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2025 u111 111),Z6782,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7323,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4505 u62 62) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1403,(R (R Z5850 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2198,Z6927,Z2198,Z2198⟩,⟨(R u57 Z2950 57),(R (R Z7521 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4730 u62 62) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1646 96),Z6194,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u15 Z2419 15),(R Z7050 u111 111),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3352,(R (R Z7786 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3718,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1113 86),(R (R Z5466 u91 91) u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 Z1909 117),(R Z6662 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2684,Z7205,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3967 u62 62) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1228 96),Z5722,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2052,(R (R Z6838 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u117 Z2836 117),(R Z7380 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4566 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1447,(R (R Z5871 u62 62) u126 126),Z1447,Z1447⟩,⟨(R Z2238 u111 111),Z6957,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3014 57),(R (R Z7596 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z888,(R (R Z5256 u62 62) u126 126),Z888,Z888⟩,⟨Z1706,Z6273,Z1706,Z1706⟩,⟨(R Z2479 u64 64),Z7076,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3462,(R Z7812 u111 111),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3762,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1132,Z5528,Z1132,Z1132⟩,⟨Z1961,Z6719,Z1961,Z1961⟩,⟨Z2713,Z7252,Z2713,Z2713⟩⟩,⟨⟨Z436,(R (R Z4248 u62 62) u126 126),Z436,Z436⟩,⟨Z1302,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1302,Z1302⟩,⟨Z2078,(R Z6878 u111 111),Z2078,Z2078⟩,⟨Z2897,(R (R Z7433 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u14 Z670 14),Z4651,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1498 u125 125),(R (R Z6025 u64 64) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2275,(R Z6998 u111 111),Z2275,Z2275⟩,⟨Z3086,(R (R Z7681 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z944,Z5304,Z944,Z944⟩,⟨Z1765,Z6350,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7118,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z5387,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z6474,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,(R (R Z7162 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u15 Z290 15),Z3828,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1172,(R (R Z5582 u62 62) u126 126),Z1172,Z1172⟩,⟨Z2000,Z6758,Z2000,Z2000⟩,⟨(R u117 Z2747 117),(R Z7287 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,(R (R (R Z4363 u62 62) u91 91) u126 126),Z546,Z546⟩,⟨Z1344,(R (R Z5809 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2151,Z6909,Z2151,Z2151⟩,⟨(R u121 Z2933 121),Z7475,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4708,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1583 96),Z6146,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u14 Z2361 14),(R Z7031 u111 111),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3237,(R (R Z7758 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5417 u62 62) u126 126),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1860 68),(R (R Z6598 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2667,Z7190,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z346 4),Z3863,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1211 86),(R (R Z5700 u62 62) u126 126),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2029 u111 111),Z6787,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2808 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4520,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),Z5856,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2212,Z6933,Z2212,Z2212⟩,⟨(R u121 Z2974 121),(R (R Z7538 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5194,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6214,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2454,Z7058,Z2454,Z2454⟩,⟨Z3359,(R (R Z7793 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3724,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1118 86),(R (R (R Z5479 u62 62) u91 91) u126 126),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6674,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2696,Z7221,Z2696,Z2696⟩⟩,⟨⟨Z387,Z4210,Z387,Z387⟩,⟨(R u57 Z1248 57),Z5737,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2062,(R (R Z6847 u64 64) u128 128),Z2062,Z2062⟩,⟨(R u117 Z2846 117),(R Z7389 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z658 14),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1470,Z5962,Z1470,Z1470⟩,⟨Z2242,(R Z6968 u111 111),Z2242,Z2242⟩,⟨(R u121 Z3028 121),(R (R Z7617 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z899,Z5267,Z899,Z899⟩,⟨Z1729,Z6302,Z1729,Z1729⟩,⟨Z2495,Z7080,Z2495,Z2495⟩,⟨Z3488,(R (R Z7817 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3778,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1141,Z5538,Z1141,Z1141⟩,⟨Z1965,(R (R Z6730 u64 64) u128 128),Z1965,Z1965⟩,⟨Z2717,Z7260,Z2717,Z2717⟩⟩,⟨⟨Z464,Z4270,Z464,Z464⟩,⟨Z1312,(R Z5774 u106 106),Z1312,Z1312⟩,⟨Z2082,Z6884,Z2082,Z2082⟩,⟨(R Z2907 u128 128),Z7444,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4668 u62 62) u126 126),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u96 Z1527 96),Z6054,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2287,Z7003,Z2287,Z2287⟩,⟨Z3093,(R (R Z7696 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z967 u91 91),Z5309,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,Z6366,Z1787,Z1787⟩,⟨Z2581,Z7126,Z2581,Z2581⟩,⟨Z3572,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3582,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z5318 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1799,Z6410,Z1799,Z1799⟩,⟨Z2598,(R Z7134 u111 111),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z214 65),Z3786,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1154,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1154,Z1154⟩,⟨Z1972,Z6737,Z1972,Z1972⟩,⟨(R u53 Z2729 53),(R Z7269 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4303,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1328,(R Z5780 u106 106),Z1328,Z1328⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6895,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2914 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4685 u62 62) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1564,(R (R Z6098 u64 64) u128 128),Z1564,Z1564⟩,⟨Z2293,(R (R Z7008 u64 64) u128 128),Z2293,Z2293⟩,⟨(R Z3101 u128 128),(R (R Z7722 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z5405,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z6510,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2647,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R Z328 u79 79),Z3835,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1179,(R (R Z5661 u62 62) u126 126),Z1179,Z1179⟩,⟨Z2007,Z6768,Z2007,Z2007⟩,⟨(R u53 Z2754 53),Z7296,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4410,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1358,Z5838,Z1358,Z1358⟩,⟨Z2160,(R Z6914 u111 111),Z2160,Z2160⟩,⟨(R u121 Z2942 121),(R Z7483 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4721 u62 62) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1634 96),(R (R Z6165 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2406,Z7038,Z2406,Z2406⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R (R Z7767 u64 64) u111 111) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5453 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),(R (R Z6627 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2674,Z7195,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z361 68),Z3881,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1217 96),(R (R Z5707 u62 62) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2034,Z6800,Z2034,Z2034⟩,⟨(R u53 Z2819 53),Z7364,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z595,Z4540,Z595,Z595⟩,⟨(R u96 Z1432 96),(R (R Z5862 u62 62) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2223,Z6938,Z2223,Z2223⟩,⟨(R u57 Z3001 57),Z7576,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5211 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R (R Z6230 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R (R Z7067 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3424,(R (R Z7802 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3730,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1123 86),(R Z5500 u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1942,(R (R Z6697 u64 64) u128 128),Z1942,Z1942⟩,⟨Z2701,Z7238,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z421 65),Z4237,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R (R Z5750 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2068,(R (R Z6862 u64 64) u128 128),Z2068,Z2068⟩,⟨Z2878,(R (R Z7397 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z663 14),Z4596,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1479,Z5986,Z1479,Z1479⟩,⟨Z2256,Z6980,Z2256,Z2256⟩,⟨Z3052,Z7641,Z3052,Z3052⟩⟩,⟨⟨Z917,Z5297,Z917,Z917⟩,⟨Z1744,Z6322,Z1744,Z1744⟩,⟨(R (R Z2504 u111 111) u128 128),Z7091,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3539,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z5339,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1808,Z6430,Z1808,Z1808⟩,⟨Z2607,Z7148,Z2607,Z2607⟩⟩,⟨⟨Z228,Z3801,Z228,Z228⟩,⟨Z1158,Z5558,Z1158,Z1158⟩,⟨Z1976,Z6741,Z1976,Z1976⟩,⟨(R u117 Z2737 117),Z7276,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z517,Z4309,Z517,Z517⟩,⟨Z1334,(R (R (R Z5786 u62 62) u106 106) u126 126),Z1334,Z1334⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6900 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2922 57),Z7466,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4694,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1568,Z6114,Z1568,Z1568⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z7015 u64 64) u128 128),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),Z5409,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1838 4),Z6542,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,Z7180,Z2659,Z2659⟩⟩,⟨⟨(R Z333 u79 79),Z3841,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1189,Z5675,Z1189,Z1189⟩,⟨Z2016,(R Z6776 u111 111),Z2016,Z2016⟩,⟨(R u117 Z2782 117),Z7303,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4418,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R (R Z5845 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2193,Z6920,Z2193,Z2193⟩,⟨Z2946,(R (R Z7500 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4726,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u96 Z1640 96),Z6182,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u15 Z2410 15),Z7047,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3339,(R Z7779 u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3712,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1107 86),(R (R (R Z5462 u62 62) u91 91) u126 126),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 Z1903 117),(R Z6642 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,(R Z7199 u111 111),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z371 68),Z3885,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5716 u106 106),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2046,(R (R Z6828 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u117 Z2833 117),Z7368,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4548 u62 62) u126 126),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1438 96),Z5867,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2235,(R Z6943 u111 111),Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z7586,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z879,Z5231,Z879,Z879⟩,⟨(R u65 Z1694 65),Z6250,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2475 u64 64),Z7073,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3430,(R (R Z7807 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3759,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1127 86),(R (R (R Z5506 u62 62) u91 91) u126 126),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1950,Z6713,Z1950,Z1950⟩,⟨Z2707,(R (R Z7247 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z428 65),Z4242,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5755 u106 106),Z1288,Z1288⟩,⟨Z2073,(R Z6871 u111 111),Z2073,Z2073⟩,⟨(R Z2883 u64 64),(R (R Z7422 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4614 u62 62) u126 126),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1495 u125 125),Z6014,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2267,Z6990,Z2267,Z2267⟩,⟨(R Z3075 u64 64),(R (R Z7659 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z938,(R (R Z5301 u62 62) u126 126),Z938,Z938⟩,⟨(R Z1762 u106 106),(R Z6338 u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7112,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3547,(R (R Z7836 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R Z5373 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1816,Z6462,Z1816,Z1816⟩,⟨Z2611,(R Z7155 u111 111),Z2611,Z2611⟩⟩,⟨⟨(R u86 Z270 86),Z3823,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1163,Z5573,Z1163,Z1163⟩,⟨Z1986,(R (R Z6747 u64 64) u128 128),Z1986,Z1986⟩,⟨(R u117 Z2742 117),Z7283,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4346 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1338,Z5801,Z1338,Z1338⟩,⟨Z2141,Z6906,Z2141,Z2141⟩,⟨(R u57 Z2929 57),(R Z7471 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4702 u62 62) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u15 Z1572 15),Z6130,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z7026 u64 64) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R Z3233 u64 64),Z7749,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5413 u62 62) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),Z6578,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2663,(R Z7185 u111 111),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z340 4),Z3860,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5695,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2026,Z6783,Z2026,Z2026⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7331 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4506 u62 62) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1404,Z5851,Z1404,Z1404⟩,⟨Z2200,Z6928,Z2200,Z2200⟩,⟨(R u57 Z2954 57),Z7522,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4731 u62 62) u126 126),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u96 Z1649 96),Z6206,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2420 15),(R (R Z7052 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3353,(R Z7788 u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3719,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1114 86),(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6666,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2693,Z7217,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z378 68),Z4190,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,(R (R Z5723 u62 62) u126 126),Z1235,Z1235⟩,⟨Z2058,Z6839,Z2058,Z2058⟩,⟨(R u117 Z2843 117),(R (R Z7382 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4567 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1450,(R (R Z5872 u62 62) u126 126),Z1450,Z1450⟩,⟨Z2239,(R (R Z6958 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z7599,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u86 Z891 86),(R Z5258 u106 106),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1712,(R (R Z6289 u64 64) u128 128),Z1712,Z1712⟩,⟨(R Z2480 u64 64),Z7077,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3463,(R (R Z7814 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3763,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,(R (R Z5530 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1962,Z6722,Z1962,Z1962⟩,⟨Z2714,(R Z7254 u111 111),Z2714,Z2714⟩⟩,⟨⟨Z440,Z4250,Z440,Z440⟩,⟨Z1305,(R Z5760 u106 106),Z1305,Z1305⟩,⟨Z2079,(R (R Z6880 u64 64) u128 128),Z2079,Z2079⟩,⟨Z2901,(R Z7441 u111 111),Z2901,Z2901⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4665 u62 62) u126 126),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R Z1499 u125 125),(R (R Z6026 u64 64) u128 128),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2276,Z6999,Z2276,Z2276⟩,⟨Z3087,(R (R Z7684 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z950,(R (R Z5305 u62 62) u126 126),Z950,Z950⟩,⟨Z1771,Z6354,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7119,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3564,(R (R Z7842 u64 64) u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R Z5388 u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),Z6478,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,(R Z7164 u111 111),Z2635,Z2635⟩⟩,⟨⟨Z291,Z3829,Z291,Z291⟩,⟨Z1175,Z5583,Z1175,Z1175⟩,⟨Z2001,Z6760,Z2001,Z2001⟩,⟨(R u117 Z2748 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1346,(R (R Z5812 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2154,Z6910,Z2154,Z2154⟩,⟨(R u121 Z2934 121),(R Z7476 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4713 u62 62) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1588 96),Z6149,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u14 Z2363 14),(R (R Z7033 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7760 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R (R Z5429 u62 62) u91 91) u126 126),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1862 68),Z6606,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2668,Z7191,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z347 4),Z3866,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u86 Z1212 86),(R (R Z5703 u62 62) u126 126),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2030,Z6789,Z2030,Z2030⟩,⟨(R u53 Z2809 53),(R Z7350 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4528,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1418,(R (R Z5858 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2214,Z6934,Z2214,Z2214⟩,⟨(R u121 Z2976 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z811,Z5204,Z811,Z811⟩,⟨(R (R u96 Z1656 96) u128 128),Z6218,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2455,Z7059,Z2455,Z2455⟩,⟨Z3373,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1119 86),(R Z5480 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1924,(R Z6678 u111 111),Z1924,Z1924⟩,⟨Z2697,(R Z7224 u111 111),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z389 1),Z4218,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R (R Z5741 u62 62) u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2064,Z6851,Z2064,Z2064⟩,⟨(R u117 Z2847 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z659 14),(R (R (R Z4583 u62 62) u106 106) u126 126),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1471,Z5966,Z1471,Z1471⟩,⟨Z2243,Z6969,Z2243,Z2243⟩,⟨(R u121 Z3036 121),(R (R Z7622 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u86 Z901 86),(R (R (R Z5275 u62 62) u106 106) u126 126),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1734,Z6306,Z1734,Z1734⟩,⟨Z2498,(R (R Z7081 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3489,(R (R Z7822 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3780,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R (R Z5540 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1966,Z6732,Z1966,Z1966⟩,⟨Z2718,(R Z7262 u111 111),Z2718,Z2718⟩⟩,⟨⟨(R Z487 u78 78),Z4291,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1313,(R Z5775 u106 106),Z1313,Z1313⟩,⟨Z2083,Z6885,Z2083,Z2083⟩,⟨Z2908,Z7449,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z706 15),Z4672,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6062,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2289 u106 106),Z7004,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3094,Z7699,Z3094,Z3094⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5310 u62 62) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1789,Z6378,Z1789,Z1789⟩,⟨Z2582,(R (R Z7127 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3574,(R (R Z7848 u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3583,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5325 u62 62) u91 91) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,Z6414,Z1802,Z1802⟩,⟨Z2600,(R (R Z7136 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z218 65),Z3787,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,(R Z5550 u106 106),Z1155,Z1155⟩,⟨Z1973,Z6738,Z1973,Z1973⟩,⟨(R u53 Z2732 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z493,(R (R Z4305 u62 62) u126 126),Z493,Z493⟩,⟨Z1329,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1329,Z1329⟩,⟨(R u121 Z2123 121),Z6896,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),Z7461,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4686 u62 62) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1565 15),Z6101,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2294 u106 106),Z7009,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3102,(R (R Z7726 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨(R u68 Z1015 68),(R (R Z5406 u62 62) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R (R Z6529 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2648,(R (R Z7172 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R Z329 u79 79),Z3837,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1180,(R Z5663 u106 106),Z1180,Z1180⟩,⟨Z2009,Z6769,Z2009,Z2009⟩,⟨(R u53 Z2756 53),Z7297,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4413 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1363,Z5839,Z1363,Z1363⟩,⟨Z2161,(R (R Z6916 u64 64) u128 128),Z2161,Z2161⟩,⟨(R u121 Z2943 121),(R (R Z7485 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4722 u62 62) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 Z1635 96),(R (R Z6166 u64 64) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2407,Z7042,Z2407,Z2407⟩,⟨Z3317,(R (R Z7768 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3707,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5455 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1877 53),Z6630,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2675,Z7196,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z365 68),Z3882,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1218,(R Z5708 u106 106),Z1218,Z1218⟩,⟨Z2038,Z6808,Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z7365,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z599,Z4543,Z599,Z599⟩,⟨(R u96 Z1433 96),(R (R Z5864 u62 62) u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2224,Z6940,Z2224,Z2224⟩,⟨(R u57 Z3002 57),(R (R Z7577 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5212 u91 91) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1668 1),Z6234,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2465,Z7069,Z2465,Z2465⟩,⟨Z3425,Z7803,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3754,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1124 86),(R (R (R Z5501 u62 62) u91 91) u126 126),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1945,(R (R Z6698 u64 64) u128 128),Z1945,Z1945⟩,⟨Z2703,Z7239,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z422 65),Z4238,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5751,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2070,Z6865,Z2070,Z2070⟩,⟨(R Z2880 u64 64),Z7405,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z664 14),Z4599,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1481,Z5990,Z1481,Z1481⟩,⟨Z2258,(R (R Z6981 u64 64) u128 128),Z2258,Z2258⟩,⟨Z3072,(R (R Z7642 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z926,Z5298,Z926,Z926⟩,⟨Z1750,Z6326,Z1750,Z1750⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7094 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3540,(R (R Z7832 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z5358,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1813,(R (R Z6446 u64 64) u128 128),Z1813,Z1813⟩,⟨Z2608,(R Z7149 u111 111),Z2608,Z2608⟩⟩,⟨⟨(R u14 Z243 14),Z3806,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1160,Z5568,Z1160,Z1160⟩,⟨Z1977,Z6742,Z1977,Z1977⟩,⟨(R u117 Z2738 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z523,Z4310,Z523,Z523⟩,⟨Z1335,(R Z5787 u106 106),Z1335,Z1335⟩,⟨Z2137,Z6902,Z2137,Z2137⟩,⟨(R u57 Z2926 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4696,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1569 15),Z6118,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z7019 u111 111),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7738 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3671,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5410 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),Z6546,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,Z7181,Z2660,Z2660⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨Z1192,(R (R Z5678 u62 62) u126 126),Z1192,Z1192⟩,⟨Z2022,(R (R Z6778 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7304 u111 111),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4472,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,Z5846,Z1396,Z1396⟩,⟨Z2194,Z6923,Z2194,Z2194⟩,⟨(R u57 Z2948 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4727,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u96 Z1643 96),Z6186,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u15 Z2411 15),Z7048,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3341,(R (R Z7781 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3713,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1108 86),(R Z5463 u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z6650 u64 64) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2681,(R (R Z7201 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z372 68),Z3886,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u86 Z1224 86),Z5718,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2047,Z6833,Z2047,Z2047⟩,⟨(R u117 Z2834 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4552,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1439 96),(R (R Z5868 u62 62) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2236 u111 111),(R (R Z6945 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3012 57),(R (R Z7587 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5233 u62 62) u126 126),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1698 65),Z6254,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),Z7074,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3452,Z7810,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3760,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1128 86),(R (R (R Z5508 u62 62) u91 91) u126 126),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1954,Z6714,Z1954,Z1954⟩,⟨Z2709,Z7248,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4245 u62 62) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1299,(R Z5756 u106 106),Z1299,Z1299⟩,⟨Z2076,(R (R Z6873 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2891,Z7428,Z2891,Z2891⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4616 u62 62) u126 126),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R Z1496 u125 125),(R Z6018 u111 111),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2273,(R (R Z6991 u64 64) u128 128),Z2273,Z2273⟩,⟨Z3076,(R (R Z7666 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z940,Z5302,Z940,Z940⟩,⟨(R Z1763 u106 106),Z6342,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7116,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3548,(R (R Z7839 u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R Z5379 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1817,Z6466,Z1817,Z1817⟩,⟨Z2613,Z7159,Z2613,Z2613⟩⟩,⟨⟨(R Z276 u78 78),Z3826,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1165,(R (R Z5575 u62 62) u126 126),Z1165,Z1165⟩,⟨Z1995,Z6749,Z1995,Z1995⟩,⟨(R u117 Z2744 117),(R Z7284 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4361 u62 62) u91 91) u126 126),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1339,Z5802,Z1339,Z1339⟩,⟨Z2147,Z6907,Z2147,Z2147⟩,⟨(R u121 Z2930 121),Z7472,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4704 u62 62) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1573 15),Z6134,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2348,(R Z7028 u111 111),Z2348,Z2348⟩,⟨(R Z3234 u64 64),(R Z7751 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5414,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1857 68),Z6594,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2665,Z7186,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z341 4),Z3861,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u86 Z1209 86),(R (R Z5696 u62 62) u126 126),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2027 u111 111),Z6784,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2806,Z7334,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4508 u62 62) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1409,(R (R Z5852 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2207,(R Z6929 u111 111),Z2207,Z2207⟩,⟨(R u57 Z2955 57),(R (R Z7530 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4732 u62 62) u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1653 96),Z6210,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u15 Z2421 15),Z7053,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3355,(R (R Z7790 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3721,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1115 86),(R (R Z5472 u91 91) u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u117 Z1913 117),(R (R Z6669 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2694,Z7218,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z379 68),(R Z4196 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),Z5724,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2059,Z6844,Z2059,Z2059⟩,⟨(R u117 Z2844 117),(R Z7385 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4579 u106 106),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1452,Z5954,Z1452,Z1452⟩,⟨(R Z2240 u111 111),Z6959,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3026 121),(R Z7602 u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u86 Z895 86),Z5265,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1720,Z6294,Z1720,Z1720⟩,⟨Z2491,Z7078,Z2491,Z2491⟩,⟨Z3465,(R Z7815 u111 111),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z175,Z3775,Z175,Z175⟩,⟨Z1135,Z5531,Z1135,Z1135⟩,⟨Z1963,Z6725,Z1963,Z1963⟩,⟨Z2715,(R (R Z7256 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u14 Z453 14),Z4252,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1310,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1310,Z1310⟩,⟨Z2080,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2080,Z2080⟩,⟨Z2904,Z7442,Z2904,Z2904⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4666 u62 62) u126 126),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1500,Z6034,Z1500,Z1500⟩,⟨Z2278,(R (R Z7000 u64 64) u128 128),Z2278,Z2278⟩,⟨Z3088,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R Z964 u91 91),Z5306,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1776,Z6358,Z1776,Z1776⟩,⟨Z2560,Z7122,Z2560,Z2560⟩,⟨Z3566,(R Z7843 u111 111),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R (R Z5401 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R (R Z6490 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,(R (R Z7166 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u15 Z301 15),Z3830,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1176,(R (R Z5584 u62 62) u126 126),Z1176,Z1176⟩,⟨Z2002,(R Z6761 u111 111),Z2002,Z2002⟩,⟨(R u117 Z2751 117),(R Z7290 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4366 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1347,(R (R Z5814 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2157,Z6911,Z2157,Z2157⟩,⟨(R u121 Z2936 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4714 u62 62) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1594,Z6151,Z1594,Z1594⟩,⟨(R u14 Z2366 14),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7762 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5430 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),Z6622,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2669,Z7192,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z351 4),Z3868,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),Z5704,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2031,(R Z6790 u111 111),Z2031,Z2031⟩,⟨(R u53 Z2810 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4530,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1419 u32 32),Z5859,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2215,Z6935,Z2215,Z2215⟩,⟨(R u121 Z2981 121),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5206 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6221 u111 111),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2458,Z7060,Z2458,Z2458⟩,⟨Z3413,(R (R Z7796 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1120 86),(R (R (R Z5492 u62 62) u91 91) u126 126),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1935,Z6682,Z1935,Z1935⟩,⟨Z2698,(R (R Z7226 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z395 1),Z4220,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1254 57),Z5743,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2065,(R Z6853 u111 111),Z2065,Z2065⟩,⟨(R u117 Z2848 117),(R Z7392 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z660 14),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1472,Z5970,Z1472,Z1472⟩,⟨Z2245,(R (R Z6970 u64 64) u128 128),Z2245,Z2245⟩,⟨(R u121 Z3037 121),(R (R Z7626 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z905,(R Z5276 u106 106),Z905,Z905⟩,⟨Z1735,Z6310,Z1735,Z1735⟩,⟨(R (R Z2501 u111 111) u128 128),Z7086,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3495,Z7823,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3782,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,Z5541,Z1151,Z1151⟩,⟨Z1968,Z6733,Z1968,Z1968⟩,⟨(R u53 Z2721 53),Z7263,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4294,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1316,(R Z5776 u106 106),Z1316,Z1316⟩,⟨(R u57 Z2086 57),Z6886,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2909 u128 128),(R Z7450 u111 111),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4674,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u86 Z1531 86),Z6078,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2290 u106 106),Z7005,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3098,(R Z7702 u111 111),Z3098,Z3098⟩⟩,⟨⟨(R Z969 u91 91),Z5311,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1790,(R (R Z6398 u64 64) u128 128),Z1790,Z1790⟩,⟨Z2583,Z7128,Z2583,Z2583⟩,⟨Z3575,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32066 ok32066)
