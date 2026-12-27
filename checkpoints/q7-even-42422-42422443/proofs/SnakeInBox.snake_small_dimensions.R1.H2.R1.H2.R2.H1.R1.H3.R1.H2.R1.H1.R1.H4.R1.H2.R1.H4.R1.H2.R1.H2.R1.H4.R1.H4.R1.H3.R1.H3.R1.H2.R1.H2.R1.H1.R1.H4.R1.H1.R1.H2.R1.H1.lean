import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s27901 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 138001326563388) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439695047) (lf 990893083829141536) (lf 122609439695047) (lf 122609439695047)) (lf 1657386792662171696)) (node (node (lf 5436088337) (lf 139651802185806) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995749) (lf 1022421579353014298) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 990896383974686776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105591)) (node (node (lf 14563877013) (lf 8855256909476329340980) (lf 14563877013) (lf 14563877013)) (node (lf 103916399583387) (lf 882808887701962812) (lf 103916399583387) (lf 103916399583387)) (lf 1144037465621446862) (lf 1157564759124345056)) (node (node (lf 810742502202319010) (lf 9298140900131284402234) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13423386818) (lf 1153040261258608652) (lf 13423386818) (lf 13423386818)) (lf 1974473) (lf 3326265))) (node (node (node (lf 598033) (lf 3539327) (lf 598033) (lf 598033)) (node (lf 12819243151) (lf 1022439170599796748) (lf 12819243151) (lf 12819243151)) (node (lf 7583965257) (lf 1153040262600785952) (lf 7583965257) (lf 7583965257)) (lf 974947)) (node (node (lf 1812127763) (lf 125358956118106) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 1022435873407041568) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008925627905540248) (lf 990906279847919676) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1153056760913395896)) (node (node (lf 10805797013) (lf 139650057355316) (lf 10805797013) (lf 10805797013)) (node (lf 8389107765) (lf 1022435875420307518) (lf 8389107765) (lf 8389107765)) (lf 123709890961617) (lf 3195149)) (node (node (lf 1384489) (lf 9371909873022863589454) (lf 1384489) (lf 1384489)) (node (lf 1035941177416278210) (lf 1153043559927758862) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 2056429) (lf 3342661))) (node (node (node (lf 9597722763) (lf 117659824472116) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914660876304) (lf 1022407285298987028) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728595) (lf 7010609516003201613862) (lf 1728595) (lf 1728595)) (lf 2056419)) (node (node (lf 12147925139) (lf 139654083887216) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322647) (lf 140754334023716) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224362949183415074970) (lf 140752253911108) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304224522429)) (node (node (lf 12684796045) (lf 8043618185729653817398) (lf 12684796045) (lf 12684796045)) (node (lf 4228341815) (lf 140754334302278) (lf 4228341815) (lf 4228341815)) (lf 843875) (lf 3211543)) (node (node (lf 1515689) (lf 126458467762266) (lf 1515689) (lf 1515689)) (node (lf 14564270277) (lf 7674593214670058078230) (lf 14564270277) (lf 14564270277)) (lf 925805) (lf 3293529))) (node (node (node (lf 148435143614474) (lf 113262180548666) (lf 148435143614474) (lf 148435143614474)) (node (lf 12148170899) (lf 1022418280549646358) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 1153024870511509552) (lf 119311441748119) (lf 119311441748119)) (lf 16443547829)) (node (node (lf 1677910037) (lf 126455380754476) (lf 1677910037) (lf 1677910037)) (node (lf 12416639157) (lf 1022435874480783408) (lf 12416639157) (lf 12416639157)) (lf 69825364451407) (lf 140204310257855)) (node (node (lf 2617548835) (lf 117660227125306) (lf 2617548835) (lf 2617548835)) (node (lf 4094107681) (lf 1153002877862707212) (lf 4094107681) (lf 4094107681)) (lf 13208400242012121219110) (lf 3260709)) (node (node (lf 26941055082509) (lf 9298167937122211463254) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495254455284219972) (lf 1153024869035114522) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 8523751535) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 6936768500368374268044) (lf 1022405085738827788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131406606491791) (lf 7674692299359418548256) (lf 131406606491791) (lf 131406606491791)) (lf 16175177937)) (node (node (lf 11879456911) (lf 1867876) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 124809334964250) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348809) (lf 1153035866164822072) (lf 53332287348809) (lf 53332287348809)) (lf 2023609)) (node (node (lf 7969822190145161576596) (lf 8043618184630142189620) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029082) (lf 936852083230507068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 53332690018337) (lf 3260675)) (node (node (lf 1026919682631073957) (lf 9371954898024021098554) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1630279) (lf 6493974567954688507918) (lf 1630279) (lf 1630279)) (lf 893027) (lf 3473723))) (node (node (node (lf 1188989886728962064) (lf 113261241024556) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 12819161231) (lf 1022405085873045518) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595529) (lf 8191147092427720228900) (lf 132505178595529) (lf 132505178595529)) (lf 811059)) (node (node (lf 14161191059) (lf 139652607492186) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 140754333990944) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696389844702937114) (lf 8191327249606954909756) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1007707)) (node (node (lf 10403094669) (lf 9371909858729212428340) (lf 10403094669) (lf 10403094669)) (node (lf 103916399665325) (lf 1022425980218163268) (lf 103916399665325) (lf 103916399665325)) (lf 123709890896033) (lf 3162383)) (node (node (lf 3288670245) (lf 9298167932724164952142) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 7674674278363839266836) (lf 1646665) (lf 1646665)) (lf 2056431) (lf 3260743))) (node (node (node (lf 10403045515) (lf 131953475846196) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 1022420479438716948) (lf 16174686377) (lf 16174686377)) (node (lf 14430134419) (lf 999920074696146982) (lf 14430134419) (lf 14430134419)) (lf 1859763)) (node (node (lf 1252030384833749010) (lf 8855247897879028072492) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 9076653869361651925142) (lf 1022421580158320678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 999920076843630662) (lf 16980353243) (lf 16980353243)) (lf 9445872513900345000124)) (node (node (lf 846764701211852940) (lf 9298086854736732602422) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819325111) (lf 140752723771472) (lf 12819325111) (lf 12819325111)) (lf 1892579) (lf 3162395)) (node (node (lf 1417387) (lf 139653010145376) (lf 1417387) (lf 1417387)) (node (lf 1777865) (lf 7674674279463350894614) (lf 1777865) (lf 1777865)) (lf 7315693613) (lf 3440987))) (node (node (node (lf 13892722831) (lf 123157785346106) (lf 13892722831) (lf 13892722831)) (node (lf 12550824099) (lf 1022425977131155478) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1153030368069730352) (lf 135804250415303) (lf 135804250415303)) (lf 7986798679)) (node (node (lf 2214797333) (lf 8265105209906579554348) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 846777891659677752) (lf 12416622745) (lf 12416622745)) (lf 140202833862875) (lf 9445881521099733975230)) (node (node (lf 12013887651) (lf 131953878499386) (lf 12013887651) (lf 12013887651)) (node (lf 1441185969646010400) (lf 8191093036038052151308) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 15503777959) (lf 3227943)) (node (node (lf 90673421238059478307651596) (lf 9372081014206750490710) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 140752253567002) (lf 44535523106831) (lf 44535523106831)) (lf 8523735119) (lf 3359083)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 1022418279878557708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 1153024869437767712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17248952497)) (node (node (lf 14026940557) (lf 2080894) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 1022413883174158368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549291054346862616) (lf 7674701321951836094524) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 17248985273)) (node (node (lf 12550627475) (lf 113261777895476) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 120958896332860) (lf 1548349) (lf 1548349)) (lf 123710025212121) (lf 3383707)) (node (node (lf 10847144912192706764834) (lf 9372026955618059157562) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12027736550504451858498) (lf 1153022669206519822) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 909387) (lf 3350935))) (node (node (node (lf 1384601) (lf 123156845821996) (lf 1384601) (lf 1384601)) (node (lf 1071961176731369614) (lf 1022424877082640398) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132506252353737) (lf 8191201135623248773156) (lf 132506252353737) (lf 132506252353737)) (lf 2056437)) (node (node (lf 12013756563) (lf 138553498501216) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 846766896543399972) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350219) (lf 1153043563014766652) (lf 122610379350219) (lf 122610379350219)) (lf 2056411)) (node (node (lf 14832328845) (lf 8855446060660679245876) (lf 14832328845) (lf 14832328845)) (node (lf 139100906021037) (lf 1022439174357893188) (lf 139100906021037) (lf 139100906021037)) (lf 141302345375905) (lf 3326223)) (node (node (lf 11879653543) (lf 9371981930616901648462) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 1153030366190682132) (lf 5436416069) (lf 5436416069)) (lf 1859755) (lf 3457359))) (node (node (node (lf 7453250302387237781643) (lf 113261912113206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080961228892078224) (lf 1022435872601735188) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1761367) (lf 7674674293757002055728) (lf 1761367) (lf 1761367)) (lf 8389566565)) (node (node (lf 118209782161559) (lf 7896044227642150830124) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 1022435873809694758) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 1153040265822011472) (lf 53332690034775) (lf 53332690034775)) (lf 14093884496544902529118)) (node (node (lf 990895282450497676) (lf 8265105215404137693238) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 139650796044470) (lf 140752723837016) (lf 139650796044470) (lf 139650796044470)) (lf 13134604257418382426180) (lf 3178785)) (node (node (lf 1400995) (lf 139653412798566) (lf 1400995) (lf 1400995)) (node (lf 13893198019) (lf 1153029266813255702) (lf 13893198019) (lf 13893198019)) (lf 16175177957) (lf 3318163))) (node (node (node (lf 1140973581) (lf 139650460008506) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 1022439171270885398) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631447) (lf 140752253747248) (lf 122609976631447) (lf 122609976631447)) (lf 2023639)) (node (node (lf 5972959257) (lf 9371927868729675431980) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 1022425979412856888) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 122610245099727) (lf 141304359002353)) (node (node (lf 55528894341157) (lf 8265105217603160948794) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1153018271025725452) (lf 13624713411) (lf 13624713411)) (lf 1974503) (lf 3440941)) (node (node (lf 103915460059301) (lf 9372081016405773746266) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 7010555469509138186272) (lf 114912858300615) (lf 114912858300615)) (lf 17114718439) (lf 3408241)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 11879669903) (lf 1022425976460066828) (lf 11879669903) (lf 11879669903)) (node (lf 6510223439) (lf 990899680899006496) (lf 6510223439) (lf 6510223439)) (lf 974965)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 1022421579755667488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 990899682778054716) (lf 14564384969) (lf 14564384969)) (lf 2105561)) (node (node (lf 14698373275) (lf 123157382692916) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 140752723607612) (lf 33539064504365) (lf 33539064504365)) (lf 123710025179345) (lf 3260681)) (node (node (lf 15503515811) (lf 139651802185806) (lf 15503515811) (lf 15503515811)) (node (lf 118211393151171) (lf 8191291195521168441358) (lf 118211393151171) (lf 118211393151171)) (lf 614443) (lf 3547567))) (node (node (node (lf 1138699) (lf 139649520484396) (lf 1138699) (lf 1138699)) (node (lf 3288703017) (lf 124809334865934) (lf 3288703017) (lf 3288703017)) (node (lf 1080978823360086160) (lf 1153018272770555942) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2056439)) (node (node (lf 1243022086067363858) (lf 139653278580836) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 105015642841255) (lf 1022431475628900388) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1153043563148984382) (lf 122610245001371) (lf 122610245001371)) (lf 14020088513050675347516)) (node (node (lf 14832378005) (lf 9298185932829023305780) (lf 14832378005) (lf 14832378005)) (node (lf 16980091061) (lf 1022435875957178438) (lf 16980091061) (lf 16980091061)) (lf 9445746397716005126304) (lf 3277077)) (node (node (lf 12416524453) (lf 131955757547606) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 140752253517844) (lf 14027399367) (lf 14027399367)) (lf 9224444023323630321834) (lf 3178841))) (node (node (node (lf 95117487743115) (lf 125356540198966) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959873587) (lf 1022405086409916438) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 7010609521500759752752) (lf 48934106488855) (lf 48934106488855)) (lf 2007269)) (node (node (lf 963870386017198226) (lf 9298086849239174463532) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825639465) (lf 1022420481317765168) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 999920078051590232) (lf 69825498701911) (lf 69825498701911)) (lf 115457101795695841518534718)) (node (node (lf 1297089471455625232) (lf 8043708259921224646714) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228325425) (lf 140752723886174) (lf 4228325425) (lf 4228325425)) (lf 16443547813) (lf 3326241)) (node (node (lf 12550758539) (lf 9298140915524447191126) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 990910675344359446) (lf 14698504331) (lf 14698504331)) (lf 15906676909) (lf 3490145))) (node (node (node (lf 2214731789) (lf 123159127523406) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 1022413882771505178) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 990895284463042616) (lf 135804653068439) (lf 135804653068439)) (lf 17114783927)) (node (node (lf 12416393367) (lf 9371981911925203976236) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559987) (lf 140752723574840) (lf 105016045559987) (lf 105016045559987)) (lf 9371954918371161194702) (lf 141304358904033)) (node (node (lf 99517145063587) (lf 9298122885732774887482) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161633475) (lf 8191201122429109239820) (lf 14161633475) (lf 14161633475)) (lf 1974501) (lf 3473717)) (node (node (lf 130304007577765) (lf 9372081019704308629600) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 1153018272367902752) (lf 114912858267791) (lf 114912858267791)) (lf 2089199) (lf 3359091))))) (node (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 130304812884133) (lf 1022395190134030348) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439694991) (lf 8191183119025716002848) (lf 122609439694991) (lf 122609439694991)) (lf 13577312605488510795824)) (node (node (lf 5436219409) (lf 1753174) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 1022424877887946778) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061472918) (lf 1153025970560024632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249001689)) (node (node (lf 12416458905) (lf 7600896326860307644468) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276699) (lf 1022424880169648188) (lf 105015911276699) (lf 105015911276699)) (lf 1144036915530088654) (lf 3162371)) (node (node (lf 1026915284316102818) (lf 9371927876426256826426) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125357748953282) (lf 999920072951316492) (lf 125357748953282) (lf 125357748953282)) (lf 1974441) (lf 3359035))) (node (node (node (lf 335897) (lf 98967589650476) (lf 335897) (lf 335897)) (node (lf 16040583345) (lf 140752723214348) (lf 16040583345) (lf 16040583345)) (node (lf 7584096337) (lf 999920074293493792) (lf 7584096337) (lf 7584096337)) (lf 974931)) (node (node (lf 10134659219) (lf 126458467762266) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 124809335013408) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 8191291220809935880252) (lf 1794139) (lf 1794139)) (lf 2056315)) (node (node (lf 10805797005) (lf 8043744285419708792884) (lf 10805797005) (lf 10805797005)) (node (lf 8389107757) (lf 1022439173955239998) (lf 8389107757) (lf 8389107757)) (lf 141302345474265) (lf 3244301)) (node (node (lf 2751782949) (lf 8265123242996786741326) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575462789314) (lf 7674566191972782178324) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1941707) (lf 3162439))) (node (node (node (lf 10403029131) (lf 119858847760436) (lf 10403029131) (lf 10403029131)) (node (lf 11879686313) (lf 1022413882368851988) (lf 11879686313) (lf 11879686313)) (node (lf 6107619411) (lf 1153024869840420902) (lf 6107619411) (lf 6107619411)) (lf 2056403)) (node (node (lf 12147957909) (lf 139654889193596) (lf 12147957909) (lf 12147957909)) (node (lf 135801968320663) (lf 1022418281623388198) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 990906280519008326) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139104127525053)) (node (node (lf 14832279693) (lf 8855274924974350483510) (lf 14832279693) (lf 14832279693)) (node (lf 8523341883) (lf 1022435876628267088) (lf 8523341883) (lf 8523341883)) (lf 811075) (lf 3227927)) (node (node (lf 1400875) (lf 138553095848026) (lf 1400875) (lf 1400875)) (node (lf 1646789) (lf 6936768487716607623190) (lf 1646789) (lf 1646789)) (lf 7584194605) (lf 3342681))) (node (node (node (lf 1216014781417381898) (lf 1523770) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 12550856883) (lf 846759199962005526) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 990896383437815856) (lf 122610110881991) (lf 122610110881991)) (lf 8523800679)) (node (node (lf 2214797335) (lf 131952938975276) (lf 2214797335) (lf 2214797335)) (node (lf 12416639145) (lf 124809335144496) (lf 12416639145) (lf 12416639145)) (lf 69825364418639) (lf 140203773386943)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (node (lf 4094042145) (lf 6493974566855176880140) (lf 4094042145) (lf 4094042145)) (lf 108203214782563297027211302) (lf 3309861)) (node (node (lf 33538393350157) (lf 9371954913417183887446) (lf 33538393350157) (lf 33538393350157)) (node (lf 1495254455284219916) (lf 1153029267081691162) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 7584211023) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 8707709976289488486564) (lf 1022407284762116108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 7969840204539308245024) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175177905)) (node (node (lf 14026940559) (lf 1884262) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 140752723329050) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438467608) (lf 999920075904106552) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 16577667257)) (node (node (lf 1269787) (lf 8264979113515059462196) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1022431477239513148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 53332689952801) (lf 3416479)) (node (node (lf 1368103) (lf 9298185936127558189114) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 7674566188674247294990) (lf 56630687948871) (lf 56630687948871)) (lf 893003) (lf 3506491))) (node (node (node (lf 1253521) (lf 1409068) (lf 1253521) (lf 1253521)) (node (lf 855780697633505422) (lf 1022413881966198798) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132506252353743) (lf 1153018272636338212) (lf 132506252353743) (lf 132506252353743)) (lf 679987)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 1022408385884373028) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388194831515674) (lf 1153040264479834172) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1007675)) (node (node (lf 12684845205) (lf 8265123228703135580212) (lf 12684845205) (lf 12684845205)) (node (lf 12685107381) (lf 1022431477776384068) (lf 12685107381) (lf 12685107381)) (lf 141302345474209) (lf 3211535)) (node (node (lf 3825541157) (lf 9371954909019137376334) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 7674692292762348781588) (lf 4899528773) (lf 4899528773)) (lf 1958091) (lf 3293511))) (node (node (node (lf 13624270987) (lf 138550545711156) (lf 13624270987) (lf 13624270987)) (node (lf 16174686353) (lf 1022421578950361108) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 140752253665318) (lf 14698569923) (lf 14698569923)) (lf 1728691)) (node (node (lf 1252047977019793426) (lf 9371756731943835041836) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 9076626847213796245654) (lf 1022424878693253158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980386013) (lf 140752253927494) (lf 16980386013) (lf 16980386013)) (lf 9445872513899808129212)) (node (node (lf 990879889287708812) (lf 117659958689846) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200551866551) (lf 140754334384208) (lf 140200551866551) (lf 140200551866551)) (lf 1859779) (lf 3195163)) (node (node (lf 11611234467) (lf 126459138850916) (lf 11611234467) (lf 11611234467)) (node (lf 647243) (lf 7010609507207108591638) (lf 647243) (lf 647243)) (lf 1024109) (lf 3473755))) (node (node (node (lf 13892706443) (lf 126456320278586) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 1022431474689376278) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1153035865627951152) (lf 119311441649815) (lf 119311441649815)) (lf 7986667575)) (node (node (lf 3825410069) (lf 9298122878036193493036) (lf 3825410069) (lf 3825410069)) (node (lf 833265998702641304) (lf 1022420481854636088) (lf 833265998702641304) (lf 833265998702641304)) (lf 123710025162959) (lf 9445881521099197104318)) (node (node (lf 8338730055520019054755) (lf 138550948364346) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 1153011673955860492) (lf 1597507) (lf 1597507)) (lf 9076870067985174806694) (lf 3309863)) (node (node (lf 97318390292645) (lf 8855446081551400173658) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784527) (lf 7674584212968361459744) (lf 52232238784527) (lf 52232238784527)) (lf 17114734831) (lf 3457387)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 846753702403866636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 7674701306558673305632) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16174948529)) (node (node (lf 11879587985) (lf 119861129461846) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 1022418281220735008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 990896384243122236) (lf 123709622509769) (lf 123709622509769)) (lf 2007257)) (node (node (lf 14698111123) (lf 8265069185507607035956) (lf 14698111123) (lf 14698111123)) (node (lf 4094124085) (lf 124809335242812) (lf 4094124085) (lf 4094124085)) (lf 123710025212113) (lf 3178761)) (node (node (lf 1324114369164140578) (lf 9372080998813587701818) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12027736550504854519879) (lf 1153024868229808142) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 909355) (lf 3375425))) (node (node (node (lf 1646745) (lf 125355869110316) (lf 1646745) (lf 1646745)) (node (lf 1071961176731336846) (lf 1022425976594284558) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132506252353681) (lf 1153024869706203172) (lf 132506252353681) (lf 132506252353681)) (lf 2007267)) (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1022420480512458788) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 990906279982137406) (lf 122610379350171) (lf 122610379350171)) (lf 2056379)) (node (node (lf 14832607387) (lf 9298167918430513791028) (lf 14832607387) (lf 14832607387)) (node (lf 16980091067) (lf 140752723673156) (lf 16980091067) (lf 16980091067)) (lf 9445746397716005191888) (lf 3178773)) (node (node (lf 12416524455) (lf 9372026966613175435342) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 990906277163565076) (lf 5973286981) (lf 5973286981)) (lf 2056395) (lf 3178833))) (node (node (node (lf 1155085) (lf 1490998) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 124809334915092) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 990893084902883376) (lf 48934106587159) (lf 48934106587159)) (lf 8389566517)) (node (node (lf 118209782145171) (lf 8043618180232095678508) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 140752723427366) (lf 3825655861) (lf 3825655861)) (node (lf 53332690034767) (lf 999920077514719312) (lf 53332690034767) (lf 53332690034767)) (lf 14093884496544902529086)) (node (node (lf 990895282853150860) (lf 8486466144289054965814) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228358201) (lf 140754334449752) (lf 4228358201) (lf 4228358201)) (lf 13134604257418382426148) (lf 3211553)) (node (node (lf 1532075) (lf 139654083887216) (lf 1532075) (lf 1532075)) (node (lf 14698537163) (lf 990900779739562006) (lf 14698537163) (lf 14698537163)) (lf 16980517101) (lf 3375457))) (node (node (node (lf 2214731791) (lf 1687630) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286613) (lf 140752723296278) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 1153043562209460272) (lf 118211661586583) (lf 118211661586583)) (lf 2023607)) (node (node (lf 5973155865) (lf 9371954890327439704108) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665754) (lf 1022431476971077688) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 140202699612375) (lf 141304359002337)) (node (node (lf 10773132750418941878306) (lf 8412679170193105797178) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14161584323) (lf 7674674273965792755724) (lf 14161584323) (lf 14161584323)) (lf 16175128745) (lf 3457325)) (node (node (lf 95119232770189) (lf 9371972933313251541088) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945547) (lf 7674638256163890004000) (lf 122609573945547) (lf 122609573945547)) (lf 16040911055) (lf 3441009)))) (node (node (node (node (lf 106663500726410) (lf 3441023) (lf 106663500726410) (lf 106663500726410)) (node (lf 12819243175) (lf 1022431474018287628) (lf 12819243175) (lf 12819243175)) (node (lf 7583965263) (lf 990906277968871456) (lf 7583965263) (lf 7583965263)) (lf 958563)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 1022424878290599968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 1153029269363392572) (lf 14564384921) (lf 14564384921)) (lf 2105529)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860085) (lf 140754334220348) (lf 68723570860085) (lf 68723570860085)) (lf 123710025179297) (lf 3293449)) (node (node (lf 127005875298467) (lf 8043744299713359953998) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486173379) (lf 1153035863346249742) (lf 127007486173379) (lf 127007486173379)) (lf 109412288176133264657432618) (lf 3178821))) (node (node (node (lf 1006739467) (lf 100067638165556) (lf 1006739467) (lf 1006739467)) (node (lf 7583703085) (lf 1022439170734014478) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898670224) (lf 6936804525309719674918) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023651)) (node (node (lf 151734215417874) (lf 131956831289446) (lf 151734215417874) (lf 151734215417874)) (node (lf 105015642841239) (lf 1022435873675477028) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675210) (lf 990900782826569796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1711436586065756220)) (node (node (lf 12684894349) (lf 9371972909123995729972) (lf 12684894349) (lf 12684894349)) (node (lf 16980091053) (lf 124809335324742) (lf 16980091053) (lf 16980091053)) (lf 9445746397715736690848) (lf 3293461)) (node (node (lf 1384613) (lf 138552827412566) (lf 1384613) (lf 1384613)) (node (lf 14564270279) (lf 1153043560330412052) (lf 14564270279) (lf 14564270279)) (lf 1941613) (lf 3211609))) (node (node (node (lf 11610988683) (lf 126456051843126) (lf 11610988683) (lf 11610988683)) (node (lf 12282405043) (lf 1022407285433204758) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 7674692308155511570480) (lf 52232641372183) (lf 52232641372183)) (lf 2007221)) (node (node (lf 117659959230615) (lf 117659287601196) (lf 117659959230615) (lf 117659959230615)) (node (lf 3825639449) (lf 1022424879364341808) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701903) (lf 140752254074968) (lf 69825498701903) (lf 69825498701903)) (lf 141304358953151)) (node (node (lf 15100813465) (lf 8265069188806141919290) (lf 15100813465) (lf 15100813465)) (node (lf 4228325409) (lf 140754334498910) (lf 4228325409) (lf 4228325409)) (lf 15369543845) (lf 3178789)) (node (node (lf 1417261) (lf 9371927891819419615318) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 999920073622405142) (lf 981897982089117834) (lf 981897982089117834)) (lf 16980484269) (lf 3375461))) (node (node (node (lf 3288473613) (lf 125358150811726) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 1022418280818081818) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 8191201146618365050936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577781975)) (node (node (lf 14563877015) (lf 9372026947921477763116) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559979) (lf 140754334187576) (lf 105016045559979) (lf 105016045559979)) (lf 1008928926708973774) (lf 17249050865)) (node (node (lf 99517413499043) (lf 9371909862027747311674) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 1153024868095590412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175112361) (lf 3178809)) (node (node (lf 103915728511117) (lf 9371981942711529554020) (lf 103915728511117) (lf 103915728511117)) (node (lf 131406606508239) (lf 6936804522011184791584) (lf 131406606508239) (lf 131406606508239)) (lf 1958095) (lf 3424627))))) (node (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 130303739076749) (lf 1022398488668962828) (lf 130303739076749) (lf 130303739076749)) (node (lf 131406606491847) (lf 1153022670414479392) (lf 131406606491847) (lf 131406606491847)) (lf 16175194321)) (node (node (lf 9731956877) (lf 1785946) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 1022431474957811738) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1153030368606601272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249001657)) (node (node (lf 14563942553) (lf 102266661453876) (lf 14563942553) (lf 14563942553)) (node (lf 105015911211163) (lf 891816086956720188) (lf 105015911211163) (lf 105015911211163)) (lf 1843297) (lf 3187075)) (node (node (lf 1026919682362613922) (lf 8855446063959214129210) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15302435010) (lf 140752253452300) (lf 15302435010) (lf 15302435010)) (lf 1080990369708572840) (lf 3391803))) (node (node (node (lf 598041) (lf 100067101294636) (lf 598041) (lf 598041)) (node (lf 16040468623) (lf 140754333827084) (lf 16040468623) (lf 16040468623)) (node (lf 101553901350691461298454544) (lf 140752253616160) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 974899)) (node (node (lf 10403094675) (lf 131956025983066) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1022439171941974048) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 1153035866433257532) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1024123)) (node (node (lf 12684894363) (lf 8265105214304626065460) (lf 12684894363) (lf 12684894363)) (node (lf 68723570810925) (lf 140752723623998) (lf 68723570810925) (lf 68723570810925)) (lf 123709890961569) (lf 3260685)) (node (node (lf 3288670247) (lf 9298140911126400680014) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575865450695) (lf 7674584206371291693076) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1941675) (lf 3211591))) (node (node (node (lf 11476770955) (lf 123157382692916) (lf 11476770955) (lf 11476770955)) (node (lf 11879686289) (lf 1022418280415428628) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 7674701309857208188966) (lf 14698602707) (lf 14698602707)) (lf 2056371)) (node (node (lf 98966248267922) (lf 6862999537914772619308) (lf 98966248267922) (lf 98966248267922)) (node (lf 7010591510958326464662) (lf 846767996055027750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 1153035867104346182) (lf 139103322218715) (lf 139103322218715)) (lf 9445872513900345131228)) (node (node (lf 14832607381) (lf 9297996782744185028662) (lf 14832607381) (lf 14832607381)) (node (lf 8523341879) (lf 124809335406672) (lf 8523341879) (lf 8523341879)) (lf 811043) (lf 3277079)) (node (node (lf 3959791659) (lf 131956428636256) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 1153018271696814102) (lf 14564335817) (lf 14564335817)) (lf 8389501029) (lf 3359067))) (node (node (node (lf 148439304364042) (lf 117660227125306) (lf 148439304364042) (lf 148439304364042)) (node (lf 12282388643) (lf 1022421579084578838) (lf 12282388643) (lf 12282388643)) (node (lf 135804653084887) (lf 1153025970023153712) (lf 135804653084887) (lf 135804653084887)) (lf 8523800663)) (node (node (lf 3825410071) (lf 139649520484396) (lf 3825410071) (lf 3825410071)) (node (lf 12416639129) (lf 140752723509296) (lf 12416639129) (lf 12416639129)) (lf 123710025195735) (lf 9445881521099734106334)) (node (node (lf 12013838499) (lf 123157785346106) (lf 12013838499) (lf 12013838499)) (node (lf 3825606689) (lf 7674566187574735667212) (lf 3825606689) (lf 3825606689)) (lf 16040911047) (lf 3162407)) (node (node (lf 33538124849165) (lf 9371972927815693402198) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 1153030366593335322) (lf 1695823) (lf 1695823)) (lf 8523735143) (lf 3424615)))) (node (node (node (node (lf 1161964990027153418) (lf 3441021) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 8707655931444491223180) (lf 1022408384273760268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 990895282852429856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507057660081)) (node (node (lf 10805715085) (lf 1966192) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025301) (lf 1022407286104293408) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549287205854838808) (lf 140752253812792) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 2105589)) (node (node (lf 1270046982567772170) (lf 8412553066105004310580) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224218816401005428890) (lf 972880880249536572) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 53332287299617) (lf 3514795)) (node (node (lf 1324087979945549858) (lf 9371972912422530613306) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 12027664488512367419458) (lf 1153018271159943182) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 892971) (lf 3522875))) (node (node (node (lf 1384593) (lf 117659287601196) (lf 1384593) (lf 1384593)) (node (lf 1071961176731369638) (lf 846754801915494414) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085573265) (lf 7674674287159932289060) (lf 123709085573265) (lf 123709085573265)) (lf 111830139851395718072385586)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 1022413883442593828) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825607806998102042) (lf 999920076172542012) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2072827)) (node (node (lf 14832328853) (lf 8855419039062914973748) (lf 14832328853) (lf 14832328853)) (node (lf 139100906021045) (lf 1022435875822960708) (lf 139100906021045) (lf 139100906021045)) (lf 123709622460577) (lf 3244303)) (node (node (lf 3825606697) (lf 8486529207877977800782) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 1153024868632461332) (lf 5436416071) (lf 5436416071)) (lf 1958059) (lf 3342663))) (node (node (node (lf 11476885643) (lf 139650057355316) (lf 11476885643) (lf 11476885643)) (node (lf 132503030833321) (lf 1022424877485293588) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569875) (lf 6936804530807277813808) (lf 14698569875) (lf 14698569875)) (lf 9224480056518695862450)) (node (node (lf 10256777044238889312274) (lf 8855256905078282829868) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 9076653869361651826838) (lf 1022425978204897318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553499295962) (lf 1153043563685855302) (lf 138553499295962) (lf 138553499295962)) (lf 9335178535360133824700)) (node (node (lf 990895282853200020) (lf 119858981978166) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 17114325179) (lf 124809335472216) (lf 17114325179) (lf 17114325179)) (lf 1859747) (lf 3244315)) (node (node (lf 12550774955) (lf 131956697071716) (lf 12550774955) (lf 12550774955)) (node (lf 745547) (lf 1153024868766679062) (lf 745547) (lf 745547)) (lf 8389500973) (lf 3490139))) (node (node (node (lf 113259362508938) (lf 131953878499386) (lf 113259362508938) (lf 113259362508938)) (node (lf 6863008549520194945170) (lf 1022435872735952918) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415255) (lf 1153040263674527792) (lf 135804250415255) (lf 135804250415255)) (lf 2089207)) (node (node (lf 5972893717) (lf 9371909854331165917228) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 1022421581366280248) (lf 1531963) (lf 1531963)) (lf 140202833862871) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 7674638245168773726220) (lf 4765294659) (lf 4765294659)) (lf 16175128805) (lf 3326247)) (node (node (lf 103915728511147) (lf 9298167939321234718810) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232104501263) (lf 6789194540624220913696) (lf 52232104501263) (lf 52232104501263)) (lf 16175194319) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 11879669927) (lf 1022420478901846028) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092016033906830) (lf 990896382364074016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419117745)) (node (node (lf 14027071633) (lf 123159664394326) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 846764697520144416) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272279) (lf 8191210156016643063868) (lf 15101272279) (lf 15101272279)) (lf 2007225)) (node (node (lf 12550627467) (lf 8855364995867386429492) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 999902478013808700) (lf 4094124077) (lf 4094124077)) (lf 141302345490653) (lf 3211529)) (node (node (lf 11342766243) (lf 117661569302606) (lf 11342766243) (lf 11342766243)) (node (lf 12027736550504854511682) (lf 1153029266276384782) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 811083) (lf 3408193))) (node (node (node (lf 1646761) (lf 131952938975276) (lf 1646761) (lf 1646761)) (node (lf 1071961176328683662) (lf 1022431474152505358) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1080987069898670280) (lf 1153035864822644772) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2007251)) (node (node (lf 7748434236364146507923) (lf 131956697071716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1130506871569350692) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 999920076306759742) (lf 121510733439131) (lf 121510733439131)) (lf 2072701)) (node (node (lf 10805747853) (lf 9371954894725486215220) (lf 10805747853) (lf 10805747853)) (node (lf 12685058221) (lf 140754334285892) (lf 12685058221) (lf 12685058221)) (lf 8302034753247350751392) (lf 3195157)) (node (node (lf 1384615) (lf 9372081009808703979598) (lf 1384615) (lf 1384615)) (node (lf 5973352521) (lf 1153035863748902932) (lf 5973352521) (lf 5973352521)) (lf 2056363) (lf 3244369))) (node (node (node (lf 3020038157) (lf 117659958689846) (lf 3020038157) (lf 3020038157)) (node (lf 3691421747) (lf 140752723279892) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 8191183127821809025072) (lf 52232775721031) (lf 52232775721031)) (lf 7852564533)) (node (node (lf 100065759912082) (lf 8412553061706957799468) (lf 100065759912082) (lf 100065759912082)) (node (lf 31339772813353) (lf 1022418282294476848) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825498701915) (lf 140752254009424) (lf 69825498701915) (lf 69825498701915)) (lf 14093884496544902398014)) (node (node (lf 1318945) (lf 9371954895824997842998) (lf 1318945) (lf 1318945)) (node (lf 4228358193) (lf 17181728988) (lf 4228358193) (lf 4228358193)) (lf 15906676933) (lf 3244321)) (node (node (lf 1400971) (lf 139654889193596) (lf 1400971) (lf 1400971)) (node (lf 13893197963) (lf 990906277297782806) (lf 13893197963) (lf 13893197963)) (lf 16175177901) (lf 3408225))) (node (node (node (lf 3288473615) (lf 117661569302606) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 140754333909014) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 7010609525898806263864) (lf 135804653068487) (lf 135804653068487)) (lf 17114783975)) (node (node (lf 10268893333) (lf 9298185928430976794668) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 1022435875017654328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 140202699612367) (lf 17249067249)) (node (node (lf 10773348923201055662114) (lf 8486466146488078221370) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13624729795) (lf 1153022669072302092) (lf 13624729795) (lf 13624729795)) (lf 1892553) (lf 3309873)) (node (node (lf 103915728511141) (lf 9371981940512506298464) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 990888685782564896) (lf 114912858300559) (lf 114912858300559)) (lf 1958119) (lf 3457393)))) (node (node (node (node (lf 204817) (lf 3473791) (lf 204817) (lf 204817)) (node (lf 11879637135) (lf 1022435872064864268) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192783) (lf 1153035864554209312) (lf 62128917192783) (lf 62128917192783)) (lf 958547)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1022425977802244128) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1153030368875036732) (lf 15101272265) (lf 15101272265)) (lf 17248755897)) (node (node (lf 120409073868939) (lf 131953475846196) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860077) (lf 1022424880303865918) (lf 68723570860077) (lf 68723570860077)) (lf 123710025113761) (lf 3326217)) (node (node (lf 15503646887) (lf 8265105228598277226574) (lf 15503646887) (lf 15503646887)) (node (lf 127008023109831) (lf 999920073085534222) (lf 127008023109831) (lf 127008023109831)) (lf 1958125) (lf 3195205))) (node (node (node (lf 1812045835) (lf 102266661453876) (lf 1812045835) (lf 1812045835)) (node (lf 7583703081) (lf 140754333843470) (lf 7583703081) (lf 7583703081)) (node (lf 8855446076609906933904) (lf 7674674288259443916838) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023635)) (node (node (lf 1243022086067363858) (lf 138553901154406) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 100617327796375) (lf 124809335046180) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 1153035866970128452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1711436586065690684)) (node (node (lf 14832377997) (lf 9298194940028278063156) (lf 14832377997) (lf 14832377997)) (node (lf 1135011022429913260) (lf 1022439174492110918) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 9445746396616225063072) (lf 3326229)) (node (node (lf 12416589993) (lf 139652339056726) (lf 12416589993) (lf 12416589993)) (node (lf 1646791) (lf 7674566193072293806102) (lf 1646791) (lf 1646791)) (lf 7584194661) (lf 3227993))) (node (node (node (lf 11611021453) (lf 131953610063926) (lf 11611021453) (lf 11611021453)) (node (lf 12550840499) (lf 1022408384944848918) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 990895283926171696) (lf 122610110882003) (lf 122610110882003)) (lf 16980549861)) (node (node (lf 117659959222418) (lf 119858310889516) (lf 117659959222418) (lf 117659959222418)) (node (lf 11511025036863824265240) (lf 1022425978875985968) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232909938767) (lf 1153043564893814872) (lf 52232909938767) (lf 52232909938767)) (lf 141304358887615)) (node (node (lf 15100813457) (lf 8855364999165921312826) (lf 15100813457) (lf 15100813457)) (node (lf 4228259873) (lf 5903597691702104670220) (lf 4228259873) (lf 4228259873)) (lf 9003074083391570215076) (lf 3195173)) (node (node (lf 26941055131661) (lf 8412724221582542372950) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436432397) (lf 140752253534230) (lf 5436432397) (lf 5436432397)) (lf 1135039063399366828) (lf 3391845))) (node (node (node (lf 5435957261) (lf 126457662455886) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 846761398985261082) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 1153024871048380472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577781943)) (node (node (lf 10805780629) (lf 9372080991117006307372) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559963) (lf 855787289937690684) (lf 105016045559963) (lf 105016045559963)) (lf 1144037465621479638) (lf 17249050849)) (node (node (lf 99517413531813) (lf 8265123232001670463546) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 8191291194421656813580) (lf 1613893) (lf 1613893)) (lf 1876169) (lf 3211577)) (node (node (lf 130304812916909) (lf 9372081021903331885156) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609573945487) (lf 7010591498306157215776) (lf 122609573945487) (lf 122609573945487)) (lf 1974385) (lf 3506547))))) (node (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 130304812884109) (lf 1022399588180606988) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439662223) (lf 7010609512704666730528) (lf 122609439662223) (lf 122609439662223)) (lf 16175194289)) (node (node (lf 10805715087) (lf 1835104) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 1022435873004388378) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 990906279579484216) (lf 1777753) (lf 1777753)) (lf 2023641)) (node (node (lf 14564139161) (lf 7896044232040197341236) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 1022425979681292348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 53332690018385) (lf 3195139)) (node (node (lf 1026919682631049378) (lf 9298167921729048674362) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15302459589) (lf 1153043559793541132) (lf 15302459589) (lf 15302459589)) (lf 909421) (lf 3440955))) (node (node (node (lf 598057) (lf 102266124582956) (lf 598057) (lf 598057)) (node (lf 12819193999) (lf 1022398488803180558) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573321) (lf 1153043561135718432) (lf 123709085573321) (lf 123709085573321)) (lf 811091)) (node (node (lf 12013707411) (lf 138553095848026) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 140752723378208) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696389844703002650) (lf 990910677894496316) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1040507)) (node (node (lf 14832378011) (lf 9298122882434240004148) (lf 14832378011) (lf 14832378011)) (node (lf 11658900734477227950124) (lf 140754334236734) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 141302345474257) (lf 3293453)) (node (node (lf 3825541159) (lf 9371927887421373104206) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575865442498) (lf 1153018271562596372) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1958115) (lf 3227975))) (node (node (node (lf 13624254603) (lf 126455917625396) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 846758100450377748) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 1153035864956862502) (lf 14430134467) (lf 14430134467)) (lf 1859795)) (node (node (lf 1237015) (lf 8043591158634331406380) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1022420480646676518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 990910678565584966) (lf 15101305051) (lf 15101305051)) (lf 9445872513900345131196)) (node (node (lf 14832607373) (lf 113261912113206) (lf 14832607373) (lf 14832607373)) (node (lf 69823216705591) (lf 1022439175163199568) (lf 69823216705591) (lf 69823216705591)) (lf 1876195) (lf 3326231)) (node (node (lf 3959775243) (lf 138553498501216) (lf 3959775243) (lf 3959775243)) (node (lf 1712329) (lf 6936804516513626652694) (lf 1712329) (lf 1712329)) (lf 893029) (lf 3391835))) (node (node (node (lf 9731956875) (lf 119859250413626) (lf 9731956875) (lf 9731956875)) (node (lf 12282388627) (lf 1022424877619511318) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 1153029268558086192) (lf 122610110881943) (lf 122610110881943)) (lf 8523800631)) (node (node (lf 5972893719) (lf 8043744281021662281772) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 140754334122032) (lf 12416622761) (lf 12416622761)) (lf 123710025195727) (lf 9445881521099734106302)) (node (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (node (lf 1441185969646010416) (lf 990879888347234316) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 16577781927) (lf 3211559)) (node (node (lf 90673421238059478307651620) (lf 9298194958719975735382) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 1153035864151556122) (lf 52232238784583) (lf 52232238784583)) (lf 7449927759) (lf 3457383)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 1022413881831981068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781587041621250719886) (lf 8191201133424225517600) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17248952529)) (node (node (lf 11879456909) (lf 2064508) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 1022408385615937568) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438467608) (lf 1153043562746331192) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17248985305)) (node (node (lf 1270064574753816586) (lf 9371783757939645825076) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227823600260169882) (lf 1022435875286089788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1585320401457315920) (lf 3547567)) (node (node (lf 1324114368224616482) (lf 9298194943326812946490) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 12027736546106405347394) (lf 7674674275065304383502) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 909411) (lf 3309885))) (node (node (node (lf 1646737) (lf 119858310889516) (lf 1646737) (lf 1646737)) (node (lf 1071953479747289230) (lf 1022420479036063758) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178595473) (lf 7674692301558441803812) (lf 132505178595473) (lf 132505178595473)) (lf 2023669)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 1022418281489170468) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350227) (lf 140752253845564) (lf 122610379350227) (lf 122610379350227)) (lf 2089211)) (node (node (lf 12684845197) (lf 9371927873127721943092) (lf 12684845197) (lf 12684845197)) (node (lf 12685107373) (lf 124809335308356) (lf 12685107373) (lf 12685107373)) (lf 141302345441441) (lf 3260687)) (node (node (lf 11342766245) (lf 9371972923417646891086) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 1153029266679037972) (lf 5973286983) (lf 5973286983)) (lf 1859787) (lf 3457357))) (node (node (node (lf 13624369291) (lf 102266795671606) (lf 13624369291) (lf 13624369291)) (node (lf 132503030833297) (lf 1022431474555158548) (lf 132503030833297) (lf 132503030833297)) (node (lf 981902380672499858) (lf 7010591507102250238000) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007157)) (node (node (lf 118207768879251) (lf 102266124582956) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 1022431475763118118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 990910679236673616) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 990895282853200012) (lf 139650191573046) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 17114325175) (lf 1022439175700070488) (lf 17114325175) (lf 17114325175)) (lf 1876069) (lf 3277083)) (node (node (lf 11611234443) (lf 139653278580836) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 7674701301061115166742) (lf 6107553867) (lf 6107553867)) (lf 892973) (lf 3539291))) (node (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 124809334931478) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 999920075367235632) (lf 122609976631495) (lf 122609976631495)) (lf 2023655)) (node (node (lf 3825475609) (lf 8265123224305089069100) (lf 3825475609) (lf 3825475609)) (node (lf 34638710399003) (lf 1022424879901212728) (lf 34638710399003) (lf 34638710399003)) (lf 140202833862863) (lf 17249067261)) (node (node (lf 55528894308389) (lf 8043744288718243676218) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 8191147079233580695564) (lf 13356277955) (lf 13356277955)) (lf 1892581) (lf 3375405)) (node (node (lf 97318390292621) (lf 9371954915616207143002) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 6936768493214165762080) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1974511) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 12819243179) (lf 1022424876948422668) (lf 12819243179) (lf 12819243179)) (node (lf 1712209) (lf 1153025968949411872) (lf 1712209) (lf 1712209)) (lf 9445818464107209818288)) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1022420480244023328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 1153025970828460092) (lf 123709622509721) (lf 123709622509721)) (lf 16443449529)) (node (node (lf 14698111115) (lf 117659824472116) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 140750105632828) (lf 8389107771) (lf 8389107771)) (lf 123710025212065) (lf 3227913)) (node (node (lf 12282290339) (lf 119860592590926) (lf 12282290339) (lf 12282290339)) (node (lf 118211393167559) (lf 1153030365788028942) (lf 118211393167559) (lf 118211393167559)) (lf 811051) (lf 3522881))) (node (node (node (lf 109962438312080) (lf 138550008840236) (lf 109962438312080) (lf 109962438312080)) (node (lf 1450033) (lf 1022435872199081998) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 140752253648932) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007219)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 1022424878559035428) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 140752253861950) (lf 122610245066907) (lf 122610245066907)) (lf 1711436586065756268)) (node (node (lf 12684894357) (lf 8855464075059188760628) (lf 12684894357) (lf 12684894357)) (node (lf 139100905971885) (lf 1022431477910601798) (lf 139100905971885) (lf 139100905971885)) (lf 9445746397716005191840) (lf 3227925)) (node (node (lf 11879653541) (lf 119861129461846) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 999920073488187412) (lf 13490512069) (lf 13490512069)) (lf 1663147) (lf 3342673))) (node (node (node (lf 1206988890464952330) (lf 119858981978166) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 3959857203) (lf 140754333892628) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 1153022671488221232) (lf 52232775720983) (lf 52232775720983)) (lf 2072821)) (node (node (lf 117657945956498) (lf 9371783753541599313964) (lf 117657945956498) (lf 117657945956498)) (node (lf 3825655849) (lf 846773493613166640) (lf 3825655849) (lf 3825655849)) (node (lf 53332690001999) (lf 1153043564356943952) (lf 53332690001999) (lf 53332690001999)) (lf 14093884496544365527102)) (node (node (lf 6509830169) (lf 9372080996614564446262) (lf 6509830169) (lf 6509830169)) (node (lf 4228358177) (lf 17181925596) (lf 4228358177) (lf 4228358177)) (lf 15906676901) (lf 3277089)) (node (node (lf 12550758563) (lf 8265123247394833252438) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1153035863883120662) (lf 14698504387) (lf 14698504387)) (lf 16980484325) (lf 3473761))) (node (node (node (lf 5435957263) (lf 119860592590926) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 1022405086678351898) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 7674692312553558081592) (lf 122609976533143) (lf 122609976533143)) (lf 17114783959)) (node (node (lf 10805780631) (lf 9298194935630231552044) (lf 10805780631) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 124809335210040) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 140202699579599) (lf 17249067233)) (node (node (lf 10773348927599102173218) (lf 8855401027962940342330) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14161600707) (lf 990895281510252556) (lf 14161600707) (lf 14161600707)) (lf 1892521) (lf 3424565)) (node (node (lf 97318390243469) (lf 9372026976508780085344) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945543) (lf 8191147090228696973344) (lf 122609573945543) (lf 122609573945543)) (lf 17114718415) (lf 3482023)))) (node (node (node (node (lf 335889) (lf 3506559) (lf 335889) (lf 335889)) (node (lf 16040468647) (lf 124809334849548) (lf 16040468647) (lf 16040468647)) (node (lf 6510223433) (lf 990910676015448096) (lf 6510223433) (lf 6510223433)) (lf 958515)) (node (node (lf 1812111379) (lf 123159932829786) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 1022431475360464928) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272217) (lf 7969930291925018607676) (lf 15101272217) (lf 15101272217)) (lf 1777849)) (node (node (lf 981886983751221386) (lf 138550545711156) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094074925) (lf 1022431477373730878) (lf 4094074925) (lf 4094074925)) (lf 141302345490593) (lf 3178765)) (node (node (lf 1035927981128999074) (lf 9298122896727891165262) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 963883583378350274) (lf 140752253468686) (lf 963883583378350274) (lf 963883583378350274)) (lf 1941731) (lf 3293509))) (node (node (node (lf 1812062219) (lf 1474612) (lf 1812062219) (lf 1812062219)) (node (lf 7583703057) (lf 1022405086275698708) (lf 7583703057) (lf 7583703057)) (node (lf 1080987069898621072) (lf 1153022670817132582) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2023603)) (node (node (lf 151736094490645) (lf 139653412798566) (lf 151736094490645) (lf 151736094490645)) (node (lf 105015642742935) (lf 140752723410980) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 1153040265016705092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 14020088513050675347516)) (node (node (lf 14832607393) (lf 9372080995515052818484) (lf 14832607393) (lf 14832607393)) (node (lf 1564735) (lf 140752723689542) (lf 1564735) (lf 1564735)) (lf 827491) (lf 3162391)) (node (node (lf 1450153) (lf 125358956118106) (lf 1450153) (lf 1450153)) (node (lf 14027399365) (lf 6936723451720333836310) (lf 14027399365) (lf 14027399365)) (lf 8389533805) (lf 3277145))) (node (node (node (lf 94567664820362) (lf 139650191573046) (lf 94567664820362) (lf 94567664820362)) (node (lf 12148170915) (lf 1022413882503069718) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 8191201142220318539824) (lf 119311441748167) (lf 119311441748167)) (lf 16980549813)) (node (node (lf 1253401) (lf 123156845821996) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 1022431476434206768) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451415) (lf 140752388325470) (lf 69825364451415) (lf 69825364451415)) (lf 141304358756543)) (node (node (lf 123156108083344) (lf 9298086856935755857978) (lf 123156108083344) (lf 123156108083344)) (node (lf 4094107697) (lf 6493893502061884063756) (lf 4094107697) (lf 4094107697)) (lf 13208400242012121219142) (lf 3227941)) (node (node (lf 33538393350181) (lf 8855446079352376918102) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436383245) (lf 1153018271965249562) (lf 5436383245) (lf 5436383245)) (lf 7584211047) (lf 3424613))) (node (node (node (lf 3288604689) (lf 131955220676686) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 1022420479841370138) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 7674701319752812838968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577650871)) (node (node (lf 12416393365) (lf 100067638165556) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 1022421581634715708) (lf 103916399648923) (lf 103916399648923)) (lf 1144037465621479630) (lf 17248952545)) (node (node (lf 125906229502117) (lf 8412697184591615311930) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221259681833026) (lf 1153035863212032012) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 1876137) (lf 3309881)) (node (node (lf 130304007577741) (lf 9372081023002843512934) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 7674674284960909033504) (lf 131405666967695) (lf 131405666967695)) (lf 1657386792662171728) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p27901 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d5a4cfc8050e4124e6267893909be13844cf80370112104249cc4cf13b200dc27180890822269246ac6130b06160435885b30b5224e44f688d5099e136c26c89a513b2104424d89c7811200da49cc9c709aa23562c088b70a9e2d6c2c1898b0d3e184c2b886b10d5e191435986311bfa13e446a83a3003237bc080824703060a5c19e8afb12722c6a6fec49b1bdd262e082890d812600da46ac6b10d5e16cc2d4840b081e022401b849b09f922de2bc85810b06243445b85a911aa185c58d8ae706c62aa447ac095006d235648688b70d6623d458d8323062e37dc46a48f5921a22dc359898b006e093c47a8315163537ee02e820e921b22dc31c86b30c622c6c48686a115f6041449cc361155124362bc82e9121a262c1898938921b0ba42bc8321062e24326f9c5051a272d5c35884cc93971d7438a48b78ae215e445b8df313962aa409f8b5693972b9c18886af0d461acc4b389cf13960d746898da08e331c6405d87ed0e7137d62488d65805235943df4df39be615e43098581070e37d26fcc7170ffe1ed26fbc24f006d37d65128b4b07be2cd26f9c14716ad1d7e3ff875e9be3022c01b4def849600da3c9c79306cd37b608380369bd7071418e82f49bd3091c6f3c5ef0461379616782c71bc702ac6cec0f901ad33c61978cf08f331abc2fc8d9c8f1b1e343cc87ce9bc31abc33a85f10dcd377e049815e9bbb025c01b4ddb8f321e326ecc7f70fcd35b635583471ad9205640a87830da71a9c369862505e1375e68c88069bab180411b822c9ba71aac1a08d6c9ba3110c26884a49b9f025c21f803504a13736359834d0bf216e425c83d907ae362c1874dcb8cc617943684dc9833a08ba6e3c08900d9362e1348d8a9b8b16bc32384c09b870e2c2af4d158f8e34526e0c3c3006d33ae3598ceb061a33b4134826b1b211d2640187489b7f35940144ceb8d6616dc0eb81d919d51dfe3e8877e8e231c443b747eb8bc21b422cdc7eb0b3536f62f586e49b7717546dcc3d31b5536de26286c90c6a12ea6dac6770dc936ce35286650da9363e359864b04d209ac6c784c290131acc2638119097e12f42db864b061d1c2e38588089af71aa41e685cb1af536c60e985b89b0b1acc0e9834d0bf20c1c31f86ec8f8b205c3e24d158d5212a425385911b090476359811d07b234546d846d78d4e1b5a6d8c6b303b204741864daf873a339a6d6c5e90dad342e3598d0a8fb3199c36a47c78d4a205440c87110e16201c3e38dac8e1b1c343ec4dad8952129c2c5861d0d6d120e05580dc88fb120c31e847c9b5717b42dc4da987aa0f4400d4da78d4e1adc6d2cd6f1b41368e1ce867b0ad608a420a4da18d4e198c2f286d28ac715042b14d9f8a9217cc1ce867b0ad536761a686e69b370d3c37347e98e221fa42cd47cd8e1a1f326ccc5cb1b2f13843538d950d6e201c38887c5102a1e5a6cac4e1079e17a435386190c3a1b4421d84a49b27202c3e34d9187b2363e1eb801a887710ec3e34d8d809e0de4059801a9b1709ac00d4d89847618026c3c7e51035361631186d09b07152c2a6801a8f5f1fdc3d74d818c0235fe404880b0fe11c16382872900c535f667787ee9af7206438587c7102a1c4440386b70c3a12926bcc5e11aef1a9c3694d758476180a6b9c1d3046135c62a385d91a8535be6b488148fcb20043f24d6d84b20bc2368c6a70da135ae3e28d69902e201a6b3c0a3018935963f687189ac70dbc1d04d61835e058c0c24d5f855e0baa14dc0ed017d0a4614886370535357639a8d5b900a1d4a6acc4450979029e05480a70c99355e12e83069aab035433f80d69aa7096c1644ce78cfa339a6a8c51f0a3a185a6a7c45d08ca19326a6c0ff006d34e62b483bd1a71352e0b181830302198414a4d4982c6060a6a3c65b052935160d881af041533962008ce49a871acc0e685b89a6707246994d41840a017a69fc1b3006d34f62fc83509a7712e42dc4d39833e00641d14d3788ea11bc3264d358c1e10fa699c5f5045d34c61de80369a5f07ec1284d2d85d634ae32d82989a53048409282989a4f0a1c1754d25826a04ec14c475d900a1d72690c1af1a41348e081815e9a43058c0cf47a390061e8a35fc711100e1afa68fc6ad0bae197436347f9878e00da2c4c5890d7e201c38887830ff20bc42cb862c8b1316242c6862d05e21fec40087869a3b00ac2504d1b8ce2126423d4d19902e1e0a21dc70b103110d621a802f0875345e20c83cb07c5345632584c299d333a42614d13902a2064388870b100e1e1435d861f1a09344616983689a1f097414c4d0d8d5a176c19d86570d8d342e184830b0c6e16943664d098e861ffc3964d078cfe19323cbc6a70bd20f3c368862309491c3e38787969a0b1af42c682f082fb05f401b4d038d62111427883d309753406358844509e20f4c2614cff8ca6173419286b899f31a9c67f4cf58d4e33e4388880719ea1e14385881919ff1b5436b86190b0e1ae267ac2f30c3e33d267ec81919f7202c3c24cf98d4e1e0c40a82f30c4a1b5267bc4190a1d33d617a858d0d7133ce35387c50f8e1c44385880710321adc2c386d099e3073418547b38e52200c3d947938f2633be40b881499db1304325830c99d71304674c44b089a006a673c5490bea06742b54ce586ea0e9a671c6790dd926b62ef85e313593386015803104a1) (q (ReplayFast.packedGroup 6 0x322b0c5410ac136b63538dac85e31aac17842f38d560bca17bc6ab05ed1ade35286b68d7b1a9435e46d98d4e1b62254c6a9095112b635484ac894b1aa425244a78d52129a255c6a90955154e29f85529c0717547014b578d5e2d5a3acc6af0eb116d635685b499e31acc6784de9839237a26dec6af1b7936d63578db49ab31ac46ac4d578d66355a6a4c1af1a9134e60da8d389a8302446a046e98d5e1ba2373c6af0dcd1bae35786ea8dcb1abc37246ed8d5e1bb2671c6af19c512fe35884be897b1ac425e430f8d660c3a261c6b1098512ee35884ba89831ac426046c98d5a1b220b5c54d02d50dee2a5837a8ad715242b543078d660c1a184c6b306110c2e359830a861b1acc1864cff8d4a33fa2aec5470ab91b3635686cc8d971ab436546c78d5a1b1a362c6ad0d8937163588dc496d7078c0ef8b6a8e071c0c006404b809616e2716c3a30a960ddc3264e2b8c9a02d47104e298b6207640eb864d1c4f111c224801a9c4b3044652850d195538862d88e209c472c8458e8a4b13af03b44eb4e218b5e01446c14e1f982231f41b28c609c3b005c00783da9c370de41ed800f089d38660a9814d1c2f010c02f4e1587e6144c21b4e138bca1582708c08b07ea382a707c1c9011602441178d2104190fc61f88e0d86ea0e82705c04b00d938260e983490461381e18285b89c0b17240b881e687df0f2c20c83ee9c07093c40a4e01991e0d9461342e385ca0b8a6ffc6711bfb11f423f8377074137e61ba83d71b4a140a6f9c53d13b712744ed4def81f603e43504da5893612026b4c49b08f90b8e1718036902b17b421786168d7f1a9435f47838d4a2052388c7110f05358e31a84610d41343e29f87db0aa52d6e32885c50d731a9435c4b578cda1d625a9c66d0f311de63bc87738fee1dca5a5cc33175a09d463e4b418cb6343a35dc6a50d752bee0f685b8958317b42158616902b1ae46b488148f631fdc3d84aa989be1b4235fc6bf0f0529d6409870f06cd295e3528da50d7128f622f864c935305c44d44a2584da19324d4c5c90a7e195418f825505a6154c3f0c2790fc21fdc3bc48d5838a0c546e947718fbe20043b848b78b5a185a3dec4eb0a751ede4d480288f6b0864110830e8eb317ac37347358fee1f82394c5e50abd1c5e3ff871700511a8e3db81590f221d6231cc4251bf200a22dac7350c6218e42c085830b52235430b88b70b6a243435186450bfa2aa43da869f0e5200dc0808a2515f616a430b82470f79272e01489cb02e5289632885c50a7e0a5c14a816d0622154c35c89a78fbe200440647bd8d660cf43de472995f603bc5a58081011e02245128a3d0076018c39488030ea237cc0ac47bd86c22c6a3dacb4b0c6218e44868aa901022d4c1da80f10a1a10943da87ff0f7a124239ac6310c7216042c185a911aa185c486857107ca2d2c5548b5b0d422d4c1da80f10a1a1cd41d289a71682022401b8d4d01f2295c6f78a748e6b2d2c5a983b507ca190c31c8451091e1eec40287351582269c2408089166b03e401b4ac18742358c0098b3507be28945ab808f00be051c0fb814316362b0452b827705352d6e5a58dfd093600dc0448a3d134e0fac2318b5a9bfb2d2c1f286b10d5e0e944d38b4101120f9c01b8b5b093e13e247bc8f7091d24364c5890d0d4137be04e84591ab7123c0658d138f721cfe401873e93b7127c01b490d820624324d3cb4b16820fa451e48d5916e16044ed86390c62269c35086130ae2160c2a78ae716a600dc6a680df05d2040c07c82e514ae2aa453a809d00fe23540cf8d6100322b041c181a9166a0ecc38cc719005123ae0ac88eb0e85275e4eb8ab5817627c63dd89e3900a1cd24edc4331a25275e1d984909353267c38a49a78c261a7c4d4809515f6269c57349a98d3e184c2c18afb15ce00dc08289a786ca2aa24d0c09d019526764ce84d109a613544d0499d933a26ac26e89e2933b137c270899c9347268c27189d69337276c26b89a68f0b136426d899a8b6b160c2c086390b5218c43c286170b6a1a844a48d12934b03ec06a495f93f227b426f89e08e43356c3904949893e236621980368b6b16a43c286170b0616042da8949067e2364172803712af022c11848d98d5e1acc46c89930682255a4a4c5830b02257c01b82e51291263e266815292bf16a43c28617011616d45938949055a08ba4a4cb270d5e1acc1a849458caa1fee40087fb0c5924f63ff87bc92731d44493c8030e5123de3de88eb8ffe1d5246ac6af0b6a16a435987e786a208b23c2c5710b0622dc2c086390c62184c46a86a1134a2764174810301f20b9412386b311b2153c0c487850fcd23661a1834512891e1659382210f091f9e359833d11ee263c3f3893c8f0b14fc35186430c7216cc2d486b311d6249c3c288d891d7198c2f2848111d611fa493c6630bca104420788eb899e0e2436c8d870abd2366359833d12f2249c47587e7862624e23c2c6630bca26a436c881d10321fdc40587e70f0a370c4af88d91292071418a8d6c9353133c26c84e30a7626a24ecc5831bdd269635786b31326153c1258247006e23f41748315067a062449f893982e22ad246acd130b02160c35788d50d6227c430985b30b52127c24a803713d202245ab851108222d6c26e89b491ab184c2c185810d6216cc2d488d5093e125449c8b5b0a22) (ReplayFast.packedGroup 6 0x1b427cac10109413afe3598ebe9f273e3407d80d7134a118415d8f8a9f23160c01b4f8f886a10fc04584149f1b02b40578f8b8d261a1c3264f8984ea05ca7c3c0af015a1932004c00900020fa4031838d0e631e3c3984f858bea08b27c1c0fb08d6035a7c0c09d01793ac675885849eff09a40eb830c9efb1d540ac4f7b8f1e1db27bcc73f01913dde03e87089eeb15541c14f738c1218142dc4f7185160312209c78f0e8d103620684128ed717c437642418e2a1dac1204cdd8a1a33727abcf570eb53dbe04b843e9edb00d401884a09ecf3d9c05d4f6b994a0d7c6444f69877a0e927b3c7910e793d9604f8f309e4316fc7904f638b7e194c19086b89ec3096c78e4f5f8b4616dc1054f5d8cbe1b32166c1ab01ca36fa162c2cd0c7e0b127adc46309413d661c384a10afe276a7abc71b031d32a60428ca89eab1cdc3964f53816219327a8c09d01753d3e0b281849e9b14842504f4b8ab206127a4c2b7055619327a3c2bd0c993d162ad83829e87027c05d4f4187ee11dc1cf4f3f93c602ea79ec09d1e7702ec399873f13413ce60c8871b0eb53cde3b1873a9ac70dbc6b1856f07053cd64cf872a9df302e477c80ca9e67028408780cb0e861d32798c03d00ae043c3a4871e9e5f0104042806c8da733bc68c86d29e5b192431d82ca9e571aac794859b0f1220743694f298c4218a4793cd771e4b33f41784f23836e0612790cd810d6d3c7e12a82d304f13c7633982c69e37024c6914f1981c63c4c050872d0e86032a654c04100bd279e222847e92eb25d418b89e6993f113c3264c0b9952327c2858c0a9e2f18941784f1581420322789c03f00c53c4615780da9e1f198c6d08d870e513c3605a801a9e17089c2dc4d63876e358a784c16102e53c1e0fb8182918b0c8c18b832111893c1635982631a0d3c0e0e6830a9de7098c7794f01833e08ba6e1cdc304613bfe07b80da9dfb17cc0cd856a9df702e477cc9e30e813bde13182c89d83074c7604ef584ae0c4c1794ef386923bc60e9830e9ddb36fc7764eef9a261232776c7bf09193b3e3398ece9dd7098c1a48eb49dd3172c35e4ee78156035a772c6230b22129275ac1d31d693b8e1708ed69dc3073419783069dbf1b5c36a85870c321ada76ec41912b93b6e2ed86c69d9f196c7674ed982e219542a94ed784b6351a76acdad12b93b4e32f86c68ffb19e42fc87fc9da3195c3504ecf85c21a82766c25b05c20a4a765c1c9041d3b260e482309d8f07242dc4ec58bf20d343764ec3865609747494ec18656355a48ac41912293afe12e8e291aad34461908d109d7b36a42dc4ebb8d6e35bc36a4eb99c520c32744c5f31d113ade2ca84a49d6b0c3c09983069d67010400d4eb18cde15aa757c0f501a91f1e3e386d48613037424180ad06113ab62db820e9373110c4dc4eab81f6036a664c45919913aa6015843e9d4f097414a4e61865e3982101c2030b713a9607b80d49d4705fc2ec855c9d4304646754e9f8bb60cec3664e9d862a071417a4e9b8bf616e274cc2fd06a13a5e0e683069d2b09743264e9383a60c32748c8190e161ada747c5c50ca21ada685c3331a153a360e68d569d1705ec1054e89873a102a743c373070119d633a85f10dc93a162e683230d7133ce67984a50b16164435b8d6f0da13a0e67e86d49d03161c3684e7f99de12942c886d09cfb35bc35c4e7b82ca060273cc36f073d38e672284191c72204273bc6b91ceb375c1794e7382ba14f2738c4cb0d8939be6c984a49cdb196c1754e6b8bae19743624e6986660d42316c7cd0c59399e32b83c90d41399605580f901a9398e0e085849cc307341864e5f86560c3272ec1bd05d5396e38a8765031935ae0e98306895335ac2544e019c0231ca6b5cd6b0d713966383872a9caf1cfc3844e5589961b22729c0491b8d3946024806c9c9f168c3624e4d8bf2392e33686e48fdb0f343f64e498bf236d2375c5f90dd5391e26486c49c8b172c35b4e439ad61aea717c3d31c5d39062e58e351c7f35ac35b4e3d87a6131425d4e3b8bee36d271cc70d0a1d38de0df80369c6b110c719c3cd094938c62fb84ef0dc938be26384ba9c2706dc0c44e0f837e16126fcc3cf094937ae00b80d49ba302ac06a4dcd879a12a26e1c087006d36de23e847b089203526d2c4e5088a12ea6d1c66d1b3717dc372440d8b5610326b1c36f0745343e32a8d0e9abf0f446fc4d2f8be6368a693c1d31b993416352858899db1a946824ce9848a383a4a4c4311291205e3588ce8901719a46e148058d6236da401c6b319d91e5e27087969003150470947ff8c7a358a3fec6af1b351ed635987b48e53150439447f78ce236923fac6ab1bd51fb63548dd08fc703e46af47d98d4e1f623efc1b91a4d1f760478d2e85eb1aac17a45518a7e15422afc5410abd1b5635386d48fa3202c3ee47c3902e1f8a006c7ed00191d863f687608e4b1fb4392472f8fda1cba3d4c7ed0f511da63ff87688e871ffc3a147378ffe1cda3d3c7ff0f4d166e3fb859a8f5b1fdc3fa477790021dda3d0c8010fbd1e463c887a08f3b1e443e1478f8f221eb23bac7d10f1d1dae3e887748ecb1f443b547638fa21d8a383c8050e0d1d2e402879c8e3b20143a5470390061c0a38dc8030ec918b63fe862c80531c7401447158e3600a2389c71500511c263898028801b1c2400647078e0e))) (q (q (ReplayFast.packedGroup 6 0x429e7c380d685830aec160864c96af1bd45ab50a587760e7a851c45b0719428605180d685630ac4153864ca13f06ec698509d8cb609746a7509b878a426604a8436a12f0dc41c14d35878e149c69a428d8392338213ec27d030909fe062827f051a193284ac42d13b5011e0748f42808b011402385b8a127119c8445091878a03ec23384a0a11f0fac0314f4587863d127f7c1af1fdd42361f48062a11703b41da8718a0571754815508981f63b9a843c08d006d0ffe1fa83ff0b7142162fb86eca10717ec2054ec589ee3b12369c343038a1b4a71dc4f71c751e4e333834505a61e4c6bb437386e60e12840c4cd0266347a10cc219044a16e283fc459019541f604f8275017123de47b8158a0f703ec23380d6a0f300640c2507781c6028447580c893e302ec4f8848aa0eb11c405780d6a0e702ac4d25071880e0e7a68ec02f1a3941be2038e509e7b038479e4d5d82b2357405d506d876e101c73c47f9812e1fe2835c3c7087141a61d98dbea0cf0efc1c05065807e0182831c4c9029d418680d835b15fd35166a2821b0592067a82fd05715b20d94575505b9436143450e505786c20d8c56a501b86c20d5c5764e238092360a543c0731e311dd6543850d15091c9e2d8872685370b8480b42998536176c319833b0d8e1bbc37d86fd0b621b3432484c90eea0a641088f2320ae04b414580c11cc2388c7108f1d8442087478e4e239c460d4480d905a9c470d44711905b95da0d8457f50599c46406e438834110bd388e1a18345109d0a662a3854b070a1dd432386490c6604c402d814303ee398414c901b1b06026c05a9059037a1a743f180f905d6034c27e8e2320b6417641e83431099416e59185091641388e48589350686388a82cc6330c920a642a385491c1e1a641e3891920820d84579850d15e9406e0fb869b148329045578aeb04ee29123bac5b1041e082c0a19057205d1cee0398a348537176c319833b0d9a16c414d813d041e0a6c04985db067618cc36686c70dfa1cec32481391a460a5239dc5b1027a1c9e1088f23041d0c9e51f80ed15410a6e19d8a970bb618cc36386fb0dfa16c436685470a96076c35a83851536406c39187270eea0a6c096814314ee08441078a091e4609bc145832715260bbc54c821b151e069c34c873aa0ab0884710473b9526151c2a48aa1076603cc7078717078e01f454f429ba0361c8c39b85b10c9218cc51f873b026208441078f2304de0a5434e829b1541406e2a3854b070a2a6c2d886490c66406c39d81310422083c82a8f228e7728fc53b8149013e4164546873b0d362a4a39dca9704ee16c42a4854d03b603ac0d580b90e721cec3b0877f209a0b74547829d1a8a067a82cca9703ee2a4482b901706be2a4a82bc6490c66415634d8294a03716c40ed812d028629dc108820f14123c8c01e83df0182015c54f8071086a406c514505384e603ac05c505181c20274064504f844228c2826c2771e11294607880e914a1412e03c9049807a015a791c5470a9a3c8a823c08300ea28d2822c2a311fd29068228a4904e22902822c27304ea2aca821c527203d4106585850d161d272e0b089ca954b01e40408a1a817f278c05f49958c76191c23d85a70b5e102c54f8a9d15422654552503f8516405a81eca510a1a293a81dc09f13ad40e62cd878905ed26561f3845513291c8603c803d00ae1c840ac50178a8e153480b503795e62bbc1ef8a10a06b038c06550338c76191c2a4854b090211fc1fb83a0a0632a8c5a2850d169940be2a3854d03760612816c3fd1e5d40ae1278616a053151c2a48e631c1e2d3a813cb51169214345535025877e407a811c81919f60bca810caa315ee0d94571501f812210fa80ec091086d406e0358d82a033138c43c5017837206124d1c6cf133a268a80aca93151a09d451f4b4f954e2be41b28ae494e32cf45a7845914e1404e0e082eaa0230294807c0431b0540362a38549201700cc01885848de31bc46de5009878e184c04b843ca00f19743665005822e044c00d5003809e02c408f497189be13544b8497d92de13644be4eef85d60a7477780cca00335942454fff8b3a16941184ffd8cb235827fdc65b1acd3fe61b783829fef0f4c2084ff58ea63fce4f180b89fe306cc0cf4f479aaa3d1c06a4d6781ea359a7f7c16303013fb613481d7060d3fae0dd855c96f32de461881e118bd3fa634286910c99363e3258d8e83b316dc0eb81d9102d3f467e886b89fcf199c6bb4fe5837206227f1c01503093f86397874e9fbf174c1968ed299e719942218cf29c87390c71a4fdd9cfa1b42405c54110153f6e07b80d69fb33a146bf8d889faf08ec5724fd589e61bb27e9c0f901b53f463e188069f9f203c7e6c7ad0bfd363e26183d91b1d3f2e222847a9f930e7433d847a955319945544ceb896e33aa7e3c5d9041d3f166ed88211aed35662728d589f871bc43634fc18bbe36227dfcd770b260bc27dec23b03cd3eee13183069b13170c6c44fb98bd636d27dbce8707020dbc23d4fb589d21b927d9c1bb03113ec61e183869f5f1f3440886bc9f5b1abc33c8fab84b619327d4c5e10b82108c2ff4fa7838a0bc27d2c2370c0105fe0bf85d904151f463e887f09f4704147d0c09502bd3e7e13080c105293e76109820f02f6073c00d4f9b8ce60b846a94f998ca60c6c35c4f979afa) (ReplayFast.packedGroup 6 0x3faa72fc25d1cbd469613183491dc1468e1d990009d0b375c74251a185a609ea8cfc3cd07c546760858ef2a31b46346315121865e44828cdc1630595466626381191ab1465e49c8158982b0d641b28c149df73bec0645195813e02e27fac09f01d23fd28c9c80b0f8618028a3c265228d46461e984e7097d289600b80191449463e1ec83d72212006c0bd82929d9b196c766518d86b62fd28c5c4450c993f2e2728fcaa313099c00d51878bc645028c2c5fb07a616e28c1c10b1ab1460633e819d0595450620d85fe8cc3097c33050bd814a0312330c1cb22810dc60e485470bb219841b890bca2ff42747a985b903aa047a8aad155023d338e2fc834f19c50f761ee8602a17b42f4330517d802e047a8bdc86f062a20da8bcc36306aa30528bbc36318a545d6047805ea2e702ac86f4e8d86523a328b8c34d061507660ec8d8f06193bc631e84c2989f0d347784bfd98ea313c1b18bfc86e30dc42dc516f86e20e12874c34921d145b611d8838a2d70dc41c0516989961b328b3c101018945962d584c2a2c735241168235036e454a8b0c5bd1f821f4476c47c38f861fba8afc0fb01ad3e160ce8f84a2bb06fc128515b812e09421bcc379089d45661168dc70469455e0cb822e83d3170c0f451558026113a8a9c08904a145460ec8d8f061d3fae2ae8feb0301453e1a28fe69cdf2aa422184df1cde20628a6c5d50c2d3a2e0e58e8aa25f067489782cf058e005c6ce4d5783a6355a8a5c4ed1c9145263338cef1a3235dc2c98dd2a28f07440cb816a85eb2d6c4038d1919de19442e28e7705ea18942c98d768aa717143288552a28b131c8a1c44b200a12f425f844d07b2006a225c44b07ae12ea8a0c17b02d544fe12e8e60a27b17b42738410a277175489ac1cd041540e635590388e230c4c2de91350e22431a3c9c5e1063e08ec3c951398ba6176c47151378dee19b4373513582e207147de4dd58bea06746ea5133862e1ae44038d190686199c6e985931cf93b4e40385931da544c60e485d50b7144be6739125877a0e7a890c4c71d4112a61e684a8900b1b2c2d188049cfb39f46bb48d988622362863c25706323e9a7c8c5811f213d661e08f589d731acc75c4d5f86f2357a697c5491a5d42762d9912e9d2316fc7484ab581da2ad213fc0ff04fd35760748d5c9c531acc7144d6d8cce35b2369c3150da53ca6359909c9e33028478c48eb814223aa675c0a1218d25f6071815892e325c44be400980ee0022257c4af19d5352e2c78f28835f06bc6a5511b84b244c27f3c5e11fcd1dae33b876aa2230ebc88d507d81d641f2846c0772119423e03b908ea0ff039c83f504d83464132830c2d120c143b607480ba9f1306ac7c44d638786358a850c08f2249426e07d9120a12306ec8884f75878e3dd2196c32d21d93d2e0dd8f4a84fb06e413e4ff981ea42827e2c51921213dc6296909a9d8b19dc7624f0983463c22393c59f0e4d3d8607f8f709e830b847b0480b8bce202a788c3b91e813bf633e8efc9e0f06dc7834ea381f23c4271ec4e71c7920063318800934303844d047298cc61ca23eec1bd0fb939e61db8ff88cc3198475145b5876e39e21f8c3b907e116862d085b49adb0d1c7e28d6ca26307141a382f0a25f3d4c027811e9d233a447f3510984c244224f8c0ed13e144b61238ecaa2570cec36550ff8cda43fa769cd1905e10cde19b8ed29e4f161c2c68f26a25319f42b5476b8be21dac23b856a9bdb06f46f651278706004c02f5125836e07dc1285123836e0602890c46d01b1447e1da80830e110e961dc83f7074944762fd8f2ea23711541f3838c82eb05840ba511987d201dc391871f0f4e249c002c38d000a018a88bc08b07fa394288ac5a30821444e2fd840ea223156c0c2510f8b5a16dc20a47058ea2000438247f9837e1fe2886c04f009a16e2885c095087d442612f801aa20f118c27d510586de419a881c3fd2203022c21b411b902e046c00d48f581ee23d287fc6f51b793a563598e94a1fb097c1308da8a1f739846a190f9822a04446c150f79afe180a87ac6350c7a1a823ffc47d0ce21ffc23d50f38a961524323863b08f643c61dc83a0a17f227444084dd115108ce78980a1217d08ae11985ad045543be32b86c88617074c18550078bae401a876cd570cbe169436650eb897e13042228500a1d3098c6b545518b7a1542873c0871ca1073e0e78050a1cb1d243994f5181c23d42871cd5520ea1932870c47701ad437e07c82af01a9019649380649ea702cc7a950dd806200b40af41f383e616e286dc36d216143661f390b0a1af05840c650d5876236fa78cc03f00e6038c78c8f3309a623aa869c3bb006d43461c783e51e5d423601f908ca18f00f404080e30e121c4c863873f0e92267c06480cb021e0434825844311aa433e3c68e32a19b0ee41fc839ea197101c79750c998b20a8462650c78102142c862cdbf0eaf1d5c0ac50878116421a1ffc3ff1e5d1a0e34786831f0d430e1e08380a10f0fe403642138792421a104c2090b4a084a860c413072142fe68480c8a10f04148434ab5956a12327facff502b142f61e18380a1770ef41d14ffd8cb63ff285cc03b00c142de1b783b7070142d61e084a0a16719dc27b9084a1630eb41c648eb81c623ac06550af838200da856c105010e057a855c5a3082942a601d807100c5)) (q (ReplayFast.packedGroup 6 0x1c2c719861d1c894a8e162826ca3b70eec1e2840a9013005c1cf44d790da135c4049199118222bc26d91db10fd202626b88c1101249c644c84d9115d202626b886d0232202272ccff91dc5202646088091132138c43f49339cb2018a26bc86d069a135a404c4c72321135e43684d7023224ca26bd27109ae133c40488ae89af135c44c527190fe133c84283d30c7a49c2950c36306ba325a94fc2a303213abe0518eaea3bb04646784933a3ba16ac499520b888a482a94ec81919f64a6e1a190c6895b1994256529987720e8a8d7c61f0d7146ae32d86b10b5e0f648d544c38d6246bc26146d98cc61b62682c63d096e1b9235fc19b2251197e26486298672197a310c6bf05ed186e313861b0c4218a46824d35812234d2899c7350b913c9632891328f07071418e83430f064a6430f8f24a53335dc30c8782a52f16fc35c52958ba6480a949c7cd103e1f3c6ed9274a52306ec0c141d784d2075c187528f83c228228c5c6b123154a3618a82f0a51718ac311861d062e3bc61a18ed39e4e3bc476986b8933726744cd4dbd8df236f23fac31d0fea375c5ad5289984a1b7c6115287877a0e82896c5d522594a162638da492b3136c4ac528380d21032940c88509be220a73fc7c51cfd49fe36a927d867e3b0293dc10b1d8549e61cc840aa2330f4c88c5277868a1f6293ac3431e2d49ce6b786d69dfb489c1ce8e891dfa034c6d44f178dae1b542c98f16a4e3046426152658df2499217ac34305e949be2f086d6a4db025c21c526b89ea49a28ecc66723b149a61e984c2a4cf182c2dc52658bd63ed2717c4e71c5d498e19a882aa4c3195c738525f87760e8a92ec3d309ea12ea71fc5cb0c46186471f8e32a4b7188c7ab4dfb8baa37ea92cc0ab24af012408f50af878e42ba921c6fd248549562f08e6e9c8f174c37d86571c8d494e26c92518cca1faa927c16904d91bb633686ec9397068c4e5524d81b603543388f8692fb195c362493980e625f449c906499070d7464140bd8e7202f2925c08f04a118b635487ed088618b2924c5e31e413a6e0e98e9a89bb110c26e8df8934f154c4d38e8e8faf1f5c28747898f5a1e2291fc09d0e3147a618b91e89d0b3a1446a417f8392091c19a817e8b13110c2c451e999f61c2c6e9858d0d7133de0d18cf6a30b19248f44db18d6636c289ec6b123094466215913c9db30eb488c4cf389aa33ca004c3ad0011158e331856293cf13944f345c98b923b6213ec16504f9200e264833302320c3431b923f10053bbe0738eeea0730f2c81c47e18b923b640b887e0a48f0f1421b512b8bb644aa374c6e51a7a1ba291ec033247940e62f19038a4830ce492052458de6490e2658e6aa483132c32f523f8b461b3291ec02b08711f563ea850ea477178c20e85fea473177c2ff5237807e3cca919c6f9246548d60708ef8a443175489882470c2e48847af523389da3ee277cc09d1df139d618b8e750d75489e33d9226a4631074301522f88461704301522d8bc217fa75ec5ed1d79356e0738d5a9f4b3e940bf465f8cbe1b2249bc5c9126d48ae26d8dac8e1b1c3440f4ec78d5a3b1a914cca922ea0f54208480589d614ca19bc5db066d16462628804895b376c410878b0f9a110c26f86d90b2212b27abc4d51c6533de0b08f5702ed1c3638684db19ed489e1ce84849c9f12f425f86351c9d476612c834723b148960e4822e83d707ac0fc85b8a4470a2c0a952218376236290fc0a522cd48762f0921b8bd221fa7e3c1cd1f8d486607a80d89de33c9c73e4ec78bf63b1a75bceb70d89366e27a83d31de2366a90bc6bf05e1485631a92138b461302908c5bf0d6d3ade31a84ba8ff7203440387fb0f8a3ada907c3c7086d3a462f08e90a41b0f4c898520b8cf60e747e49073090948262f08aa8a40f352416547718ee23812902c4451e093d7619c8f5c8fb734643ed52038cbe0ce4363520199f6431a8ffc67923fb1b9c37485f709f516b62d6820ea3f7175410651f9832e0b1a8fbc64b23120f5c2614fbf99de34647df51f5822e0f6426151f3832e45628f8c5d5041d158e2f28562a3df137c44a51ed829a054c021811ea3d7021c03651e98c66151c6a48292a3cf046473051e580ea41928c4c265231133d6039815892630d0c67a49139262106c48951c7a38e34f48e2476f8da61dba7eac5cf1fa9478e1df840aa3c312ec09984c2a3bf13cc67151dd888a13cc26151db823234027eac5e907963caa4c3c4f5210924ce33b8fd4921724cc4858321130d476679391329aeb170c6ba51d782323bca80cd019112947562f085bf1cf91e1e3c3881b1f7d352e2cb8d4a92670c5c1898932a3a7072419e51d19166227c27088789b6317bc6d851318bde44c28e7c3bd08f9473631a8484a3973094646836518e1472635785f91b61471e33b84f30dd1366e27a8d9aa38b13cc6da4301860216e28e1c25d065646ea8e0c3bf070d3bee04e80e11df5395e72b80caa37f0ccc87451bd820a057a8ddc34d1ad50b7e12d80c305be0a52763c5db05323b1a8dcc3c1070d46de3d687d68cbb19742eb855ca36b0d346ab51b383923b248ac8f2f02c608328d8c0ff0189179e08c8ec2879f15042f383cf0b35162618b86a5068209643358588a35f16bc32651ad8ce2196c12e8e291cbd46ae884864c93cf125433889e6a353463462951a78cb2) (ReplayFast.packedGroup 6 0x23c01b48c580b20b2404882e287072d2451183df16650b260b7805905920a6c170838300b21fd40b743838b62167c1c1824b041a0cf447e88c513310e0e0ed833d07060c8c4ccc69b16311fd61728f908493025430b405984921fd495f8059028e408202cc0590c9218cc12487f513a20a5c2d8859f041a20e47388999155a290c13a884c93a34afc0a2902093330d949478a8c9277191c2d886490b3e15342a5820d0282016c0978f0c8feb09240b7893b0fea184455347f58fea0d843088af8927705bc12380590c9218cc164833d052e04ac060814113d10b2687c8ef2849301640b782c9048e092449d81251de524ee3248633067a04dc14b424982de0b241248247043601642d886490c660a4c7dd8383118a1fd63088b188707151c47e8999127d092631980590c9205bc164863b058e27ec07b8ddf04920e0c1498093053a091c96090e9006e23643fa88c511fa0c544c947f587522acc5758ac7145e2c2c1e481ab02c2063403b8b0f0e3603cc38443838c9218cc09d8137052e0d244e842c982de41040b786ff0c7619241c182c901ee057c017802d1b850e0e0b786ff20be45b42cf80590b62082c19f82bf0fea08a430785810b3e16c410585470a9624ec09a813907062cbc8c9ca1f07be2d1249dc6330c920a4c31d86470c82290471588cb127e04f41918b128feb18cc32482930a8e042c0908a41119624ec49f87f521f2243a8b6c63b0b4e16c432482cb01ee057c043822ea0bf01642d886490b3e18cc82f813b026e04941068297061e0cf282fc5b10c92167c319813b026e083414b83490679410631d86332082415e08286a0a083169c2cf8617012a3e42738cad5155e078450849b5835606b45564999932626644da40598a8e1534817929100b20cd431982de80b305bc31d86331ce21a8430885470a9a4a442c0902f0c920cd414a80c100b139c6738816f0c76169c2a3859f0a9a18cc2c0858325221a648158617006e37bc4fd4e7182de3e7473890298a5a3e8a7cec63b0c66183c3504e7182de184c3078b4e9a37151c2a681b71bee060a53ac5490a9611ac1d1417da1f20c3a02ccd830b3e152c7ce805902f927fe53a8b5a93fb43e418649fb8c761924164821b1e5927a69608e2093cb410454b462d8cd218b24e8c5b10b3e0cf4123820c936b0c64559499993fa05c447e45618cd215823c0c1bb213e0f24758455f8a9a152c962416f8a8e15242af8e630d360b841e383c302de2ccc5a4892106422c641ef8b55028e288a0b7c55f02de1a6c4ea82798b3e18cc738423f84ae0c6c13c416f8abe1a6c2af85470a924034731869f0fca0f1c0b7815f204d05be2af85490a8e0a6c73183bd07520b8434f88c10b62167c4f989f5126a16f42ef8b51157e2cfc8b0816f11e60a644fc83211ec62c6440787ad0c0208dc11f820d0f0204ec553478181e20d748008b2508b20abc539455f8c7618cc80689990fca157c35083c90f02057c81449b1957e2b940f08a228f0315242a5863b0c661a8424a90bb07921e044d88525205126c62d385af0c8e2d3c28d84bb081626b685f8b588f0318ec31986a1079214b4814455f933215242a388c10d32157c4d885050a4e14ac3c08ae115aa2a4456f80f301020ed424887bf135a16140d08dbe935b145429386fd0b4e16bc1de840b13591e0629585270a0a0a744e8878100fe08f41b289b48f03141454f8a9315420ed40d680f305ba1e043ce849093a314ac293850504de40bc11f823d136a0d9480a814506be2a5a4dacaf515262bcc07883b51be926c631985470a9a1c0414c92910c92157c36082930fca266480688c120be26c44da815f152126d611d90e911ae0c4c46549b19332417c3f2900d02be2a5a2afc9990abe0a64460916d15c51f962a385490eff00bc01685848abf157c4ea85490a8e230447289cf13a219442ef8fd88abf275414e88c113321dfc2af85471332273c2d8859f0fca1e842a9816d0416083409d90208fcb16c4324859f0c6620345ad831106be415c105820f152640bc09a82948eff15244e8455f8e0227542ef8ad50a92151c34c8ae10b62167c2df86010fe61fc43d087e50e1626c41e385850376082c18892970c32157c1d7877e9363177c2df86010fe21c2c3f987a115aa1a645708adf076a1dfe07985050a8e3d8c24887c10efe0b740d58553139d26be2a4854b250d26662a48547118218ec2d385af0c6608dc0df8e0f258200bc1e383bd0792094420786a105321c044d6899908362d124d6c6470a8e152428a8d1b136227ec4fe89af135a27942df9192936326d44ff89b10ca249224dac5bd0bbe18043f987f10fca1c2c74789b5101627a2962d0051b894b0e093830ca58318ec3248221043a0b1a95fd05f152e2a4c1af8a90a57b18ec323851f0a5e11ea95dc5470a9a07d4702c1b703051de612b8655038a05c4702877904f14ae62a3854b07094ade7cf805b1b054ad635083c91c1d388e0558e229b87169c2d88dc2a56718ec2a385490c6606d435092b187921612957c5470a9200b421785849d7f17cc1ce91289be3196c75f4d87878a37c22b1cdcb1b0e158a956cc2519aa142c66f52ab984a336c2868cd4a22b167488a52a9862e1af2683d1891a0d42ae2ce90aaa54b2e6c1f68cc4999b335c66683e917411f5695287d4a54f372c43552a59b26)))) (q (q (q (ReplayFast.packedGroup 6 0x9d407582c9166627f44e581db117127f62a38549075226424f4ca75165126b6324863325760a54791477b8e361dec16e42c9834e008400e89ad156e05844f48adb13fa27fc54d871b05920634533829d053e2bac07b8b1d014602ac6ef8a4d1506141406d845120fa1cf43ce848f165a08842968a3100ee2caa4ffc75b135a2adc4ff8a3100e201dc50b8b2b14c22b0a575c29d05463a945334ac393fa2a6c0378b330a621854670815e94c3076c0fd8f0904e22c0a4ffc9fd15361dec4d68ab7003a069c1108b1d053e0d4c16e8b0304ea04dc52649fd86b601cc8278b1c935b26b456d89e980fe01ec1af8a9b142e04ec58149ad85a219242a3854d0c664aec7838f231606285c14a836100fa2a6c5998b2b01fa14c46ef4991837e18442c2485f81d202e23dac7db155a2bbc183c36515b50b260d382a303190a262cf863322d108c6039807f145505f680d906115d5016602c893f05920cfc2d385b1046a05f442f82890c920c1c426830f05a6388c53082a5158505f6164833f00b2169c2d885470a9215341188d21045a23141238243048a3c1c746900d0ff2370442f82c905120d040be8353206d05f62a3898d02fa264c32885c50a9221ac11b82471322177c3008d7f252d08c614486490c660a5c42f82c9067e01642d385b10f6a2ab41188a65061e0c1a3dac2890c9218cc14b885f05920cfc2d385b1045a08d453287b5060f0d04438417d853227a41838339109a153414c8547030e27a44d685b10c920b2419f817c935b217c1448547131a26b446b430790be0b2419f82890b6219242a3854d060e263446b89fd030e26b448749fd8b4e16c43248633230a0a4c462822c93d30b241a0885f80b2217a164c0590592253a45cc61113e50b2616489e9117227f44ff8aed048e4aec14486490c660cf414b812b0282030482a8b2495db0a24564c63b0a8e152431992b4955b15242a681b1033d27fe4fe823713d20b241888547155a24844ea89ff139d2ab616489fd155a0cd44f94aad8dfe27f44f48a798c221c02517c6511d0927fe16989fe93fb01645178351117322e4164832b109922e64fe826f205e0b241448547065e0b4c557883902e222e2532c54d0a960124052801a945f169c2d8893f045927f6169828900b20d4457649f5838a485a4f4c2c906720a244f48aed0592016473449f38fca45724f4c2d3124124fe2a4854d119706d40cf42c98592232c57f48fd82863882465c7df00b20d42164c8fd05920a6449f88cb062a1f7c487493f863e0c4c3ef88d685930b2449f83130fbe264a164c321059126be31992b691fb19242d889af061a23f418b896c91fb19242d889af061a01642a4863305120a4c69085a711fa264c14c88c50fcd23f64d782890c9218cc14a82930b3e0c5447e82990d9a231409c92be91fb0a2432486331f3e360c02c85490526348414a85b10b3e23f402d8e21041e08847578aed15920a8c53249af851219243198295014a360c02c85490526348402480590b4e16c487c8351046926b61698171155d269e019803505d51f6e2a4854d1fe11de62a4854b074613c41d042c986460c5c1644383837a456a144c0590a8e15240e0869f0d361de43ed900d1cc61f946e083c705d60a2414583830c9218cc0a18d250a791f761ef8a22851318cc34d859f05121b1c0e080590fb640342a386491a5a05b44e789a713a90a260e087db201a151c2a48e63078e1f946e0869b05121f741c142898fb60704806805905d60a24143826f0d36151c2a48e63078e0ea434f854d033e2afc4d68b4915ca020c5a88ad314aa03b411d89ca935b1f6c4e9495594aa40ec545493ba07629e23efc5b10c9227f23edc5470a9a1f6c123854900b207040cf869b0fbe23944e7894f1f2226a417489208fb71a6c3bc85a70382167c30b88d90b021a6c3bc85a70c8e07042cf8617086616c46a6854900b215340cf822d045e2b044d7863b0c660ba46f781030fee40bc3ed893b06a216c43248e51061924ee2d885a7045e32a42d385b1045a09e419e82fd0296131c28989ac8fb716c42cf893a8ef31a6c2a480590a9a07040cf863b0b62151c2cf86330ef227cc4aa87db0fbe3e441748def205e24d44d488f3048e24ee49d820a8fbf169c2d8859f049608bc04586168fb71de43f281c113ee1a6c3ed88f304a23f5a3edc1c100b24034175826f0ef215244fa89f70bbe151c73183c707521f944f9869b0d3e15340cf81db053227e45a88ad316921f6c0418d23154e03c41b189cb16321f7c55f47db8ca23c823bcc5b10b4e152402c854d0382067c3bc87db0c2608bc0458d230b021a6c34f8b3520662d44553850916b20ff428047db8ef21a6c34f90271e360b923bcc69b0d3e15242a38e630fca0f1c691902682df17243ed90c680b301640b786330df618ec4f4877913f61a8407d824b1f211de64f48a2f05c20b4411b863300b2167c0b786fb0d8e0c4436285470c261a7c13c813f0666409c4c489f30ef224d2517c16f0c66016437d8583053218ec30985810d3e2434813827911e527a62a6854700b20a640b786fb0b06060c4e889b111c927462cf86330d8e051c36248c58a8e153470242e58b4e167c34d86168593169c2d786490b3e243c87d88ca80b30b2402c816f0b4e167c2c0869b05ca231430b42e582de160417281c11333) (ReplayFast.packedGroup 6 0x31c504802100de18ec32384cf141e46f423f4a0f940a027431d86490c8215243198e2d0776287422b8ab49417281c5528a0b08b63cf45024a0b954a031c5048a211606280c5838a1b0106283c10e8a0d14162c74508c517143d282e5028a070c9218cc08189ad142227ec505829704ea411258ec0c715e22822583ca21018e28245818a03154a00841fe8a07140a02747b88a1d08b22ad2581c07700ea286c1c68a0e95e301bc0af4aa5818e282439dc139143d031e063873b071a2a92576d0c113411cee0408af1018e1cec5768b0b04420d5c58f4aff88ae032a578c38d018d2bbe1fc89fc958709dc77c49fd8a92152c878438d878e27f2118c36d0719031e03f80810c8e19241188ac315be01046c18aef018e2b8c098814301692bbe5778ae315ca149c4434aef94be40b41d186490c6618ec32384c30a0a2b8c654829909992bae1d68dbe95b7027c38c49578a8e15244ab4acb838237024abcf9d0b0906ce2d385b10a9215340d9819f1a7e0ab404b8956958701fc03c8a0e94db03c40718a6c956f03bc57a4aad960e0d845784a9ba32e419239dc0810e752a0e110817c9323151c2a4899094e32a64546821d151e026c51f86470c92296405a82a5025e3de454b873315fd29a60e08d4c94cf0a3c8174a578a3646f2526c3e509b64742518c0e1247d285e07b815e93fb151c2a486131c1d1f6e15987da80074ae400149e98dbe13fa4e5c9272119268e2e2865114ad23f668489a0918b147c5a447858f0a268a183c307168e0fa459e47b594e21ed422a845714d11ed659c845b14d91c7e07b8ee6874702ac807430787d60fb459b40cd9e6a015a003c79d091d000e59780070006293409c8a9b019a03c45968523166503360018a4d02722a6c0a18a17025a2a0c0a28b03019a412c4cf875300f2001c2828158800f000c52680070746114438f8b2d060e11dc59483af165e04b40a2813902862a0c5818a9b142e03c403c80cd20961c8c49e8717091e14345958b331c0a1a6c577475f80f223aa38fc3a3000e119c18343a3800629347fc830794ce2cbc0018a4d025a04e45418a9b01c602840018a4d028a050c5818a17007a033482587230e3e1d0c3af87490192043414e831306c21ed45778acb207e3c2455b4201878a12820b9c0a320f5001e5978003149a001c09c8a9b16661a74577814506c22c0a003c0071662000c5268b2d0a120802003c003149a001c596812d028a04e40a18a8316062a6c50b80f102e50a562a4854b2531001e0038003149a08040018a4d0286285c08083c5094211440968a830c9218cc03c88eb14ce028c6b38e21028a361c58182e715de0a4c07781b70e42078c56d400796622cac14a8307153602040038a830746299c4fe88ea87470c1c54d8003149a0e8c0a28b0306c60d5c58e8ada8747000c52680a3000e23f2183c0030272293214acb2b1662000c526850b040304e454d4187933e41220b9c721019b076c0f281e3156e231456d4007800604b452640038006272c57780b7035a06ac56d89ad156d000e1838b2b13962bbc075800314ce02740668a1702e602e439c80070ec2020c5618adb159627ec556417393962bbc2a3854d04de09d41398ab7160608040c340cd8006299c04e83071656272c57780eb00fa001c05c826f1c45001e04e8b2b13962bbc07585490a961ccc39c873f1b7e0ea41d68b2907461144066829d054624fc5654003860e2cac4e58aef01d627a4592873900061c4c3ae8295156e09d483e80b91506026c0038173201e285c0f28dee852b272c57780eb164a1ce405b86490c6640bc13782950172027c5758a828007272c577808300ee2b6c51880031a492c961838b2b0ec22c94041807715862b6c5188d25843a2b2a592c307165627a44e58aef01d636fa4f4c3a9076a0eb44f48b2c860f272c57780eb016e19243198b251506027c183826f052e02e44d6873315b6249c69291e5146134964e580b70c9218cc1838297135a2b6c14a8aef0a8e1534045836515362ccc298815f066a00c40c1430793962bbc6928a9b060e349454d89cb15de3a1472d8a309d0b0d6c58ec2211639396e6928a9b164a2a0c04f89cb15de03ac72d80b90e66249c738c07320c934964e58aef012a39c40018acb155a27ec07b8d2502bd39c67428ab7164a2a0c04f89cb15de03ac72d80b90e721c9456d8e71142e07847344e7195b6272c577813b1ce13a165928a83013e272c57780eb1cb602e439c8725016e151c2a689ad030e2b6c0ed8e69142e0804738c35f160539a601e807b00ad396e4e58aef1c4709d48178ab6964b388c5928a9a9c47272c577835b06ca2c7456d821b00062b2a702c5470a9206840d68adb0c260f1c2c24def95d62c0a6e1c20d067934962988b32964b049c597485f813e217a57fc27701712bb60fd8ca895d704cc5974ac39656151c2a6808300ee01f40408adb1462285c54d813b1e0e32a45818ab703b6413253ac29d20a1298628c84a093ff01c485c49fd88a215242a5845708b62cb492f8b2893971a6c59942c98d8a04fc36340039666000c06f80ef01e62a6c596852f1bbd000e16489cb13fa069c2a3854d13fe231478381db142e1c4c384899f0e360634001805693ff2adc0b08e5a9397272c14e82a31d5e299a4fec5470a920ea44c88b3293970b444d68a4d156e)) (q (ReplayFast.packedGroup 6 0x250e19984cc8edf25744a18daf12ed1b662f286d883d307142f0823b0ede07a2684cd09215119f6022805e88f70f1c21f419b9d7e06d40cd839d0cfa17cc77e847b244e034c07d8da91b0e10522b3c5671a4117fe28791b70bfd3f5e33686a09f9f024421c4fcba47a14d2739c1b905d535de2198e7299db0c5c1a18d77103233ec38586bb0c3e33b27dec66d24c93eee2658a069f5b0d146d04f9f814e459a7ccc6711f953e262ed8d129ef31bbc3fe4a1f8f5a287a486c581037e2432734c1b9164b03e459247b780f606943db8e689e03413413b87610e723cda1d3c121024a3de40468093010e3b8c2f783a706a244b41828b41045e35242b68d20874f3b8c2f78f7901260254043802d0dea185c2b885a5074e34a412f8f00874f3b8c2f786f50c2e16941d3822e9ef304947bc49bd937a23947c0c6510646390a7bcc65b1dc63e4417481051a8e3a9c31f83510dea1a827b8cb7b03c230ca027c04f07b53d5e322826b04d2073475e4f4b892a1bfc2994ddd878a37723d9c7b321512bc61da8af0935f0cd44d7499b8a0a266a74dc6b31d35255e1e389569e4b1714792423f8ca608fa526c6cf14993cee278920a9a53196c6944f3781c23e0279ac09f20a508c61d58230865309741944b1d87aa2c7250cc34914313c860d190d69e1b00bc95742df8cb60b7a753c65b1d4d3a5632d8e949e13196c7cf4ef98cb63eb2149c65b05253bc632d8f4a8c6318c431986350c5e09fa773c01123651fee35487fa9d6719f48974e858b863ef260acc15231939b61a291489cb716bc84e4e55879206fc4c54e31a11e142c8cb4e238ad238b2575c08115d52bc62838af09c0b45ec6f7c3170646209a6f2cc1106b631f26cec70b19f6095c7cc858d05e135be3328ef09a4b0b3c16380af1b39344e32b86cc9a1f16742d1840e983318bc31a848096cf2d9c60d83df1831175e2eb8f5c874f15c469042bb857619320b0c161074d320e20484030b710a5e32d829689a700fc039873313c6249c3a487531e26043c26981589853119c75546858d221a147c34c17810e348a23cc0f920ea3d2406a80db08f23e1a5a3c3e5149a474426988a8968b116c4754a9b80e62a6a002c72f0f52001259ec07d0e292cde0dc828b1fc63d82599c3b1010203bc3894b31a3fe13f2597c67f09fe11ea271c4e311252cb62f187ad22811f864e7877184ae195418c81c50ee21f841ac816e8653196c194829296572cac60b835918092cae1b28c82965303e4736924c964b0abc3f1865b24992c7e07380ca963b07540358050960f108c20d895a9607162c35e4af383a608b2578c0ed08ae123c68989a095df0a848284add8b3a1b9a561c13318e12a9633686f71c612a4686381711a32343a542cc6116e207946154a718cae1bf472a4a6b8666293e2e98657149d297e13a8ba6949f1bec3634a398cca13647ee4a37864239f251ac255128928ce6b79210945720743d6922c944715c443546018bc21802503c5d3140d288626a92931ead287e2f08d88943735f48a74a199de6098c6d7819d0cfa3792311c6230fd528462118fce928b14fc4a241e383c630a2507c5bf0d7912a62e584a8941704cc680480383a6200a4fac5cd13e9033601d8071019a42e2503c6fb12f91dc62e483190ee1280e37e897c93f719fc32d825b2315231604588c491ff06d41de85690b0923161dc83f908710e9e7c480559e6e41f200ec0c700aa007452c813d14dd007602a80c7003a04d40a18aa2803b0154063801d024604c4551401d80aa031c3238649016a231400e8a2900ee01d45078a9e803b191c32480b5074e015400e85470a9a041409e813b11fe01dc03a8b450a5a0f14250845115c63c1c5298b1315862af247fc13d118a28e21d3c055074e23fc4fd813d147201541d388ff13f604f403b838d168927ee063801d154228fc514809d00ee02ec54f87330e760a5439f907f153923fe2a680550a8e3c1c063801d0c8e192446280b50246088453843a7818e23fc5488aa1147e01d4041809d14522a7c5778a9d08b20e9a47fc0550c8e192409e8123016a231447f8a03146e11644fd4a0388a201dc03a8adf15c20a5422c8adc93f728ac5198a03208d23fe5718075144e02741d38a36918b15342a58eb2874f008455a4055818e16c42cf83a700f6281c462873b052a23fc56e8a9114be2b8422c8ae3027e083c02a88da91ff0e34462473b8c76191c39d8480918b23141d3807b00e201f4063806f0c9218cc54f8a6b146a2b7c10e8acf1a462bcc4fd82a302be03f452789ad052e2ae413a88fe940f281c1d3807d018e2a7c08288c515e1281e03788c5237a0e9c03d80c7141d23161d380c7118a281c29685211545281e03e80c7153e14bc5a448c5874e01f4063863b0c8e281c240847f09d627f44628a9e940f0e9c503807b018e282c507c38d1521282e298852916a9281e5038505074e01c403e80c70b4e16bc54f8a6b146a2d0c5a28517168e102c010806f141e39445424a078a92152c85d43a7941628641d38a07018e2824508852f1445284631d86470a92152c23f90ba941f115c0508d5a940f031c5088a0894070a5439dc3b920650e9e0638a090e76282c50c85490a96283c5108a07052a280c1d34a07940a287c5034a03880e286c03b8a02943f114404e801d1e75283e5058a19140e) (ReplayFast.packedGroup 6 0x6c401b4d3783f6492c19e85f90362074c1a682349a5b021c50b4cdd8c7a4212026c04d023d33466688cdc997f00ec8474c8985de3192642c4230f152e265fc8c6106c2315a5b6cd3d1e152d8e5b1807901022db25b1cb6300fa2fca5afcb5f171201c45b14bbd96ca2ef44ff8f551e6d311e0428036980b0efc6024b5f80f201cc5af4c3f82b6057401b4c3598ae2fe41ad8c64980b024401b4c03846e387c5fbc36306be30122aacc8906ca30720eac5550bb9012e0ea804b045d2f961db803696bb1ff4755407580ea01ec5ae4be386be3022599c0ab01b1248e4f18b32809b013411740dd88ee03720f2c92303c92f4608290b497631abc35884fc975f0eec25042bb857603525cac3e9211a1cc41184b9180fa1c24493841921512e3e6018bf706be303a5c0c65b050a19325b9c1f722e9104e61f81a518ad0e4e22c907f08260e4a15dc46105752d86691905702bd28c65b980cd171d182e30585db04a10a9e15384cb14610b2666a82c9170928c637786570cda0a9c362859d0dca146c35081c10206490451842c987be3302153c6ef0592040c153815f0c5200b4518c7fd05d50a9e5c882c9020628c4377866d0cae1ab40af8f1b027204f4264813f005e00b40378095010e1b1c68f8a4f0b3a167c2d185a50bb61b94373805108f22ec47318be5053a0a9c1588ecf055a06248948a851a6e0ddc27d844f07ca026c5b08c35176a2f5c6528f01188d2d865c08b9516c2275c2119138972b2e545f18baf17a203b41194b8197020f7c65f4be58cae1b1c2ed85a50b46167468f9013045e35242b48d2d0c960dec8844bb1805a34746a7845d08c60a9c1bd910905d52e463778b90972f2e341f48c6896eb33341f583e7172d0b2651886ef05922dd45c8c13f1a3e3ec25bac6ef0cae19b43508b6b9cd646e2518c6ef0cae049c85c42c98dde195c3368a310dce16741644a318dde195c33686a1020a2dac0af809519aa1bbc5b58e6b0cae1b142ed866d0d4204140af802d0d920ce40c4806f026e1ab42cf8f930276377c5c28bb9191a28c40d581ad185528c651883df17a128c651883b119812dae37786570cda1a840828e670d5a057c6ef813f027204f4016806f012a021c3638d1f149e35bc2ce859f0b4616942ed84511b6a01446a7845d08c60dec75891091fde3dac5428b6b17222ec45bd835f16e92e465c8835f17252ec601d80570e463b6439b8c9d190a2ec479a8be496d72dc45c68c6917be3b648244a85950a2dac7b84f6b9ed631aa8d5c3bf087d469e18e81c50b9a46bc17847bd892a1ef27e6c5c11f99465e29b8533231b040c04a90aea30b07248b6c5470bb216e2112c501044a088437350a3875a428a8b4c0a1076a356a8aec3e9211a1cc41c7515181220efc21b48f781e223da835c0970c2641aa84bc21f0786156c6a4909703d5452604e90349dbb3e1c7ed4e4f88b2027455a4d6f820a128264fc2570626194c6b74b798706322a0b2c5470aba469c00a8165193d2da62628e4e91e300445b448ef82ce067a455c84510d220c40b788aa91db167c36248e98d9e239c47488ee91cf23b426a84d911cd23b647884d111d9254e33386630cca254a5b7c97b09a2260a0f1d14103c622ca5b4c00f04d9266e0da8036926b326c8e08ca4925f39e48f18386925714144cd48e989be23a2494c42d084e00da491c92909aa136449149299256137c49241e5926a24bc268892883c747bc44f41df96f2078c0ef81e516dd078e0f18b6899bb337466b4985960e3b744c247e1924223943f0896ca283450445484d11139450626c84d5112540665cd89ff16fd3346285850919a1293680c84db09b221d24cec521248d1e164ce878493df005c00c826c9337293426a88768f0b1e144cd89ee844f089c70885b8a25f4a4414950fb8b16187425250d7833a3d02369cf411a921b4a860c25f030542e609286c8a13b095c18982f09e570f5c8d54f2780560baa369c25b05c20a5a1eec5e1038a08ec1a183150da607a479587ef07b939b61a28667062e096450cce6d1e4e201c95440498bea074c1a4819d1de628648ac804904693aa60198ea896c32d841ef8bb4a0eb06ec0e08296931b26343288e40a0cb170421192389f5f172c7d787eca0c301a41229224946728cc929505f84ae251282ace3313d9414e0f0904a8153130405480c4a09f00f4086504d837a06e4104504780e24122822c08720dd410607383af08b2123a79dc30d1efe19241358ebc9b3b0c6c6ce4e9f89923a7a0cdc4451a0213c40cd8f3aa0671bbc71d50218142043a80dc11922a13f8e0b191429dfb151c32c864c9dcb0c448744edf8cc6222a76ac4d50db21b5436b87cd1dc93afe12d82929a4303a403f870895ff040485a497781422bfa3c5c071232e27fa3b7c1b705251b6626a881f0daa135440f86d709aa207c93789770ede199c42e84d5103e1b6493789770ede22ec2f486650f1525de40f881109aa3b7a4aec3b907f244023b7c76f09aa207c36c857111791dbe5038505094613344ae876f149d257640f84d524de1b6445d8dad0daa1f64332885d0f1722646d7887e8edf348418884d5103e1b643c58f170daa1f64332897707ca135493786d9117625743b74d218622135440f926f0f1634844ae8f171da9348618884d5103e1b643c58f1712ef288c4aec5050946))) (q (q (ReplayFast.packedGroup 6 0x2c41048c2f0ad6383a136c12d025643ba128c7fd1cb9059e326830322fd02c614281bb1e9d0136370826c8087019434c816709d213bc14682910d3e1abc3368043023e02c40598f2f0bfa1a4c7c582510b4e4acc02642918d322d4a146c5f902ce144428d815302ce019489b82fd02ce019427482b90a32144486186990591062608384a082cf17f40b38d1d1ea9059e0c48d1d00ca385c0c480650cda1a4c35785fd079212848068f531ade1a7c849869917121b8c097828d096e13d425c81191f1631d40b3829103fe399a148cbcf160e304c1898e1e851b19b434986af1ea6010c5a9811e83fb12dc8aa418980ca062425983c91ade054c03286af0bfa0f24250900d031212dc7c5869921261a7c3498f6d1ade07f427a866d051a402c14886e30d5e3d4c19a830302ce15ac1cf87fd13dd0a3603286af0bfa0f24250900d031212dc7c5869921261a7c7b68d6f03fa1b8c27a828d0523338485c428d897213d435785fd22da0a3485c41fd89ea37843fe88ef1461062634c869300ca34747b6869f03fa04cc26690810d8e3b6c3058291031224e20fec66d0d3247f427d85f70d26019435785fd079212848068f531ade2ea472d8ba322fe495c8f6840f2016169447f81fd19c208ba0fec1fd1a652ea617e815297471a4c2a3856f1ea6495c27d82b922fe497c6874b898cda2e225c5c66d0d322e262fc86e695f700b41754a3190f22f02455c84b10460c7441e47578c6619243238e2a80eb01fc03a4251837e28c2032c2510a360194288814d1ff2053c34c85050a3222ac047849f093a34f42fe90a119aa30dc6128bdd1896068c3ab8f59198128c604789da915730946388363195d094603286990bfa3db468e88ab04a228c4530c6571db528c634c85fd1eda347445587fd1d5609440e485f9237a019435781fb029a0524266805b03fe12c48a948ab8bfa34747aa91bd00ca1a644558d1f21de195c26486c71db613ec2ce85a50792128408081491952343c47f822e92732a1441548ab80ca22ac27a85fd1a3a3d548de869f188922ae68e91bd0d32133434f8caf17ee31c2210c6e30b71081e6018b8880cb01940a28206850717e489b420780ca040410383c514c108960f88e7a840f0194103849d0d321abc33681410592040486183871d0e005c77e82830189081e03281fb82023dc20f6c65706723e7a0b2c08f1c6d019603285110a3613bc0b2907b0d321abc0f68b551f2507b635791370b4e3e320b2c14b1e5e1a642828c25173e2fa449c8bdc80cb1a642fe8f6d1a3a07b46cd806504a246f419d84cd03f5019668e866d0d3207b46cd91fd1eda44a403284cd128604fc361833b028e432411282070d32366c9018f6d0bfa34747aa91290cda17dc35783c90d3e05940c48421146231aa210cba317162ea45de42258d5e100c3fe8b6c840f3db468e85fd1eaa1a640f68d9b00ca133419d86c32406250c894866d23fa0cfc2fb86af079205940b4c4231155059632b856f02ca103c2dc90b71c5a05a47f5416587a230ec0b240658d3207b46cd8f6d0bfa34747aa91290cda47f41f286af237a052c1038cd5099e1a6403242079952081c0e48c8280cb10846389289173e2fa45dc823d1a4200fc03241ed9a3a3db433686990bfa13ec57d84b1227208940a386af04a207f40f687fd0bf201447559153816a16e289ccafb027e17f421a814710f213ec251869916c631ac5da8be716fe027c11d8f30a25317f42a485472561432607d90c1879200da57dc5fd1a3a3db457d90c103f60942860c69915f617f421a869f217321e42aa8c6aa16b15dc01b508f880e08742b54281850239ea82bc4ef1ee30f242504f6b9fee396c2084f55878a10fa785c3d309990136117804d0b623d4a518c23b06ca28c2780c4b309992f065e088529def029c14281830c9a00642274bef86b22fba148c2911a8d3ab615e8234852343041484c87996632841a98c86816b192432380b4992344246a34c818146486263fc317120931d66a382910c9207ca622cbcf10f3108c20d8878987b2fd4606835f180130ee1e0916a966703ec5994bf3a35230541ae8c8095f734748de46db83fa2bea17fc2ff0c92169c26182fd0dd90bfe357864d0db60bfc8b286ec97c706fc4e34bcf97e62f8a3c4c789179d30be1228d3c985b06c447742118b3e16c41084bff83de07fc2dc4beb8b3e16c410745ad8b463ab2101c59d0b5907c60f88202978f06fc8a94bc38bf208ba5d5c34b1ded2e968648bc296cb2f1c63a82a5187507ce10281f2906f209c18d88368f131e2463f835718ed1e9e3d3823083bb0774066427184e22d945d58275185d07ee0a581fb029909c65b2827304e22e925d4cbff04ea2faa56dc0e915b52d966168ba904ee31da0facf23036e07d473d864c96c72d8c5b2478986b60d8464842f78f120bda609c5fd0846244a5e7cc1317fe0d4c6044b6380fe2d8a5b2cb63010601ec5b242b9802645f2136c3030c99059e0b382b904d92f26231856a97832f0463f8bcf054631125e0cc3d17920a7c5e04c3d85420a9461e4c5b944a0e8205ac0b51b0528962a58a248eaf020407190d50ead314611d883097e7316c63b836318a12f8e5f98be317fd1b6e35786db05f2193276cc23b0199316e1b0836518b5399e357864d239216e410b8169254536d63ae81769a7b) (ReplayFast.packedGroup 6 0x15c417f888a85f3094424d83111122119444385d3090e0f5417c887288cb221c44288630732223a207c6bd21f61aea1eac57107a910261a18a9087ab136c1ea83430e1a36b21eac4db10d61c346e54399a5160d0c26a8ed525262064252870b16050bfe6bd8dca85f31a6440a8f90859f0b9c01b42919b2a1aec40387c519de1e5a142c6531c710946004888c83eb171441941ed883221fa0b4ca0b1a05058614c8ce10dde0944564400982c200242a385490bfa126470740098d3217f40b0800906761ab433881ed0cae126467083390666250c228816517c60a142fd90330522117423384631a9e07d4687840f07aa0f4461d855d231223f482c8168852317ec24c867117c610344748f6b0822117c1ce8399163a16dc71b8a5f231200b44778234850b17f40b0800906761264338865719c205943568943052211746a7828505f10a462fe816100120cec24c8671052233840b286ad03da250c72682cf02660be65b582c8859f052c26486e0852333840498e36850b0ce419986ad0d86132427f85f90ffa1b9c512821711e20f6a004c16100120a442fe828521661c0417c84650812100c044821d08ce0bfc19786db0c8a2c9c167905885ff05842fe8ce1093238da004c28505f213c42318467052242cc2fe870102c22e844a1845107ca002217cc285128617f414890b30e0205845d08c4a852305845d0828507ca250c2fe84510522119c23184f709e21c041108009a22630ec2668b9f19aa2f746128cc1199601dc1d8800500121d1481a429182c208842fe8943050a0bfc38086770d5e1b74347816117420a447fb841111d234dc7cf84cd05f2400c0a542ff82c22e842fd82211fee133461b42918cb61c0436e86af17450a160b085fd17761114142868f0e0219dc27982ff0932126c61a8f2b04860cf2142cbbb1286111425181611742114443c8c1d050a119c5eb80e305221e9c0448e531c1613023d3cbd7173648dc5f3812f025623f2148c133028e2f9c5a38b7e850b05845d08879183a111425191f5186a371c61d8cbd05222e6c66b8451026605145f38bb5007e3c6404f8bd7021e11ac3a68cc5050a1e9a5ddc9430d3213341484ba1820a377a5c3c5f91756074c61682348dc313fc4958c2719ae2e845c386e11775312e5058c37a55a221a61ac44523c12e2e4958cde936316fc6c08a0e928717f40b083c51edd085e10b82230b7122fe7638ce08f0316fc87b8a0e844b17842ef88be82c317f45c582250c8e16bc0b086c10e02133427991e082c32e2c09985fd1716089480683c90fca266c2a385a70f021a7c0a2814715f22b4c55f8a8b14aa26c40b04225971604fc112441b8846106a47ecbb5203223f45eb48f3875a2bb22ffc3ad22b90fee0458f5485770db41d583908503249c4ff422b8a160562112cb8b026619c434c8693044a2e2c23384610d3e126c2fe8281099a1ab419d8f8d05763d1c1fd8f55011608aa2aacda921050fee61a8d070aa90a0633886b1231630dc9264225971617f462584351a02133419c833b0d5a1a6471d8f55005a105c34f8145028e1a4c24384510b820a0426783f307f6353c11288f318a217fc2f0889085032e2c2fe84351a02133436189431eaa022c01686930ce20f245af82811fde15742c28b1d0332389c91342818d3238ec349869f0ce20f242fe8d9f0b0a157414082cb06a208aa625cb8b0d32051c2288c7510f23404266833b1a0e2fe45e28b7118962f7a683c42318a131d65bf8bd7183a31ac63a8be6999b42a45c64c85934200143a24a0b9416133263ac0a1206a1d044cf823b2095312e211875e988b028481a4c37a3ea47da617cd0109992d1e01e8f3285773e1c15d492b968e47444958880980719247ab4bf7810238c25e7c64b1a492d767248b5c879f1aa41e7460b837e182a4bbc0f112ed0f762e083dc978316fc91d44e389c2138a17ac31705e92eae33c8baa82eb068c0ba4bbd892a3e625d4c5ef244126ae32d918e8837106c4d54b8b8d3e2e2c34c813723952e2e34c8b8b0276472a5c5c699171604948e54b8b829642b45c54ba391d243f42084a5f86a22c7468348f3985623cc52f8c5691db18cc47645a98b5216cc20a4b8b973e31c476c8b8496eb06ec0b54b5f9d0e42dc2424b2b8c5e4732583cb8517722e7c5ee8d09134128c62ce85a5045d27be5958c3491e72f1491a8ba691d3103451e85af0b4e1042473c03f20411b8e47488e711e51b860748c848c0735e46be86008b7b16742d2822c8487091412180368a3302040398b98896f046427e41cf87aa073a17ecf970c050ae62de85c310650a4643c8cd4851b195c363428596ea4a94666426d80ee020c5c641fb8d3e081a0eac133040d059e03d807d18d502c61f390a280eb01d45af40658a4210d2021c0430d323932021c065008604a4021810120ae059c2a6804300ca029408080c5025602c42a386490d3e44ba0b3c0650086029433686990d5e059c13f8b5303f9059e02180650d5e1a643368b8b03f6146427480b10dc6029408080c50cb604ac136812d0bfa0a14149864b02ce075416442858cb6029414281bb0c9a3bdc1bc81fd0aae381a058c04300ca04ac34c85fd016208445f5903f159102c60328b8b00861a642fe86af0cda07ec24e84e90dc6029408080c50cb604ac5a9917f03fa0ae42ec864d214a)) (q (ReplayFast.packedGroup 6 0x301c5f78bfa906f4a84630835718c920c6658836318e51f564738fe11e250c9641b8319064a21ba1c3c3c7203d0e161c38385006a41e2310c65304ae1882369ccdb17ba116466546cd814241fa340c68d0d02193220dca2b24dd102620d84088d8709943398efc858b067416244ad8cb63eaa253cb751d610cb60488e1683eb254c36a41e98ca2194c48d417982f20a4a0e5c5cd03e905fe0cc822e815302a43ef81cb02fe02a4319859f0d9a1b0c589417f81521f7c05486330b3e1b340e58b1302fe1f544b541cb8abe02a60e580a90da627240f48f89149e344c46f85bb0b4a129c196833f03c622bc9378a1f1039129e46f9007138a08ec2538d0b061a0cfc13186030cca199c4a844a7821612dc0f188af0bc208ec44f84a713ba249418f817118be384c61844a788862aa440c8d93094d07a67c48a4f1392237c4b28315095a042c4e2814f00a607a23c1c665253a1b52256c3431d3a0f744ef84ad13d51b4e75080a903963e245278869115e22cc1ee88308153072c05487831a26176c27e88d30e1a450466c8c230da60d845bc46d38a120d8c63740a99d4202a2355c6ab20bd02a60e590070f06344c2ed80a909fa234c36988ad90e20c5441c46d3905a13f4469914111621e5c36988ac916322c418a831f107922c64138823105e0c4c2218a20915b0d4465a40a983961e0c054889d1a26176c416c86511320f74416477f8efe11ea054cd130bb6401c05487e10f2e21c441c86d3062a22c23cbce590f2d02a668985db200e02a436988ad021605344158ff90f2e22c418a886291630d4464946d3867e41643698ff91f3522b626c86650daa206467d882b1d3a218a3cbc25b05c23b343399206815313643328d130bb6168c80387970216418c0a684c121d632a47fc80a90c9618f445f8ea901fe343c47f82cb06a209423cbc86306863a0c3cb47a7868621b23cbc3431d3a3bd44114783949e072a351c5bf0bc21e0a212c41b13ed072e2128ea103961c046578797062e0c84351883d1d9e0d423cbc701195e1a8c1a88ecf06ab21bc189884a83971094750879710d21e5c0e588b3116215c445688310bca17343c141cb8f2e109435887a706aa072a474cdb310321ece67d870b234d072e8a181cb0c1e1ecc43488b30686293464a47b383960d442f78247225a3cbc8ab4797884a3a843cb42cf85d20b3a3cbc7970f663814469cca7181a142465647b38f661e9c468cca7181a143465047b38f4e3034657861518ba14041ae8365085210bc6498c7905c60d42386c7b30e1a14242858cce8f67307c611850718351e9e7028797884a1ac43cb85ef048e072489691311ebe183c7978fe3045d1e5e21286b106a91c36669850d19b11b8e6128cdb0a12337a351cc2506ae32da1aad20d0a010d4e351835506a62fb2351cbfd06be2fc2307c6b11b75109621287010a3313f40f18cde884b1e5c38685190c1e109427c8cdf18460d8c3088c6e884b13f4212460f8dc60c8c4af442599b2337c61185ed07ca17f41ab8363196a31bc30a8cd32452088404083b5084a2e0c3d98b9c8a3314643c284f918460d8c1238c6e8a33183c38684fd0baa300c74b83e503c6336466f8c2301e217f41b18c6f0c2a08846698519076a1a8c212470d8e1a450427e87a719bd2056048867c8f4f3364611850d06c6334c30a8c6e8c1f183c468898112f21e9c4c988150e020f3473785e5144523463d3860f0fab270c4dd89d506861b643e687ec8c1f1e9c0bf8ca7181a32bc28687010c1e32820bfc7d506460c8440a870111a225bc4c188d312121364332817f12fe19442e28ebb06ae0d4c1a28c0105c22502468c7d5102a1c04190832311a225ec5b7890f11ae05fc4c648d186420c8c4b888e9120e23440bf89731d1e201c6778dcb0ae225d2474c321064633cc328890512ce05fc4674815984a336c28484fd19bd1f5618b870d994e3034284870c8f4f1b0c3cbc1e30e1b13f465646e195362e4a361c6c312ca0c5c4f089ed13f2110c33283430daa20646c990548d871b0c18b895e8d8725c44c4468f8116491a2e3c5d51b5510662d185ab0c2d102620c89b284a330545f98c0082c30eb41d88cba80cf094403381610d3223b20b0c25100ce126c24c813f0d8205844ec85c682c3019c12882990a8e0ce41998009081201640b085c78d3e2d3a204c86311c624744e685c70811094634c806704a22d52322c01d0c8a29ba128c25100ce169c2d786470c9219042cf8633093619c424c81450266051c2668c3508ce38ac881869917c6185a322c0e50142395a2aecdcb24ea21aa232c4f321fd0f560b88f1e85f31bbc5a9406784a2019c24d8261893227620b4c24d1bed019e443806702d2094437a8b5280cf05a433880670dde09443ac833f10c615e42e988892406171c19d883f152220aa033c1690012121c130888d0bd61bd487f8067099e185c20b888f0faa2212130c16909e630d42d586992389019e87f84630ae211742f585790d5e126c2d185a50baa46e419e837b0cb63be46a7826104be232c00d8f9100ce08ba142c34f1f3505a612882f91c8e0be424383d5110e19c42228e9502d222444478873107e136c14243d5910e0be40b4889110c6223c439834309b636b440c8cfb0e1636748d39263107d0bfe2b8887c85f3094417c88910666221444384d5111e) (ReplayFast.packedGroup 6 0x152c31982890f6a1a844ab8f9d0dfa149c1e3838d005a06ec3fa8141087219140608b1d003519164ab81bb0c891fd62d886490b3e082c14985b10c920c341928b128f6b017c14480ff0a8e15241e381c10f690a26282805f0c6618ec14486a10a4e2612144c05f0a8e152414482e905ce0f1c3dac8d91cc50a26193800300be14142a3859f0a92153480b82890296144c29383c7071a07047318ac1086627f459a801d0f6a1fd47f889df23462d423f3c7db045d0a26144805f0a4e14144c2428980be405c28285b10c92167c1c689d1130a051c18687e713d905f6457800280bf24fc144805f02fa40440968a35132a000c1be8b66932b0d8457b417d80be18cc31d82890d421bf449f85050c92351c817817d0347084445c92be82fb19246a3900f013628143ef835480bf18cc31d82890d421bdc49f85b10c92151c2cf854d061a017c1499291135e083c7848e2104424b040be90591531017e14486330c761a8437e893f205e297c144902f132a16c449f86490c6618ec35086ff0fca40344f08a510a0a167c2a4854d0286359c062801d001e026c02f92bf132235141de8a1d1486296c55681590ea21cfc52e907f03462aea4cac5b1127e192418686330c760a2435086fd0a0a000c6a389ed205e28344c883bd029a14544ca836113bb291457a903b14f50a264f98289025a2922144c69b127e294c14489f3207e14143dfc5490a9a299c1708ff11d5e277451f801d14a215242a58dbf144a1efc22890bb218a2a8452c90411539299e81f8a5e94bb2b3483f8ad094b7296c0d18a5c94bf16c4324830d04220c9451a4a5393e6050c524c69b0a79290e54681a3151d28fe55f81a315a528f654b80f1161d27ce4f98a3b8d361f7251ac00316160f7c50a4a2793ae294a50fcaa1147e40ec53b4a0d8c9234ac2d8859f0fcf082c192429b8b4e16c42a385490a9a0a6c7838ff10fcd27ce34d853d026227ca502c003161e275c52449f38a0a1a6c4aac00312aa2d424f6c003161e292481d8a7e93bf000c4e6893b95c224ec521493f940a04ac5028a3b14ce287c37f893f13e6051419a86459ace19124daca8f034e2a4a49fca051476299c50f89e10b3e283437b86fd0a0a16c45b1820d028a14d46e289ed127e3bcc19e80c11b063884035850308a228944ef89b503522aba4f6ca05141a28ec0a28b6314ce14144f68a271d5e1912513c9e11e5a3fe42288a2493bb29b44ee4a1da18a2a8a506c141140927864f08ab71541281651e8a050266288a502c505147a287451d8a6f146a287c37f83270dfa281449f8a0d14e629448624a1d9456000a502c0030c92297c4f98f1d03b6388404d8a0513ae2872502ca27019a2812539c1a703462aba52fc64914de0a5c2d8859f14be370a537c5470a9a40bc19a929094bf3bac0a54a3d8a0a28f2528c00307620ecc5a14a4b995208ba51ec12f028e261251dc69b143d0c9e5288326946b000c0638a2b953e0f7c5044a0d800628341ef8ace944b000c8d18a1d96860f7c50e4a23a326000a50fc53d1417051c3eec0030fba2d224fcc0031642292c81d8a8093ef0ef41d48b51167e29547278a7293db27344ef4645803a000c2a4854b169a2a2455e8af714de0ecc0d582cd01421d14322907f08a242ec59d49eb8a62465c35049e181e603c454949df936a2b52183c30709c628ea4eecaa101ce29624e6c1a9034a2aaa4e4c5d31f8527162d3859f241e185a43cc67f095a11c46a941ed83da21e2303c60724cd270e1fe843492372ec44e144218d6234ea209c91b08250c1635983050841061610182090b5a35c40c249c389fa36e428049bb87724072317c62f0c7a484c36248af87560ecc59c487990f222ba004c009008526ce2f585ed09fd264e8ad803524d9263633884951da1260e3388657051a019c350429f853e2d945e582a3188122de33890f5090111d62d288b688df17b488a8616854311d42378982853f2d94150829f177d25ee23f898d0c963ae248acc0b122a25ea180c6b306012636317863508fd0e8600983a0930b000c5298a8920762d32204c98506861022234c4691479262624d8499006d26062ba90b4884b0a644c04409881210924c1c3bd18b5245628485071811244e48a8912930307342ed82030b5a16e248ac505182624524bcc02d1e4d0cc6198897892ff372c45d497b9946143460747fb888613443fd49799d8e3fb46d4466b8cd628d23e1c7c31b1125d62628a0682ff07440bf49738cb625ca497d16f125d25ce16786a092e3198c676478184761e024b7c45708aa2f4a4b5c63f0d4125966558bcd08ae32c22b1c5c116590e2e1c5856292bf17bc123914c92a30cc478149438686408c36b48118f9a204450749419bb6204c50749259bca325a469cb8f11a631ec1b28c5e9237069c0d68c38921f283c44641fd911a20ac445883f22c22222059c0b303f924261b78f44920f269c7548afb087d06060dc818091ff18548d5435586aa23f618b8321107923c68bc8c6306ae2fd20f6c42303d922c64788cd1116123c66688c2091df0c5482448ab877e45aa306ce110c1a0862192c325115523b602081970035239e04a8d2291bf421c00990cc91a70d8c1b08c54917f344c380447b812e184c23d48b38d2a1a2432648b1984e141c60e40b981da02e244fcb7303ee0044891435386a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144319863b0d42007402f855f016a26441de800311721bdc28f92bd00b2288c2d785a70816151c2a68f07026a26bc7978a41060e244205acb1315ee0d7c571405f803a192402880030272351c09e86330c761a8429587270fbe28d41928a4f0fca40340af40518d362d5434d8003027a1f7200ec00300a20414033801d0a5a0802028c003003a025431d8633078e46343508f9d0a6210fa00ec003027e288c09d8003803a1a6402f8051003a0f2456480b5018e000c5aa40c78c92351c14981011a35000e02f8f23018e18cc028838d016a167c363801d0a9a152c0b48101099a4014001416980be014400e83c913b22b22063c05f0c6601441c6801d07922b2405a859f0d8e192424f8d1b02d205941498a350fbe0c92060c521185e267205ac01d0d322d540a280b480cf125403340b5816a0e3402f40b580a2007434c80c1026602d2060c5a70a8e167c2a489ad0376185c95840b580a2007434c800380062a9c5a48abf14aa2a2c57c81ab124641f202fc051003a1a645a740518d3e007600e80b50182017c0968050816b017c095805080bf0074063805f016a40c41c692be816b007402f86491a8e40bc02886330c761a8409881a280bf031c028801d00be04cc05a9030818f007402f8649018e351c8178a411089031e028801d00be04cc05a87b480a3017c00e8051016b15242a3807480a3014400e80b501832a8c57b8361162502d605a8051144502d6028903102822612028c01d00be151c2a4805100eb3e743bf405180ea014400e86330c761a840d980c702fa22e414a8003016a1c9c0608a831c41031e0d9801d0c6618ec35088b9003a014403a81b302861c9c0608e21043a031c54189b4818f01440a180031456007452889e1018e43120d9c075003a4afa0bec14300a101d60a28051803a18cc31d86a100a201d469a814880eb007495f801d0c6618ec35088b9003a19246a3902f148216c4186805f053224644f28c7f123d014600e86330c761a842d8859f0d8201444ab8f9d071a34d40dd820d003a18cc31d86a10c9241d402f833d189e1c02028c6330c76007435086c100be191c32484cd0946130c0a38a6f052e014430888b914f2076c36f84f500ea0a540be8a9f202a244a0bec0c7207a3d943ba4075803a000c1d189f906b62772028c01d0006014414a8075016b0f7c54f407580060df481e877500ea40dc1ef907d15be1ce4392905280a300741d1841500060df41b29036803b014400e80ff016a42f417085490a9a3fc453285a70b620e3411740b58d362d5434d801d00a2050c81f8145042216c4324830d01fe167c31983c70d8e0e340d980b502fa0304192417da15e022c71040b580062c3c53f8a3d142a2acc56c8ac7076607843db4051803a000c02880b50252464a05ac01d025a01460288a230d36014481380b50b3e18cc363801d207e1efa05ac1450039014634d805080eb2aec2868ab880a300740a18b54803b1a6c5aa869b154e1a6c13c838d003a04cc05a8ae4803b007434d8b54803b167c319801d00a21a6c363405180be00742a4854704f218ec360877f03820f1c19984c90512014437880751e1a2cd4171873b22820d4482c8b2280eb43cc03a405180be00742a4854704f218ec360877f071a0f1c19c81470992169c320910302fa271402889790dce0abc3ab417d84f218ec0e083c70c823c3459a875680a3191c4fe89c509f22cbc4bc401d84f2017c0288149099a0e3413c80910d36192431986470c76130c251827900be0f1c57281c1241e440c59a83e5003a02d453b8a290faa296205ac3631631014613c838d0d36014203ac5a70705014631d863304f20f1c53781c115ca29540a3832700be16bc32385b10c9213342618779220605f40288075016a1f6c1728e21139a191404d871304de3fca144c9850512052414d86c112a9105649d80028747287c001429b851209e402f829a8707392c3c28b58853718ec319838d078e169c32385b10c92190426684c322061f9c3ab42898b62192402f8279028e0c3431d85a70b5e191c2cf86330746132414c86c70dde1bec654904305360e0c21a83b90512120427e8414874709e402f814713da16c4324830d0122242c17490ae84f309e481883a30f6b288c001900f0136289c5a643a3930a09e613c8131147509e613c869b204d0b962d8864906561f8c1874295a0b6282213cc69b04f2017c2d886490a8e167c2a68a0b061a0a344f6890b1a563c1c0a442798d3609e2144c1490b621f6c2d3859f0416292a13cc2e50a8e152431d8e63204e017c2d385b10c92167c4fb8a0b061a27b40a4828d12162834170829b0dce13348e38ea280bf192402f828904f2255c01881bb052a42f40958292852b09e402f895703760e34319863b0d42149c37e82890b6219242cf907521f20a541d18dc302a50a5613c805f12ae18cc31d86a10a4e0684282801d0e760a540be87b484f3017c1c68279051216c453285a70a92153407f90bd05c23fc411742798d3609e23dac327143919162d8859f202e370a13cc5b100be0e342cf87b50c8a054c537820d078e151c2a48e63086609e414490f9059e0cf23dac05f078e151c2a48e6308660e342cf82890b620cb4097820b059e40ba322c28900be132c098852702660e342a6854717d64a4487c8a0d16310a2602f863b0a9a) (ReplayFast.packedGroup 6 0x441ed48778bd61abc2ae8ce91c29092643b8b610126092243bc90d1aa121d645f912a90a3167413c48459dc63b3c2c08f94902b0cec5274811869e3e12310c6710c41202e2e091868fff1bf492047f58c3e0bc23f3c33314e10cde37783368fbf05ec3ee425f84be1fd2193c32711811be61608eac800b01dc1f480048d73429464e44ef9ff20522271c4df10810c9e2718898818f131c193842d092a13bc02180c689df0c9c44644e389be2292063c8912502031c44244dd8cda1ba2193c57102130424288849f093a125429086ff098e2764193446f8ce6196c3938f9a864f3e4487f846f0d3e0c9a237c06908dd0c9e70082cba17e0b2c85f84e309be21d2084c6ff00961ff437f804b064e14ec219843105c63e4437f83270a76184c14c8431086610ac33984c709ba380410381450212034485f44dd8dfe14ec3098299086210cc2158673098e13747008207028a042406882ca89bb380426f84e1040e051408480d110e90c9e76785791122133c77581e911fa0c9c35d404b89ba10b42b8842d009613bc28990fe8aab17541cc44ef809610b437c853b099e155432d84ef0bd648cc26385791fae0ba47c8902b0d7222244158f8111051ae60e589c1137e23744db8997101619441918fd08aab155426e44ef8df210ac27746078646208a2aac42d009648cc26390ff0af2133c44281e90aaa390448b4555910a07a41908e431105012e02584dc895336a493c801a845b11240cc85548097131c025822d0fce22a2116c04b085a1bfc116853b085622442bc84a909c221ec4288f2510c112a682c835119710f562ae8e111bd108b6216804b0dfe144c44890590af2257c2b8888b111237bc4d1404b898e221421686ff045a14ec218842b098e15c40e983d500960cfc44892811029012e0e985ef0b423ad413488cb0c261824025915887ab16843388dfd0fbe03e43ff83f10f6908b6263822d11090e861a28856845b10b42b8842d0dfe144c2f7857912be133c2d084c7045a140c1d0833f09520f521d0c1d31d823ad431b864b04d20a6423c88cb134e404c3fb83a122b112a62e58d971af61f644a343d58b96253c4e788e50ca20c8c35c84a9101a042c3bb8ec307aa2482116c42d0dfe144c2bc895f099e13ac116833f102a2042116c1d30bde168475a826b04d236a44658607045920566bd81f4902326f44e747f582f60a4a3f3c94d1cda258a30ec7fd0a2a338a216c61d085a1376265888e885b10b437b84dc8fcb0cac75344dd885a22343fe87e516a62a94431887311060c5c40884dc8fcb13b433b8e3b0cea14ec91e87df9b6e0ee48788deb1bf910b6216861d898e2212216c4c7099610b428a8527112218743ef888e839f016c03581ce8fbf36643ef8863111a21cc2f080c719da4a0433186bf11151876265888f11223bac44683cd10a6453c1a288191d22364c30e8653095649ec41f46bf8be63a247e4839d0d7e11246d4442d898e132c2168891111e1f7c2e58d9710c6223443985e1018e33b49408daf1dbd1f7e4298e6d10c510b67758891098e132c3ef888f099e14ec270888d2502214c4398671068a10b421389731d221f8e329883e8fbf2244265888f018e22323eec6711c4e15323edc75f16e11f562e085cf11f51efe3fe882489df13bc29d42cb89c621da084c2cb0212266a210c08b1ca1000e00184208f6f000c43c430580060c123dac0031ee5181e00186068f0b000c48d430180060c02234c00308d11dfe00188b28583000c160460d800618323bcc00317011a0600186808eeb000c5ff475780062052307c0030c1d171e00185c6895b000c256473b80063fa210bc003042d1c9e00190a68db7000c36d41f3800607ca0f8c00303e11bee0018b6c8097000c02542278006089a378c0031db91b0600190968d0b000c5924683800639a233ec0030cf919360018f9e8c93000c5944479800611e2323c0030d0919160018c828c83000c74d41eb800607aa31dc0031e9118ce00189fa8c43000c8c545f5800649322dcc003175116c60018ebc8b5f000c6d845a7800648122cfc0032219157e001913c8abb000c898454d80063a522a5c0031e51011600180448433000c10c454980063d4a1ffc00307fd151e00186828563000c158427f800609fa298c00321c513e60018f868987000c7c6448180063c1220ac0031a4d029e00180a68747000c6a743998006350a1c9c0030b710e36001864c870716fc916436d86da0e42026c0030d5e0132193c80719de34642ae40b58baa073405a43079136137c45342e59146012442b429b8bc249cc50742998c6e25aa14bc665112d0a56001869508f10a2618d862084f305f44c14211812e23fa106c317126106ce18b8398834712648e7417f8c7a2f3a0bec6fd131905a62fa817e818f35ec71f87ea816b1acc79d40758be6423a02fc3af072501661d78e4e80a3025c1e28dec803b0c744fa400380a2000c814801c80a300742a3854900a201d4028800311ce0072028c051003a000c31d86330a3a27aa028c003003a14a47d1805100060074294895700623e82028c003003a14a4473401d8006016472a805f003a014405a405f803a1f7c0018059020a14946ef8699000604e409e869f0b62167c10786491a8e28d431986c70649016600e80030c7618cc02886a100be02d44c880331bbe)) (q (ReplayFast.packedGroup 6 0xaac0108c69075e23dc247808100f201cc3dc8c6b16e22e343d182fb1e5e319c1f28230804331cc2848c7105560554279849b178a00845ef81330701008602e8895055613cc24d8bc508e60b045d3809f0b7200844f845b980ba225415584f309362f1423982c1174e15ee04f8d5c89032e9c04f80791ab90b0602e8ae71d5e05140968ffb09020b046308bdf191221a224dc6cd093513ce3a3873f0f3a1d44279848e893726845d344998546124e0718f1484db2e341f283f71e2609b4635443f88ae141c8b4443784de48d201ac1a1005a00d402e8dbf075e0eac1d68c6d18ce31ac8dc857b087d10661d590c485f701748a890250bda0bea177c079034200b401a805d0e1233ac4938c6b21520f9421b4061805e2f14050809d0c162f7a017c02f0be22f7a017c0f700ba34b40308a17005e3e8463582ef0c262e9c57390dd0d0a315c075806f171a3c4c396873718e2106431842ef971a0f941f58b9718e6438423b880880c301746968b8d18ca184c5d380f700ba057c037808d16e200ec2f88bdf013e0184630813f18e10186177810d0e9e1cbc030445f88c209fa175c3c71335017663884cb00ba2fe42948525024e04f409c813f18da2dc45d3816701da0baa20ccae7232a3cd413b8c570d0630aa175cbdf013e31845b882eb0e6e465479a826f04ee315c1aa8c2b03723dfc22f42eb8e461d34150405d8a0a0aac02e8bdf02622dc424c805d17be0554263849b178a49641758eeb1ba10bae07d8eeb00950176155815509362f142828ae705d61c845b8882b09262e3479781c900ba03ec216842b0832171a02ec2ab0a0a0bac3908b7102862e9c415805d028e31840aa8ae70b7210b42908c6b01023fd4139827718ae30ac0dc89da89270aac28282eb0e422dc40a18ba71056017404f814718c2055424d8bc500e600fc7fa815904e609dc3a88c5718561d2407c81b9021a00dc1778c651d460abc249804a85d7042c265849b178a076c1758ba71ff6051405180f51d5e3fe46b38c611aaa096c75c8e0485d7076c36382ab099614141758ff48d8f01e40398b7119522e32175c09f03b605643a887490d8e2dc40a38ca918c22e3418c82ea8d8f05643a88749013e09bc05b81db02160554029803d02920434176833c8937126c63886c718d61484636851318e6115c5fc80e30a0a1b345d3809d22921cfc3a881590042356a366c12d02861f6c5ef46c78d8e31c40a18b710d8e126c5fc808101c631c428281590ea21cfc1ef8c67216e31a43668c73168a1d52366cc71025a14445ef86cd18d91d560968bde8d8f126c5fc85050cfb2e9c04e80811ab9126e24d85f117be028463885170a4a31cc6368457163e1d044cf871d0c262e9c33e813d16e119f60508167007a41240869235063218c609f8c608c2704e4638460b82422e9a2f8c12718e1126e2948c70876f421c634405787ee16d2000c0f116e201e40ac8755127a41046348751124e0edc1b7800108a216d483883e5199900060788b7100f205643aa893d208231a43a9899f0ea21cfc58f800112122a1402b44998f162e3222fcc6104de09dc0c28181185511761da83ad076231b46348c67080e118c2da4413810201e40398c6b16e240b45c642298452104a1f8c3b3075e319c634836f1e210aae57380f101de038c0748c6d18ae2f145d38eaf01463fe415b82ab0c6211841c64399826231c21c0c207060345cc41b42fb877e45ac5738091077e157433e85d1224d0b36708855d195102f604e82cd04ea02f2113c1c11a61042613581111cc1013e7dd85830b0230fc02785710212223a067c21b040d013e2c18581187e0e042bc92330ce2125437f845d08be35dc29e803712e6184c302804f044e359c067814d1c3247b488b913b1ac24892113c6130b0616041138e191a9a081a113c6050c12184c2c18581006e19c42d08227039a0e648f88d5f0931089e0e486090c2615c42d087b504160fc470e82271ec222da027c6050c12160433889730b0600dc2b885a105f6474c3da83f10602357c0278499808a0f6a180c6130b420a54068835113dd0bee30286090c2616042c180370ae21684197867d09321ed418082fb029635344f744998ce225cc1f8804f052a359c068814b1d3227ba027c671116e357c534804f0295117e37f849508ba16042c185711e9614dc47a8dfe88bb10ac40243818b0215c45de83811c1a4a121c0c9e70dfe10ac3de911901ee021c7c8416188c2117c2238449088a117424c849b17c6019c24a845107ca102c2d186c70702133466a8c71199633045ee8161010608c43c785f1034200a407080e51772323417391668be3126c24c8c4707be2e12279c02102b10bae01f810c854323bc827428d80ce19b468f81bf2562086c2f8401d803a0d34431401d846e0cfc1768259051a1ad41aa82a10af2091c0f4801d10550a8612c888d121e201c68c82f10b2626c2146c88f0cda0bb437484f3099e38ec35786571fae06f423c82eb12f2182c146833b19c215e42b882a10fee110441f88b910521dc443d48b9917237e43e78ddb11aa20aa45cc82f0ee222823bac77522e922ce2fb8d9b1a0a4972457c4f9134919d624a80428be319d42f88bc890f3012c29b44b987ee43c2113d1ed097205320cfc24703921abc2ae86f516ae43fc2f58617044e0fcc5e1819f0032) (ReplayFast.packedGroup 6 0x1bbc530449781ee3e82246d23d0a7911b627686770de61b942ce926088bf0d3c5ab445d8bbe1f0c2b044558bf20d3c89b419f8baa160c2b8819e889f1bbc877443f8bbe3f3221ec6530b9628da18cc39d09d6104c18c847c882713ac0b0c39d02c1103634083bd0d1a15a42398e2c880b03ec6ee416d82da3a1219bc5150a4e14ac291826c80cf06740bf401d8dde393419b888d0bd62d5c2bc85d3140e293c2b8888900ce160494a883f1ef2214c00e89a90c2e21dc4154337a06621cc20e85e3081a101419b82e11056214c6ba87f119f60be446a8862880b103433b86ef1c9a40cc32b84510d5e3de4202440d8dde2144146440590e610742fe850508f225e44d3843d17ae3cf45da80a723610bf62f082fc87f31364929897e87e320c461343b78d3a234a1ccd2010fe10e0662182a318f90bbe26382ee86ab0f4c25d812724d10c762f19230851b17f433686ef054e0a4c3738675008600241468206852719b43778ed084f3053c90f815282c30c742f98d9f036a058491380fb1b5e1a4c13c8d870b5204ca13cc40b0b6617d20b0c3c91b3e06d433d85f303360d5401b86990ade1a7c03384610c96190c31a83e508a2058404b8d87012242ac887820f04f2352426682930c9a2c1a1aac4611ad1058631a816108190c761e48d9f036a125c4949283006d0c666cf81b501a224a435f4301889e0e320bcc01122120b3c0bc42fb838a0c744a082f085df13a425f84bd0b5618f47da42cd9e9e1a02160c5cb0bd2136c722880f0f5e1ec468b80cd07dd082e2ea8247244a058c10542b19ffa0e32155c2b10d410a86757815084ef13543e5881d0c461292136c42d0a6901160228b1c845302340af420195ba1b120a2c6ef0dd504ce457846d1d5502e62fc834d0dd902661a790d680c302ac752405d877614447ad40398ab60dcc3bc40358146036484d845e805f0d7c000cc7100022fe40178bc5006a31b4099845918d20264639812717be00e40a280b90e5500e60008bf9027a2dc40938bdf007a00bc5e2803518da04cc228809918e600e45d3806101ce017427d84a302cf043c87280ba828b101c13640b980022fe409e8b71027e31840938bdf00722e9c030803518da278c38e80b90626413a099c039174e00045fc8061005e2f1402e89a1246a1d046388127133e278c38e813f027a2f7c6308b711e6a413c62b8319182e411c5c6409980722e9c01a8c6d00022fe40178bc500ba115c4d0874118e2278c093813f17be318479a843f18ae239c63540398002184c5fc403580022fe4082805d1f4231c40008bf9027a2dc40938bdf02722e9c09f8c610d3e315c79a87390e4a1ccc3a4806102ce0a82010c08d237900060008c7102aa081c010813317bd0006000869f18d900860008c6d00ba2b9c010808100f201cc6358b71171a0f1401c402198e200840a18ae7000231b40108147178a02845b8814518c2026401a414782023fe475780a31ace355423084ac806b000463680210202017401a903518d61144100409987e21d0201acb7100ba221c01a8b8d000231b401081010556055420b841f01320bbc860403580420004636805d006a31ac638888702862dc421183df111a319c2bc91b8806b00046368101021601741e28d87220644046398f6d110e368c680889109aa2212010c00118da0aac02e8ae7174e027c0238d5d0e661ce43a4802118e6134c2858b8d18d6022c1e2910107f231a401c8b71007a043c26880351e7a00dc07d8bc480730b3480f402182aa2e9c04f80470e66249c39f874918e21ce40008c6d004231ac13b8039007a00fc5b88b8d010a11740a38adb040e068408390c08073000463682ab00ba043c2518039171a13ec2038c6915d60b042498bc518522cc4751822885830b5c34f8c5684ef0004636845108ce126a01cc00118da0174846806318d20f948834021800231b402e83c5220639c45c6400186aa2e9c0008bdf080a008420982c118c2055457380391fea40ec0a4826f04ee319c61582fb070a31ac32c867d08f22f1201cc00106aa0b040aa850d18d600e417d8148807300045ef845506aa2e9c04f84050042104c63383b3156a11447518381178a00e401f8459076e2e32000c399080a0d54160815502a600041808c6a80032dc416080210a1a0f7c41b8c6722e600045e24301804212cc1aa8ba7091a0c0424dcf3d17890c061608300891b01742288de309f62f141fb845918d10d561aa848d17bd0d5663882c102aa050c1aa820705820a2c104893886ab050c5b8845505820aac0aa820701fe12045e280a106aa0bb4827874d0e9e1d0c39280c920960a747398a8486ab050c63083551a3e2cdc1048a8510c60c4c411448d825a31c21f8c99f0e3a0fc2240c0a321bd11561608836880b0b040aa820687e301e415042c18582051c63843818042017404f80470e66249c3a4810f09460e02160cb7100f22b0c5ef803d004201746388145174e027c240850d18d6011c399873d124e1cfc3a4879d021e128c1608451070313ec1f283fd1e262e32160c0210556123406583f1178907562b284051ed10086010845118e6115c5e28ff90a1205541608b7109022f7c6f181d518e10b06639850905560084228845518d20b040ac875313c6115c5e28ff9174e0e640238bde858302040398c6b11be2e32010cc730a12))) (q (q (ReplayFast.packedGroup 6 0x150457481a703221d9c3a58039160206be1d9818280732ba40698ac5034e0a742a2854103221d9c3ae8039148e05dc5588ed7045505de2a2853f04ea05da01ccae901a62b140d38a01035e2c046b38ebf0ce600e20d7c29d0a8a15040698ac503221c6c0728b0d00460ecc3848b110272050c54a80791425060e2a1853f06fd034e15f8afd05662ba42f981b101a603443fc8b09030611cc2238b05035e01dc03e8a2d11da284a0c1c0e5161a06c406887f916120ed42288183036a0afc57e82b315d20b0c15e8a010a8a150c2a0853f09a60e346b38ffd148e2ac413a81770eb61e8c1c88b0506b634c40498a948363060c1598ae905860af414e80231402151429f81b1071a12b47fe8d671562291c13a81770eba1df416e41b185860af45008635036206bc58283bd1c4506c61618a0103622c2404086f1152906c60da83c711ea2a54039821d145906be0728b0d075e060c1598ae9004628042a2853f035e2c043608ebf1562359c523871304ea36d20d7c0e5161a0ebc01185430a7e00a43c8837e83070acc57481ab15620a2c0578a01035a2b5c3608b0102c6087c31a82c3057a0394350840d160a060c0f5852d1b1a36a42288a7d20d608745848b951459060e0b181b5035e060c07a857d036114b60f58d9106f106c63fc803701562c22072c0fb01ca06c42968ac505662ba476b81ab035a2ac456b83c9133609147f7452d8362069c1cac69f15d106c61ca852d053a15142a081b1158a064438d80e521122a5407d802322be005c0a690c3160217fc584808107621c222ffc3c51e990e56296829d0a8a15040d88ac503221db43c780e50a861144233846b162a2c1486c839516120f941f68a2d1e5e10840a4452d853a15142a081b1158a06443b6878f0a8617fc228846708d62c5458290d9072a0f2458483e507da14b4305d101145917fe14e85450a8206c456281910ece039452385430e3e29f404f85f18e0e00f450985ed827a2c420d8c2b3057e2ba457e85ed152a17c438f8a7d01f6150c2a0835915ae2c5c04981b10a5e434c6ee8d2d160a2c242ff8a2c8be317b454a82bf15fa0acc57480230a861504228846b160a17c458083ab07221e8c384806f162214948de45f1878217c42f9c35915ad17c60d8898a8bdb0afc57e82b30bd70d6c57442b1810201fc5848ad703623772145ca01034e06ac5628ab1057a0b0c158422ba12200647a240e59ace03940128ae9053a008c2a2854104de08ac562877b032108ae50082c3095a11847fc40e5804a2ba407d8a01034206b40d381ab15ae2b145588ddd0586359c01c83c916122c0401b80ab811e0f7c5094035810208aa012c2af05663d046b340238a8a15040118025152a03a407780e3148e2ba45318035053a0acc6b38ac51e7202aa01ac025152a038c53180e9148e03bc57480f1161a037c5008034804b00941458ae901d603945238eaf14c50a2e2f58a4701da1a7c58640ab8a8a14fc0554025804a2c3407685ec815709bc14580aa804b009453180e10bdb291c2f5c1391621170601e81351425166e01f818f824229f2055c1771561009614e80230a8a150c2a0818f145a009404d80ab014629f4523803f01d61c1c5748767056606445624025853a009401180df140215142a185411fb63e0c6aa845108c22c1425683910f561d940c885c0831f009401180df1402150c2a08087031e3f6c7c18d5508a2118458284ad07221eac3b2859b0b832b141598ae91ace03ac523418f804a008c06f85450a86150400780a300da291c1f280eb15d20acc562818f0eda1e3c1c782271609166e2a28541031d0fbe30689c287970b843db41dd8796178c2e087af0f621eb42cd83e307de077418e40098dde0a9c22780092555055e16d815706d117a64ed842d1be5171e1a181c5062a3f520f3c35903cd16e62b289d48b67061c389418d831a1d9459e441389d6104c7e445a9865e44ea2b2c2f9042e1f82291d147032e384c11742f985f20ccc527888c8873269c21c42f985f22244442852309aa3ea43f887ef1b2633bc92d87ea8ac3222c02488528a471f9c44344e389c6210a21cc979202610e4081853c897f145c25f403392e600cc7c844bf8a22012a00ec01d110d12f66d781e2893717ec830433b822a1f7a10bc2170676126a198cea90e19085e19d8a71097a042419d83311efe085c6d48ec6842f12f419d83310a4617f425f8d0d042e04f44a8833f1122200c49584ff24de20742b0869b11a5158611b8560842f12f44a8833f06763dfc44881091006148c2ed86ad084a08dc10b8da9125649bc40e85618f5a148c2f0922f110d0cc629185fd097e12f48df88910212200c19d86ad022a04c421285610662371c25e833b0d5a148c4018109112246fc2fe84bf026210942b0833109fe24ac0ed85fd086a221c2118b7d019a2e622b0c2370bc20cfc443856110ae286c91744bd897a0cec24d88908ac3170426a842308350b1634d82c4897b15842b284bd110a0cec53086fd0686148c44385c109aa106a2b2c33b14c21bf42918423110d158625e88670676176c53086fd0a46178444383cd0b82108c13b87af0f5a0f8c9178053046e3b2a29ac4d5110d14ae49584ff11a50ade12d865b1ff21c9c15b8d468a4f050c8964523902a2232269c67f095912fe19d85db10e912f632b8e9e8937) (ReplayFast.packedGroup 6 0x24600f8b0100aa2c341e0802d14c602442288d6f0a362c5422d8094812300b4531801f160204845238b09012a023e2a1854111e5015602a8a9516120244523802d14c6023c050818e811f2c2402a8a950122291c04b8a2d011e034c09085c114f9023e0168a6308ae023c58a40d3805a298c2a28543163e1c1c3a040979612015454a8097015701dc00f8b01005a298c01185450a861c1c055874107ca0fa40658b0508a216d204bc0910b36291a048c01f160200b4531809d01222c5404b845108b2023c5828a2d0b6a01dc1f280ab007600fc509812314f902ae2a285431265025e0488b15005a298c04e83b50a8a150c2a089a115da1d045828707162204f4509803b007a28b48228a7c812300b45788a62800f008c003408f803e2c040168a6308a211648368b0480ab2c242868081076a007c580802d14c6008c0ac87510f460254028c5430a8211641c8401f803e00a40d78b0c807304b453e40298d322c5a00fc79f0f361e443b289270e7a007c1d4802707660ec45868b090052291c01c808b012228b44ff8a1280531cfc0144039805a298c2a28541020229a44cd8ae9253e2b12014c02d14c6414479b82d30729007e01c8a950f361cfc0168a63012e2c3400f8a47020200a403f80810562034c56b8b09158a29f4028849915d100a63c88097161a008c014805501b22b5a02ac0230f2200a40d08097161a007c52381011bba2c2402a8a2d0792271a02ac097161a007c52381010f361e8c0478b0501560152047c5430a8205d200fc791012e2c343cd873f0f4600b453180230a8a150c2a0809d0e06007c01480dd01b228b456b803b1426023c0728ae900a237b458483bb160a05d61f4838e81cb00b453181a715de2b1410d8afc803f00e454a87910e7a1e7c3b1802d14c6007c03f807901022b5c5098b0900a23cdc574826f02ee227c55840dd804600a406c8ad701ba088457e40dd805a298c82882a5043a2b1206cc1ad0729025e01c8a950f221cf40168a63012e291c04e90ec81a701e40948a12812f1e6c01c8a95012e29f4056c12d1621025e39f802d14c615142a18c45014225dc22c8703162a2c1401f803d145a432c50940558f22008c1dd90d3034200a403b8083145a2f8c56b40398f221cf40168a6300723d4452340398f3600b453185450a8604d40908a1314fa00f40508702805b00e406c803900aa018453e809f005a2c0401185411dfe114404b87a505762c142358b0d1ece06ba04bc03900aa018453e809f0a8a150c2f84055952a00b45808039004615047578055012e2c348398eab185211ac2288b15160a0eac1b688870f4605343a88521006a2c2204bc05500723abc523802d1602008c1d981830e961e443dd873d0916011c228819080ab00e47578a47005a2c042a08055161a0ecc2848183162a1e6c3c887a30e7a011c8768a7d0136120c06e845106da2c1202ac0391402025c4d2402d80723abc02a8ad701a63bfc75280ad005a1d840078015002e291c50080e515d232440d6817721222ac2016c03901a63a94056800f002a005c77f802d14fa3abc5238a010e7203945748c91212241f455840e588921dfa069c05515ae280454a835d06ca2bf45748b170c8e437a016c03900aa2b5c0168b090106008c0308e6520e6120c54a8ae9161a114428681ad076a35940c94095a16e2c12016c3bf00aa2b5c04a8a95005a039407c80d281cb00e475780371ba202440a440d386ca2ba2016c031005a00e40694095877e00e407b88f5012a034e75780d315962ba2069ca470a8214fc0dd82eb156205d4562405581a6015454a80f70ff103667578a46812f151c58b405581a6025c574803901b2320452380e5161a101459981a1036e29f402a8ab081cb034c01c815501ca2c420c8c48314f90396243804b08f50366069809715d2039458680d90a0a084458b40e581f61fe204bc1bd012d036606980e508a203640c881938046123a0c8ca4701a6008c5008027075e2c141b78f7512122ac40bb875d0ea633d445582191459036624380d301ca291c22887c10f721d8c3d180d9004e0ebc0c840d9948e05542a1854101b20e4400f8191960a05dc1b78f451561039607a87f881b32c3447b8a9481a7039454a8b0901b22c3428683b50102034c57480231efa008c50087170356069c55886c1158903665848039140203ec1e081bf17c63704516808f1426064426180d88323150c228846708d62c545828cbf0e62436202ac05502ed05d613a8cf681cb024c07b83c31c6d034e01c8a01037a192201cc02301ca2c340698ac5007203e40c98b0102ea06840d28ad71b821fe40498089011e2c2454a8a2d142614343c5417583262c0401c80f901a62b140728b0d053a008c2a285430a8206443b6871b0eca1e3c0ba81b903622b5c04b8b09076a3ddc38a8a1300de01dc5f28a2d21a22c1204bc3bf012e2cd20d8c03902ea06e414e85450a82034c56281910e36064c58082af15fa03945868023223e2c241df88f506ba2a520bac29d0a8a15040698ac503221d9c3ae8193160200e407c80e5161a14fc558817503620ed458487f903822b5c60281e1142506c614e85450a82034c562819100721d940c98b0101f2008c38a806f1595064e0728b0d0766034c562829d0a8a15040c1879f0eca064a01cc0d3158a0394586829d0a8a)) (q (ReplayFast.packedGroup 6 0x3fe45d680ed17c2002c0008359014631f431c82b3034a310a005cfdb1dfe3fe45d68b1b053a02bc0108cab004a32c410e8c430016008c34a863a80170ed407683df1eee063464d87a3001642dc8888c9c814708f411d85b281371c7c7ed8097001e47ac1f28025004232ac65283b50a6614147fc8bad01da2f84751822100460004041813d0c721c4c5bd823b030d025e0108cab004a32c424b8ca50a0e221a010c02101271494657402d99360dac86140218042269458d84c28043008404b8b7b011e00b4230846b193a2dec0238bad110e0eb458d80930d2e18ea049cc7d012603ac5c890ad1725025e8148ca4808f2c6c0a3402d81ee035c38f8be101ee00946588b1b001e02bc0518bad00423aac15b802d23d62d741aa81e2805b2dec00b8b93005a42a41f283ed0d7100b65bd8b9300e20054396872b005a267c63e90491e36076c0c08a84805b0b4407580230e2e0ea42504025804a00b428d84671f8a3294023802116f5008e63e81a7035a06ac0498c4318c230cc0118c9a808f0f7c5e88c9a805b0094016804716f601f4652851d092d00b60168b7b008f025c012402d81ba31f465580f3004a03dc0238c9d08ee00b48708ff9002e026c5d68f11194a0f7c64d80930e3102c67fc80b11d5d011e06e8c7d195603cc1d780d31b7e1ce40238be11e862eb47fc84510191034e06e8c7d004a03dc0d6809318c2023c3fc8ca4819332ac1d78c7d01e63bb205fc09716f5022632d80cd13fe076c39687691e4230cc2ac8fe4808f011c012cc11017e00940448e2501923a8c64b80f901b1032663e8c11004a14140448e2506ca11ec6304089a12602240b9907b001e032463e8c1116360524797911d08060d943ba8c6081932c6c34b847881131a7c6088089193a03f45d680e921262f845c980fb017e034c63e8de5192e035c6148017057e310c86181a719363f141d58ca513961c22044c0fb004a141405f8bae804b02fc6088089193a03246f18be102ee05d45c98a9b01d22eb40128c8082ef304405f80c91bc62f840448c9d195603c437084071e5e13ba064c089193a05dc655802d1822034c0644177982231f40778089193a02fc8498be10dc205d61dd9071002e41ea072c365000102260ba8c7d01ca424c5f080fd175a304407480fb01a63fd40ac8b4b0ea2249c7e28ca5079206ec846803706ca2e4c0448c6082eb1a7c07240fd817e3fe2072c0bf1ff232ac1d78c11017e034c5d680c91bc615ec5f040c9819232aa049cc7d0356024a064cc1118fa0d9463080f11bea31f40d38c430436249205fcc1101a6114423384771956327407883af01922eb406e8c7d01ca400424587bb05b202fa049c093186503962828e2508f6081a06fc131195d037658d829481b30d743fc8c6081a7020403c8073194a2dec8168b92819303d4051847116360354058c4d31acd00b61da802d1e223292056c3b3075e00b42848c9b193a32c473c83f7097215b421a40ab885a14da020cca9015616742ec8f2f07fa24bc64d80411822025e09e8cae808302ac7978097000201046a08c33035232a42ea808507fa32c44628c9d00020d9463e80ad110e0fec2848caa815b000403f8505084e106406f80e301d234fc5e68bad090216f2055cca903922c6c1ff409799522c6c04b40a59636020403f8073194a31845c98ca9012f07bc0ff83fe812b3cdc5e68c1118fa03bc16980c8812731f458d81a7035a310c3608c60812332945bd810301262b2c047c3df1935017e09c8cae80ab42a45c9405197c2011e0938cae807307e42ab9290805b0ebc1d98c9d06de326a011c09b1ffa06dc58d80931caa32ac1d9802d175a008c63e8103044e327401c84f9179a116421b8eee80730ad42b3402d9caa32ac04980fd0146029484f87f9179a2f8464e8ca5043a11645ca8b9280470b44007801719223fbc0fb8023194a11ec014c529195d008e1ef8b7a803f30fc885400d836e262a003c00d00522c34011802d14c600e4523809d003e2c042828b1f0e8e42dc00383af160900360168a630072291c04e8029161a008c58f8741003e2c042a0800d07ca017c04a400d8a8615140168a630072291c04e8707003e2c0400683bf22a2284c01d860a807300a4006801f160200b45318b0d00462c448828b05075e014409c878f152a1d1c622803880471144006801f160200b4531845708b22c5402b8b04801b2c240488a950102007c580802d14c6008c2a1800d162a142c0ac87510f4602c404a400d80aa2c34006851116210036023800d01222a5402a8b0d16122c4458b812d0966291c0478afd0d3a17aa047c02d14c61b7c4f484fd080e11440478b04808f0034584802d14c628b40568a47013a02ac01d8a1302622c42006cb09005a298c53e80a1001a28b401f80aa801b29f4006803d1426025c4f18091152a2c440a18047148d025e0488a95005a298c0508b0901020154586801f1602008c3a98741206a124c2288035162a41b458b8b050d3a0eb457482d70e2500360488a95005a298c05085450a861c1c00687530e821d3c2498091152a00b453180a11612008c2ca86270b2e00d4086810f1ba61e342524091803e2c0402a8b0d07822c240168a63004615142a18105012229f405085ed142601f401e8707012e28b4043803703421c4c1d68094812f00b453180a10155) (ReplayFast.packedGroup 6 0x32ac0058bcd08b2008a012c0130a0a432c5bd80250772440a012cca5216e023a009c0130047002c5e6800f1e7a2eb2009c0051956002c5e6800f175a0274070845112ca116464e80bb0e72008c845906900263292011c00b179a003c5d6809d01c202ec39e879d000a32ac0138490800b002c5e6800f175a0384002850500523044016802302b21d443a9873f13c6414479b82d50049008e0028029182200b4282800b179a003c5d680e1218a00d40118ca4806b00140148c11005a14140058bcd001e2eb407083ad193a05643a8873f1342414422880348053024c00240258d3e31f200bc28116f500161e48004801b04f40484005802e32940058bcd001e2eb404e80e1000a35bc22880cb0e8a1a7c91a826f00162f340078bad01c231f45a5800d0002020c0d690d50456326a002ccaf004a2f8400b8ca51822002c5e6800f175a02740988b7b005212cc34f8de5040e325c1108b93000a13ec1f290a90e5a1cdc3a18094800b002c5e6800f175a0274070845108c6032c64e8745075a0012014c017194a32c42858886804b003c08581491822003c5d68017194a02040058bcd013a03840128451019623ac3a2850b0e5e32c42318c9d211a2bac5c981a1010a2622012c00f175a002c5e68189004a3bec103826f113e2d2a012c00b179a304463e835b0049005e0058bcd001e2eb407083c5002e2f840148155029240741f28041172601cc7898a8704661cb4228873710be0b4c0c48c7c805340a46084017802e11440058bcd001e2eb404e80e101961d143d4872f00520f1420b8b1b0076037c5bd89ff1726445c4ae868f1f7232741f283f5046232bc64d8935099a2d7c2e881190cfe416437d8c9680770f1480f843507f62dec1f280548053005c228800b179a003c5d6809d01c243bc527813100ca0fec5bd83e5172634240654017995e049c60883c5031231f41b2847b0001003e02f800e8027015c64d400f8026002c5e68c11001e2f8400b8505005a41dc14e84bf195d005e60880130052003c5f08caf02862dec4438cab1c4a02b40058bcd163600ec2288459193a0e941fb83b90cde0e7c00b837704fe31f41b2900918c100ee01e807900162f340718c451e661d043a284a3133e36fc82581db047213346308a4f1b9d00a600980290a2232ba014c10100162f346088029195e04b40a18be116f61d7c2288aff0bfe326c1ef8ca4805332bc0808f711822002c5e6812d17c20284009810100ba327424384cf01c6114462287410e8a050c4cf871d0f522dec01e904b1e6604342e784a3038a133468f91b9193608c415d83df079e1f5a009cc1100162f3465880130a0a142c2848ca5195e32ac1e2812d020212845f084511e322e4c04583fb149e0302010c9890ce22cac242864d088e05e47134013982200b40058bcd004241dc0094021804200a42288cb100162f3422d8c9d006b0a740058bcd0d3e34e41c0402980162f34608802d11d6004a012c2a3192e033c6214021801625946558c1100162f3407184f3188a004e5f0800f825a32ba005c0210016320401d80288017011c5d6800b182200ec65580f1006a004c0078b9319ea1c146ae400f804a002c01a803b001e00ec00580250116014429b842d08560104728814880a300d44434047801600fe0168c10807700d401d849d110d00ee34f800b182231f4077836518c203ec0058c11004a32c43fc8be302ca32945c98b7b00762fda01ac021001630440128cb10a1614246528caf195603ec2ff40299d9e359a010c0251962002c608802919561424010402d80f202945bd4029963611840058c11004a32c4010850b194a00a463e80fb001630443fc80e480531a5c31d81328043221c0058c1100522eb40748025004214ec2358c9d194a1144009800b1822009465880350ea21e8c86d802d216100a601080250016011c29d40218a0a11440058c11004a00840118cab10f214dc21680f10cfe034421888d91f6e06848d18c9a8047148465740138026002c608803f004200a422880230a0a009465588790a6e10b433f84311f6e326c1d988f68027004c01f802900460f940128cb108d6148464e83ed17263cbc2108150807f00a4011800b004a32c4652853b07ce11ac64e402980460f940058025196200fc8af8029002e329485283e7193900fe43c8537085a131c16586791b7900a6009800b00464224290814c8047008c00983e5001630440128cb1110e142c2848ca519560f1480e90890291008e0058c11004a32c40118cab0a12221a011c3e5004a32c42358c9d07ce0fb4652868f1725008603c807316f601045c94013801630440128cb11636004c28481471955004e58d8ff907ca00946588021194a004c5c983ed193a11cc058401381ea002c608808b1e5e10840368b7b029e004c03c9067110e326c290842d195623642b980f1034243c420c8c9c80433fe400580251962105c1f38c9d08d6003e29d88868017017c010800f004a002c0288cab175a114465283b51962141c04f89f0801f00a424b400b812e00a404b802119563fe45d680ed1dfe0a747ed80af0e3e2f840128cb11636329429983b500162e4c01f807707d6018c3968717027a008c5bd863b05660224621400b804a026c64b8097004214cc652813d16f601f404b8eff0e3e3f6c00791eb07ca008465583b50a0a)))) (q (q (q (ReplayFast.packedGroup 6 0x17bc0e985e71cbe04a408a812d00aa152c234804f0fba0084045842f045e24ac0b18b83173a077c066405586f21ed2028c1bd0edd01368a1801103a247cc0cb85ab1b4a05fc8f0404184ca47e2017cdc906a1008e34f804c803f073402a830d227e098c00f81032025007e02091350bb216ec7af85a900aa3dfc0e6830d04d6007c02d801b027a085c1318ea5227e18fc32581d900460cfc046802f00a211fc7d8837b071201640ad86f71302017c44881f51e1e206438588bd03d21ada02fc05f064e22442f08953087a138a02ccd850e01014629791bc805f00bc6464041839a01541868263227e007c03b804100ca015489f81cd061a098c00f8f7f04d6016c00d813d1d4a04d43258051006204140ad8f4f0af2156c1c3837b00b20f440f64051839a0154186801f0c7e192c046815f00a201ea032c055227e0734186826300ee007c1028f7f04d6016c00d813d00460234359837503e617bc03286dd117e056c84f4077820639ca032c1cd00aa0c3400f804180820a6202ac123003d008e011801e808306ec109403597b631241518c8a8047048c781401f803e04640ec401f803e36140e691f1004616b4101806500aa01e4020852f2052104401a8087209a276a020c01f00aa0edc00f807900aa0734104802323e2361403280410a7242540dc80348083073400f8079093e01542d68203004647c46c2806523b601042088077209a01a401b407980aa073401191f11b0a007c03285ad04061c0403c83f080ab07341048fc7004647c46c2801f00ca16b4101805503c6133403c814f067609e203cd029215a104202ac49500be46e403c80550a5e40a416440558d320154103904d212901e629280c680cb01944958495059501de29288d280db0cdc38040658d3e00d4380852f11a500d600280790001007e6c281cd23e2008c2d682031f8e082400f803504fa0c340328127023201b460b870108222e2a036c0351f8e082413e8065039a0c34093801f0d3614ca032c1cd1f8e082401a827d061a007c8f8802304da046459b898e806b07348f8801f00ca00d41368d8500461c04103406584123fb474681bb030900d601a913f02423a9a01ac1cd1f8e01b401a8d8512420cfc10785bb004605740ad8981109607a46d38846806b07347e391f100ee01b419b801f1b0a008c890810902b6019419b82090376048410483851ac216b41018c3f244a439c2058397006a0c8402f807c806b31e45bb803518b901de036801f039a0a64961853280db007c6c281cd23e2008c7e382090e020a641868121024e1f941c282c8803f36140e691f1004616b41018fc704121acc0dd83c70b0a007c03b8701086a3e3c1ce80a900da09f43bf806f061901b614c806d061901de7e3820903760f1c0e691f10b0a19bc2d68d85003e10b429b807b0c960c3434d808102f63a9c03b80c3022a24a43ee82cb11a502067e3820903760f1c0e691f10b0a19bc00f842d0a6e01ec32582031ac2061425388c502d101f65db8273191501ee0dd86b30a9a0b3200fc3c70376007a017c02f000901e61af8c8e80ef047408d84b5089501ce03680a880e301847578152806b0d7c01a8ca080df12d4266406d82321332032c0c502a1000e0de824b000625246f94063a4e2230202fc307118501666678bd5198601645d9404d8006040c025c15d1f21000e37f8057086610c4171804b00c6181430488790b42000c0a587570856013c026819f0a05013637f85a11f7a017a001c6ff00ae10cc21882e30d2a1814304868910f20b3c21585a1009e167c2a4804d023e02cc001877e809b04642818759060a386c02640638dfe03fc0318057086642ba031c6ff01fe04e46bb8f908007044c08c924f0005017e1ea912106a1017629280c7111d015e29e803f0a750156063853880a315fc2be8c3e808f0d1c12c86671431011633284431cfe201c35e85870b1639ba020c5210a5210b201fc4bf0c3a22442638885007e13ac28b80c70996226c28b85150a2210b406384cb0a2612fc26784431c661f3c3e68ddb103e3bac4af917b24ea21ba01fc6cf0a2e144421684c7009e140a01ec33d064a001201dd1250ad500e6955853d110d00d61ef8c98805b12f449540298bde082a013c31724e900962cf804480471acc212401782c23f22009c34d170d003e10b8826801b13544ac400b8c2a373a002c00d007e003403780051956002c5e6802312ca116464e8013172641bc865800e8027003403880be801f00340078b1b16f6054403e807b0a2e32941f78c60801b002c5e6800f175a027407080bb000a32ac0058bcd0046116464e84510026005c652850719620ed40078bad01c22c6c39c8dbf001a31f405e81a7035a30cc6218c6102c615a40ea803919ca08541c9400d80162f340078bad01c200146558017194a0ed439c8dbf0e661cfc0118459193a11440098caf1c4a003400081a5188629d469c4017804e327401480251726004c282800b179a003c5d6809d005a304487687331376005a016c0130a0a00a40138c9d07724262014c02517260014655800b179a003c5d683e5005200b464e8459190900b6002800b179a003c5d683f712ca3cf2014c013000a32ac0078bad001600a45e64025800a32ac012800b12ca2f340078bad013a038458f8f3f0e8100a62448f3c804b009464e8027800a) (ReplayFast.packedGroup 6 0xec44384db1b5a20743d6921d0d4e0c446ba88271a960772008c03b110e220441c8871118221342f1841d073235d2003c4c9001e293c68985a3000e12ec2228891007607b421a8a4d19a5001e00784c90076344c2d190eb021616ec52781ed1006085c00684cf0a0200441298007243a1b5c40e88190f5a33ec04888290ac620d2048cd751d3a21b2003c881107221c445688c1038a001c81c40118cae1882006c03b110e004400780950a02024c32b862104a61ab419f90590cfe01ec0488311042e13248758a07021600341a188c1110220e42f1841d038a0bdc6ba400d8076221c267887110c221b4413823b083a170c17e866310d615bc0064095867e195c377866d09920802049c3330123024440184c9089e0044007803b0a0218cc82c40918122003c01d84c9089e344c2d190ea8123004425982171006045c048844f20b9024600884b3200e0cfc007803b0cae113c5278d130a024164204859d0b4a10d4310916322b20aa43c4812104e10046048833f001e200c04990590992450c6898011032e07442ce915881270cfc0a240918d5a003c19f86570076051419990590ce601ec44380910686218426d91e10c9611140bf8eb310ca062c1c5886a81230cfc0a2889080f716dc2d583d907ae47cc8c48d91089a0e32007c4c9001d018e39d8d46801f003c4018862801f200c0318091001e01ec7ae40858076221a03dc5d3042e021c41c400f80c6003c10b882280c70244503806307ba2242031c00f1a060c5410b803b1092230403185d7067201ec3cb885c801f00ec0078217100613246818a07012221b44608063113220d43d38782801f1324048800f1122085c04240918dde22ca007c00f1006085c04888d70dde13d47264091900617f40448870801f1324681803b001e221c2e1823b1006219426c866508460bf2007c803001d023e75091e7023212c46c7400d8666023c44483110076178432b800d012207146b68711067220ea048c84f0f260ce441e400d8476170c1ee86010c061fcc3f786650f4233bc43285c924de36bc26d800c811f0ccc444823b0b860d0c19c883d0c021f442e4400d8d9e023c4ad89030c660032047c5a7005902362a0862c81131bbc0ed826f0111022e04585791111022e37781db04de2234044c23b000217e43fe8ce11cba0a32041d133103901ee1a3911b19fa1f6202bc443122d00ee041846d0076010c2658a07111900ee26586fd12fa167404186570cda0804503846d154a0a9c92292410d5a015c14983c70872398c03d82ad00760ddc2b54087911a218c042c3dd1055020e04184a305f20214265886302fa12543ff92430106128c35a85b90dfa25f48cb85db09d620ac2e38872810b1ffc921808309461ad42dc82f9079a1bf404284cf007e25f450385db010e02241a183dd038a26e448e90cf213902264b4925512c1021e471925511b5021604184a30ffe490c35a85b90dfa132c9408cde810722144ba8083010e147404240878dfa2da40928590810b1bf42628085024a43ba042d2430dfa1314042813b010e1b142d184c106e60b22043c63501161302041c083098a1bf4044808d0296023c02b86fd098a2da42678d591006490c10b8087105a223433285e10da2127424f8a03103605942d18001098208ec22088330d56209a047c4c5232202240a583c71f9d023637e84c5184a490c26286fd011e490c2628083042e021c4018089011a139c04884cf082e264c37e800105720d7420d4091899e042c048832d02a60c4443682572436250a048c6fd011f015c8dc90ef025e0b22046c6fd098a14dc24f86fd098a14e429b9143042e18a4921808f084202340e88e3d0c963ecc0b5408f8dfa13148a188032486085c0488351011d02460e88629228e065c2918e13146216ac75b408f898a1bf429c8a030ff23ffa046c1951b0d022637e808916d204ac2c840898dfa131431486ad09ce022485e80c50c5e195c053408ba2de0b22044c1010919021e40186fd098a18a441e86fd098a18a410b8a0710460f7442440858d9248543654083842e1bf426286291006490c3f040819b42211a03ec6f7112101ee33982aa80f30c8c3c04077866a0012038c071054101864f3804f098e13946818d5900c241cc7e58dd080e70b44188836106a501962fc8d7280bf0d4c5fe835706ba313202ec321107d00e601688a2806718cc15b40258bf60092001c00303f60084001825d08ea0c347ef80570232133401c400384ba3a4c8da800300660464096825d00a200841258df30a3100ce06182610065000e12e91bb04ba3a4c6ab8fdf0042000c02b805d1e0200e2019c671049600ca02ec02100be000e001825d1a8e45cc32d86b3020e0e8c0d189d8800709746a38fdf00420194039800300ba14e2001c03f000501ce12e80651a5604540398b7302a501ce12e8d471fbe196c359868b00de0e32032c02100ae12dc02fc8b100ae221a02dce110b5d01660908d290372351a010c02100ab0ba40618ea68043160c12e865b0d6600843388e291d7218841c684470d6604543da8f91085e0f6a010c05521fe2364527802104ba3e840398e9280ab236412e865b0d66016401b842900a9016612e865b0d6610bc02ac4fb095e0e34336850080430974010869f1a8d00863438101078a097432d86b3071a029c0a387f92386)) (q (ReplayFast.packedGroup 6 0xc4489686b30aba00dc2ea8109039a04c4478830300a200a402d870d110d01462d88d8d0e7614aa01bc1cd0baa042435984ff0b62191401440358036004406e80d501be00d44d984ff0aaa0fcc4af40358622037c06a80dd0022006c01a8051039a00dc19080590022037404886e3110d01664c4809103ca337a028c24d0382081a01bc24f1bf500d601a801f848e007a01ac5d5039a1e144d984ff0ce2155470184010492295c50b8c18803701748e180d48023035405f831101aa017402a825d0a0a0c84070913f0022006c01a815d024e04840918d2900b2276c01b90e9177201c43ef8cdb07522f740738f37013a1cf44eb879d1982123c6b180ac806b006c06a805d04ba03840088e8d062203740718055018e30940288363000209141218073043617a433084270fba140a00dc05d01aa097418880dd01c60cdc070806300a20394359865b00aa43a42fa825d00223a3408482450446086c4ed86610fba006c34d83288037198400d81eb16e601b46d483750596140c053803510a9018e12e80111d1a44fc08480550d66022c0908d290446018c0bd87df0a590386191882a80a30c44173805101c1039607283630d3630f2072cbf506c21a6c62940e38dfe000c6ab81d3074e397a070cc3d06c245da06ec0dd00b9037e190860681bb179c06a40d985be11ba019c6b105be00ca06bd0b30185035618b886281a71aec35e86191d0100fe01f809a808b137c02240d1885600f2058ccff101e203440387730eee346405890c6819f284472240cb9b3a206418d8f171bae33e2064c6f705dd031627a8cdd24d5030e5ab80788147364c385840e80f30a0c0518091111a214c04a8283110e1bb426781ed10e6178c35285bf00f220ac8ee886306820c5c954861b03ba203a051c853111a0a0c0618283086a028c1a088628187221c0618e8d065e07b421a80a31942321c1ab89791a46306a061c09510e610742f18079105503063fe80c10d362eaa060cef30ffa43a41a58263024a3bac67186af0182030c78e825081873bcc35787fd19c604441a582631dc217e47048ce10d1a14c2060c69108f102fe33686f70f3102f608b8445228612ec0cb81d10b56456205dd0651afe3a3a059c3e5101e376439a84511b5e21ac2a887291002154c1188f7b1e4102c60e285cd0642079c11f40af84aa4682056c6d30a3e029e0538bd912de2f6a053c0a719b2116c66340a792de3322052c087012d028e0f68cb280df01bc2a6406d850e488a003c00700d901be003806e8143001c785409b800e3c0204bc0070e010256003888e8127001c19e4091800e1332046c0070bb9022e00381cd003e1b7c28f8701045247c2044c25b1dae3fe48c0408785c2021c19a8ed6810f021c1478527010e0a3c16f8f71010e0a3c42286f50baa02a430881351d95021e17083351d7d0216132919a810719dc37b84ed0dd101ce29b8ddd0a71017e37b914a807b104c6cf839d09d608b201dc0070079007600388a71152219c023885680230454730400f857e0352006c2af01f217d2003c007042e20aa003c00711220034441803b0039001e0078085000e221426a801100be001c442834300e6376c4108ed480e70d0c18a81c5000e2214946862b1441017e00382f912d224142b8857910d6259c0418dca80230ce4527800705f2085c043400f810a17840038885079a108c0078276801b003402f8073011222445358b57067e00440b78862802301cc5358571010a0034008805f0112195410b88e10116233a044c217011215e4419408b84ae0232044c08b0af2273a039c05f04de0214006800700e6159410b8011079a1f543f687cb13a61dcc3d7821708463f341f085930bbe0df42b788f90cba0c7c0b6407380be0214008821700e6153c045856f11c61fb44708423087e1f2a039c0850022017c22186a900e602243f687cb0f921cd433586ef042e17243fe88cc81130214008805f0fda1aa403984430f9219ac377821701121efa039c217011620ca02fc085001a004441f87ed0f9e376c00382f900be121c10b8863105622443778ecf11aa214a02fc0110fda1f143e98011042e001c17c87ed0f961f3c3b98ddb00be24844b688e506720c540e28dd3149e253c4e9816d1d99017e32b84d10a1e108c41f833913922232007c7ad1ae90036042800d002215e42b783f908761fb2006c00f010a136410b8007001a29ac039805f012224b42218e330f9a207c93b91bf1201024633284d9042e001c929842310320bf46c9823b0fda231a039c66509b2001c048927e801b021433284d900e6024c92986d51b960032049c007012320646c987ed110901ce042866509b20d0c36a88191b2638d4008405f857224dc4644011800e2212007c0850cca13643538217000e003c189825706861e1c36a881919f64a6c419894508862212007c085000e0be4003888509b2110c1e68e3324aa1f3473786d90bca003643585710f4d00261a9805f00e60d6c1b28c58800f001c377865f000e1bbc01d8887001a003c72384351006085c26480091cd620d4436884902de22d2003c007067213244018217001a003c50380110122218443f83dd1051024601d8887001e003410b8803000e0ce4008831109b636b440c8cfb012610740484093906a21b442482571f4d0246006800f042e200c00383390022) (ReplayFast.packedGroup 6 0x33fc0588257051205c4407880702161eb468c90c7067e009c11d831d10e642cc0628883110a22243fd856f0cd2222a021c09500020154141833f0dee076c1768095000608ec3fe803b0f66020c32d879500860d9c1688fd680ab025402586a31121012e0008094808f0254004807c804b07243588047004a016402a80191e5e3b9c03d8ef100c100fe6c88046802f017c14186f7154a141401f800b09ba13a425f8885012a002c26e84cf05a2010c7eb86590c9e484400b803b101e201c0ed873500960b6c16988590aa609d45dc8137028204ac9448b850e422fa2025c7c500ae37e4439403f807e00f4267804b012a07a40018e43122e0b4c4a5404b8cda012c442400b8bfa002a007c5fd001d0006000888c80d3021c44640658bfa02aa010c0211119001e2fe800680c7117c4464061a3f6223202ec19f1119016e2fe833680b3379c44640558c1e2232028c4651119012e932888c809316bc44640478aba223201fd0ff111900f62bc888c806b17f404b402b8ae22232013c6f5111900962f7888c803317544464015848e2232009c5fd1122002e1a68027065e17e41a680c1007a00545e3888d002a08dc01a8b53069a009c18880bf0016030400980190b4602e427d81d30bf200ac11a40198d66192c62780bf017213ec0e985f9069a19043228d8d046a066444380951362177c44b8faf1145004e01a80bf017213ec00a8ce116a6030406d866d0d66153472e8bc700260234320802507a2362c34040138cda1acc77e856f0025005600a811901820d342fc8af3008e47740eb808d0ade232a00ac0b9069a02fc01f834d004e0cbc05c804b0bf22bcc0e980c10cda1acc7628645011a15bc32c88cb003200541348300807f13ec06090b30bf201e2015c21d1a72444a013cd57005645c40138283018225e44838b890d3a221c69188d1122a0a0c04d40278182009c141866d111a42144c38853110e02542678049100e1f1401f8ea922e2042c6e6884305a6108c63b403f911a214c336908509ee0c2414f85f700860a0c4438051105608ec5d28ddf1b9e0c2c01f88d080a33fb446585751336090c0348ec8803b0d3c00e404f865e023a025c34d00c901260018a0e808f105405c40418c6e1be201ed0b300f100d6336834d0bf2261c01a403185c20222007c4f7001d00ae00180948003000c37f80050002008e09f80c680031bfc0118001007a00c4015815b1be610ac835403d8dfe008c00085790b02160c3fc89991f620b22000c6ff191a00041b28c2502b6012a01bc0091125005e0018004801f141400b839d1b3e0584697844908fa003c0508ea5066100d60608078804f17e4061401d8ffa06743b582c48013002400e8061004e00dc4424027804e002400e888b10a63eb402788190e16000c48740278012000c068803d082e243c40787ad0706223200ec035003a0104004401d805a218c001801d1b4220643858ee8803b098c35985e50a820f94013801d0cfe000c353833f1dd20f342e588070fd21f140e1830f021612ac2208efc806b000c01a801c805b17944b840279112009c1a180031346011a013c027005a2182023c00910e6010618c888a806f000c01ac29110e500b600e80090092013c90e826300063b7c4448b5b0b8a19444078e7d1fba1eb419f84e11dc221fc43e8fc11055009e4448009053a000c5ad8651004e02cc027886c804f002418c800316b6201c6778263004e0cfc770804f1ad60cac0fe40279dbe00246d08d79009e22ea00ec88500121114358801d004e133c8a284c70d863564085886305ea2222013c009110a131c6ac810b041a218a00ec00923322212004c01d0012221200fcdcb05c9002644380090036201c3e2801f09aa467468a401f910e007400d880719de002400f802709aa372c014d2770ac1009e1d088571fce229200fc01b100e33bc0138571003d009e00d880719de13546e592770ae2216a00fc8a31f5a215a00ec00923ae221c004801b100e33bc176801d1a02214c1a28fe724ee3eb491582ff09ad007608c80088037000c7744009910e000c0048819003e218c0d988850c66011c4294009910e000c3678009003600740168daf01a6201c68c802710ce0a44430401d8d9e416476a801c8013221c00186cf0d621114014833f20b20d0c33f8633003e1fc401a886109e20f4c68085fb006e157401d80930d36044c02084f1088a0d548fa8009001612a201bc09723c2001201ac4db1b9621ac2b88bc110d900a66d0922b1116066c439401f90c620fc1a18d9c8037221400184d5014606cc40c92a68023012444b400d86560012001c05d01aa3b0c008801b0006025c06e800d01221462006c0d506220c8c06e80110036000c04b800d00522d0408a86711be21f7c19f801e805302440908129170a30941ab8363196e000411080cd173d003602a86b30ce60b847718ecd1d9e051c1e48085094246b408a87dc8007003406a8ee524fa0354006825d0036004406e86b30622355c0e98ec302220e9c001801f0baa15741238e8b00a1007e06a801b1d86042c191882511ca004406e83230cce20bc29a87c6801b037c00d801101ba0354188800d006e007a006c0350d32006c00880dd0622003404880a8801b0c4406a80dd0022006c01a80370d6619c412380291d2633c405a897b0c6e00342954029848e))) (q (q (ReplayFast.packedGroup 6 0x560038015001e0254023800910e21ff40414015800e0254001832b008e0012003c0950006001c00b832b002a0012003c01d001e0254001888710c60cac00291c3000e13f40108ec3025a049c3f2869d122900762f38017801e218a00ac05b0001003e00a800f002e0254001804700fa01144414015802a2212007c01d1122005c00e8015001e00ec415809500460024052401d802e0054007803b1056025400186f7110e0094015834f141e203c3d6802d005e228405d88a3003a019a017c56f20ca228a016c6f7110e1abc67185f90846133c0e480950d4a1a041328267005a22842b79185114636a42a081dd10e500b635786790dee221c340842319c6133c2fc834f012a1a9429f80bb03ba228c4398811058a01d4020402b804e005a012c02b002e009437b8873099e009c04a8003110e028c3f88bc08057009427b802b0886220a015c025002e133c04a8003004e283c40387c51c650096671800e802f003c3fe8095002a005c448804b0bc233b433280371122025401d882b002e000c02585e119da198c33283430536133c007829110e6009444b819d0aee15d424d8c3f13b60192012c0090129005e0078015002e2244011c887012a000c1a181b31086194c12b80cb1da6198c01c4017812a000c002803b24c5005604a8017002a3d8c4038d19101e1eb40078025110e131c011819d005600b48c88e2f021600bc0bf402d901621ca015c4c7063213946ac80310179008e0128887098e008c04a8017002a3d8c4038d19001e000c015802d000a340c019402b812a16fc329802b112100ce26384e51ab20134018c10b005f0cfc77a402d808e025400a85bf002e194c03e802b8686327c6d38896804b025400180150046141401a8005007620ac0e480170d62003c176802510e60f4c2fd86db03e2451c0158ce71f0a0e6c0178407200a01ac40b402b812a16fc3298225019d009604a8f63101e1eb45e04023812a005c00a8f63101e1eb400786790ffa0d3c37b8987110e2f044394015801e00ec41580230cf20d3c00a80248047025401f8017007620ac00c80950392157c43988910686136c0654017801e00ec41582ed012a000c00b8023005a018c426905d1dd2201c677802b010100b631980688047012c00bc00f007620ac04a8003141e203c4038d19006200cc2c9858f0bc200b4011833f0fea005a018c0950006283c4038cef001e131c0188455012a16fc1768003109a41746bc86190c4a199473b9183108100c6007803b105602540018633066a008c002833f00fa00c46bc8da1052d00ce04a8003141e201c68c880f0f5a16fc007803b105600cc30d80170c32187c3288fbf05e200b40e183351f4a2222019c0950006283c40787ad0b7e003c01d882b067e0d0c011802d039215046ea884680471ac4319833501b1005e04a8003141e201c68c880f0d62003c01d882b0c36005c08582f30c4a47540168633066a008c16f889d069e11ba016c887012a1a94426834f19c619e44c3802c802f221c04a8003141e203c00786a5002e28cc011884d069e338c062802d899e21cc60981dc8047114404a8003001e00ec011882a802f221c007803b1056025400180170c66008e19a800500660a140524017812a21048ef8d01109a0b04439400f812a000c016800f10a60d0412c805f0d7639d4406880702161ddc00b84a30192221c41f80031a32374c0e391e90f2a0d040ab80af013e059a00bc095000600b435d88070f8a017c4298341001e0bb40218887002e020c37b80050046323455280011c9a3f4c439867500b2133c5ee8cdb108621042298df8808702540018853005a1aec4038d191ba6071c2cc858d04b20d0473a805f23d21fc43ca800f007620ac030858900a62104021805080a7214c04a803b005a003c1a091e90f2a096473a80030d76201c68c8dd30b1a16640e380610a0a20343bb880f0f5e0b4c6888157015e3c7c1b381550352014c036919e80a702dc08580530122052a036c07f0846107c1204061812a000c35d880d0eee203c3d7884305a634440ab80af1e3e0d9c03f809f03523cc4087874d0e2e107c1f1405f90a60254016800323b2224202ec00910a90146028805c80b302542df8003005a095c73b8f6310261c3c4068777001e141400b836906ce09ec03f857a807f0004443400f90a600b401d882b05da025400191d9068200fc0078351066a0014649807d0121003e04a8003007620ac19a800500b2221c016803f0d5e47a43f885f906e2221444485891106035c0138bc110e6003c05d888a80b30254001803b10561bdc03b403f812a00b400191d9007620ac19a800500fa221c01f809500060cd400291e90fe209641a08e750216009c34d825f1e1226ac5e0887309ea073c40b403f812a00b400191d9007620ac19a800500fa1ac401a869b04be3c2401f40438b26163404a880b019e21cc5528886805b02543288043012a2224448856f005a222a021c057012a194401d882b0d5e010c44440578fc60252021c5f906e100ee01d8095008601560048890808700ec0218887012a2244441834309b223a201dc03b00aa016402b885280b302541a0825905f5015e33686af04b60b841a78ce301320b1c1e5888b031611744414055812a018c01e8853145e222201dc83f03b60bb404a8043110e00ec0e285cd0ca6) (ReplayFast.packedGroup 3 0x33bc00a84cf03c60d2480d401d800a015a008c00500ae02540018007110e17842df92971472201c677914f00b9001e2f08017012a0014001800900ae4a5c7ec8011100e20ac677914f2242001a00acdcb24a20032008c095002e17847ec91a51055001e42a920910ad001600b85e7110a0254001832b000a0044003807d008e16fc35e85e1100e33bc554914f21d22152008c0950002001a006c01110a9001e04a8003000e002c01a800c800f470c1958021012a000c00288870bce097435980070cb60054468801d195a32842858c0c803b0e8c27e40158656097474981210d361f92003c015002e001c338806f2359)) (q (ReplayFast.packedGroup 2 0x13c0244003812a006c4038cef0006072c4418a3909b21794014400b812a002c02a4009802202540038001110e006c4038cef0016001402b800f0012078c93b8dcb001a005c679801e801b003443240119122002e0078863000e009c5a94007802e004c00b800b012a000c0038011053a002400e9297100e) (ReplayFast.packedGroup 0 0xb8011001600240028057000e02540008887001a00f4001400d8032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27901 : (runProg 6 (evenMask 217) (s27901,get4 s27901 0) p27901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h64 h78 h79 h87 h96 h102 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u2 := (R (R (R (R Z4081 u15 15) u42 42) u79 79) u106 106)
  have u66 := (R (R (R (R Z4082 u15 15) u42 42) u79 79) u106 106)
  have u3 := (R (R (R (R Z4083 u15 15) u42 42) u79 79) u106 106)
  have u67 := (R (R (R (R Z4084 u15 15) u42 42) u79 79) u106 106)
  have u38 := (R (R (R (R (R Z4992 u15 15) u42 42) u79 79) u102 102) u106 106)
  have good : Claims4 f s27901 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1119,Z5914,Z1119,Z1119⟩,⟨Z2014,(R Z7440 u46 46),Z2014,Z2014⟩,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u4 Z352 4),(R (R Z5011 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1319,Z6258,Z1319,Z1319⟩,⟨Z2239,(R Z7701 u46 46),Z2239,Z2239⟩,(R u124 (R u116 Z3083 116) 124)⟩,⟨⟨(R u68 Z587 68),Z5323,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1481,Z6537,Z1481,Z1481⟩,(R Z2452 u79 79),(R Z3314 u96 96)⟩,⟨⟨(R Z911 u66 66),Z5564,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),(R Z6877 u64 64),(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,(R u124 (R u116 Z2709 116) 124),Z3587⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3886,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1163 87),Z6018,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u38 Z2042 38),(R Z7482 u64 64),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5030 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,Z6330,Z1347,Z1347⟩,⟨(R Z2290 u106 106),(R Z7755 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u78 Z679 78),(R (R Z5381 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1513 32),Z6582,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2491,Z3373⟩,⟨⟨Z970,Z5724,Z970,Z970⟩,⟨(R Z1814 u67 67),(R Z7035 u64 64),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u117 Z2739 117),Z3641⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4943 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1205 u23 23),Z6114,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2083,Z7588,Z2083,Z2083⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z472 78),(R (R Z5053 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1386,(R Z6400 u64 64),Z1386,Z1386⟩,⟨Z2346,(R (R Z7814 u46 46) u64 64),Z2346,Z2346⟩,Z3200⟩,⟨⟨(R u78 Z695 78),Z5423,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1554 32),(R Z6652 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3424⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5763 u42 42) u106 106),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u68 Z1859 68),Z7221,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 (R u38 Z2756 38) 53),Z3730⟩⟩,⟨⟨⟨(R (R (R Z302 u3 3) u15 15) u23 23),(R (R Z4968 u15 15) u79 79),(R (R (R Z302 u3 3) u15 15) u23 23),(R (R (R Z302 u3 3) u15 15) u23 23)⟩,⟨(R u121 Z1271 121),Z6190,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,(R Z7651 u64 64),Z2219,Z2219⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z5152 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1424 124),Z6474,(R u124 Z1424 124),(R u124 Z1424 124)⟩,Z2415,Z3256⟩,⟨⟨(R u1 Z814 1),(R (R Z5542 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1618 32),(R Z6747 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R Z2635 u52 52),Z3493⟩,⟨⟨Z1088,Z5800,Z1088,Z1088⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z7361 u64 64),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,(R u53 Z2808 53),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1123,Z5970,Z1123,Z1123⟩,⟨Z2023,Z7447,Z2023,Z2023⟩,(R u116 Z2897 116)⟩,⟨⟨(R u68 Z366 68),(R (R (R (R Z5015 u15 15) u42 42) u79 79) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R Z6278 u46 46),Z1326,Z1326⟩,⟨Z2247,(R Z7722 u64 64),Z2247,Z2247⟩,(R u124 (R u116 Z3087 116) 124)⟩,⟨⟨Z595,Z5332,Z595,Z595⟩,⟨Z1496,Z6545,Z1496,Z1496⟩,Z2461,Z3323⟩,⟨⟨(R Z916 u66 66),Z5571,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1765,Z6934,Z1765,Z1765⟩,(R u53 Z2722 53),Z3594⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z4910 u15 15) u79 79),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u87 Z1172 87),Z6042,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2062,Z7509,Z2062,Z2062⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5035 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z6348 u64 64),Z1369,Z1369⟩,⟨(R Z2319 u46 46),Z7760,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z683 78),Z5389,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1531,Z6602,Z1531,Z1531⟩,Z2495,Z3382⟩,⟨⟨(R u4 Z982 4),Z5736,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z7122,Z1818,Z1818⟩,(R u117 Z2743 117),Z3647⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4948 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1215 87),Z6130,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u121 Z2125 121),(R Z7627 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5084,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1390,Z6414,Z1390,Z1390⟩,⟨(R u78 Z2384 78),(R Z7827 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3207⟩,⟨⟨(R u78 Z699 78),Z5462,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u87 Z1590 87),(R Z6670 u64 64),(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u121 (R u117 Z2544 117) 121),Z3441⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5773 u42 42) u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z7242,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u53 Z2760 53),Z3737⟩⟩,⟨⟨⟨(R u87 Z317 87),(R (R Z4972 u15 15) u79 79),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u121 Z1279 121),Z6206,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,(R Z7672 u64 64),Z2223,Z2223⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z557 4),Z5158,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1436 124),Z6493,(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2430,Z3260⟩,⟨⟨(R u65 Z854 65),(R (R Z5547 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6803,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u116 Z2649 116),Z3501⟩,⟨⟨Z1100,Z5816,Z1100,Z1100⟩,⟨Z1984,(R (R Z7394 u46 46) u64 64),Z1984,Z1984⟩,(R u53 Z2820 53),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,Z5986,Z1127,Z1127⟩,⟨Z2027,(R Z7452 u64 64),Z2027,Z2027⟩,(R u116 Z2903 116)⟩,⟨⟨(R u68 Z373 68),(R (R (R (R Z5020 u15 15) u42 42) u79 79) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,Z6302,Z1335,Z1335⟩,⟨(R (R Z2268 u42 42) u60 60),Z7735,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u78 Z631 78),(R (R Z5363 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1500,(R Z6553 u46 46),Z1500,Z1500⟩,Z2481,Z3341⟩,⟨⟨(R Z941 u3 3),Z5583,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1789 u3 3),(R Z6991 u64 64),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u53 Z2728 53),Z3613⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4914 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1179 87),Z6070,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2073,Z7528,Z2073,Z2073⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5040 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,Z6361,Z1374,Z1374⟩,⟨Z2323,(R Z7767 u64 64),Z2323,Z2323⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z687 78),Z5399,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1535,Z6618,Z1535,Z1535⟩,Z2500,Z3390⟩,⟨⟨(R u68 Z1002 68),Z5746,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),(R Z7157 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2748 117),Z3684⟩⟩,⟨⟨⟨Z225,(R (R Z4955 u15 15) u79 79),Z225,Z225⟩,⟨(R Z1234 u96 96),Z6150,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2189,Z7637,Z2189,Z2189⟩,(R u57 Z2951 57)⟩,⟨⟨Z529,Z5106,Z529,Z529⟩,⟨Z1394,Z6430,Z1394,Z1394⟩,⟨Z2402,(R Z7836 u64 64),Z2402,Z2402⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z703 78),Z5474,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6686 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R Z2581 u52 52),Z3469⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5782 u42 42) u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1909 117),(R Z7271 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2780 117),Z3756⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z4978 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,Z6222,Z1299,Z1299⟩,⟨Z2228,(R (R Z7684 u46 46) u64 64),Z2228,Z2228⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z564 4),Z5171,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1469,Z6506,Z1469,Z1469⟩,Z2438,Z3292⟩,⟨⟨Z882,Z5552,Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z6828 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u124 (R u116 Z2697 116) 124),Z3530⟩,⟨⟨Z1107,Z5837,Z1107,Z1107⟩,⟨Z2004,Z7425,Z2004,Z2004⟩,(R u117 Z2843 117),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1158 87),Z6002,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u38 Z2032 38),(R Z7464 u46 46),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u57 Z2914 57)⟩,⟨⟨Z384,(R (R Z5025 u15 15) u79 79),Z384,Z384⟩,⟨Z1339,Z6314,Z1339,Z1339⟩,⟨(R u124 Z2276 124),(R Z7744 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R u78 Z635 78),(R (R Z5375 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1505,(R Z6566 u64 64),Z1505,Z1505⟩,Z2485,Z3355⟩,⟨⟨(R u87 Z956 87),(R (R Z5716 u42 42) u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1802,Z7024,Z1802,Z1802⟩,(R u53 Z2735 53),Z3620⟩⟩,⟨⟨⟨Z175,(R (R Z4920 u15 15) u79 79),Z175,Z175⟩,⟨(R u32 Z1193 32),(R Z6086 u46 46),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2079 u102 102),(R Z7577 u64 64),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z5046 u15 15) u79 79),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1378,Z6378,Z1378,Z1378⟩,⟨Z2336,(R Z7795 u64 64),Z2336,Z2336⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z691 78),Z5406,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1545 78),Z6634,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2504,Z3417⟩,⟨⟨(R u68 Z1010 68),(R (R Z5757 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),(R (R Z7169 u46 46) u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2752 117),Z3725⟩⟩,⟨⟨⟨Z257,(R (R Z4960 u15 15) u79 79),Z257,Z257⟩,⟨(R u57 Z1248 57),Z6174,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z7643,Z2198,Z2198⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R Z543 u67 67),Z5146,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u32 Z1405 32),Z6454,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2407,(R Z7843 u46 46),Z2407,Z2407⟩,Z3237⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5534,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1611 32),(R Z6706 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u116 Z2601 116),Z3475⟩,⟨⟨(R u117 Z1069 117),Z5794,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),(R Z7283 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2786 117),Z3762⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5005 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1310,Z6246,Z1310,Z1310⟩,⟨Z2234,(R Z7693 u46 46),Z2234,Z2234⟩,(R u121 Z3038 121)⟩,⟨⟨(R u68 Z580 68),Z5186,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1474,(R Z6530 u64 64),Z1474,Z1474⟩,Z2448,Z3298⟩,⟨⟨Z892,Z5557,Z892,Z892⟩,⟨(R u65 Z1703 65),Z6845,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u124 (R u116 Z2703 116) 124),Z3568⟩,⟨⟨Z1115,Z5852,Z1115,Z1115⟩,⟨Z2010,(R Z7433 u64 64),Z2010,Z2010⟩,(R u117 (R u87 Z2847 87) 117),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1120,Z5954,Z1120,Z1120⟩,⟨Z2018,Z7441,Z2018,Z2018⟩,(R Z2883 u64 64)⟩,⟨⟨(R u4 Z353 4),(R (R (R (R Z5012 u15 15) u42 42) u79 79) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1320,Z6262,Z1320,Z1320⟩,⟨Z2240,(R Z7704 u64 64),Z2240,Z2240⟩,(R u124 Z3084 124)⟩,⟨⟨(R u68 Z589 68),Z5329,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1485,Z6538,Z1485,Z1485⟩,(R Z2453 u79 79),Z3317⟩,⟨⟨(R Z913 u66 66),Z5565,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z6878 u46 46),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u124 (R u116 Z2710 116) 124),Z3589⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4905 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u87 Z1164 87),(R Z6026 u64 64),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u38 Z2044 38),(R Z7483 u46 46),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5031 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,(R Z6334 u46 46),Z1349,Z1349⟩,⟨Z2295,Z7756,Z2295,Z2295⟩,Z3105⟩,⟨⟨(R u78 Z680 78),Z5382,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1515 32),Z6590,(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2492,Z3375⟩,⟨⟨(R u4 Z973 4),Z5725,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1815 u67 67),Z7076,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2740 117),Z3642⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4944 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1209 87),Z6122,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u57 Z2095 57),(R Z7596 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z478 78),(R (R Z5056 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1387,Z6406,Z1387,Z1387⟩,⟨Z2347,(R Z7819 u46 46),Z2347,Z2347⟩,Z3204⟩,⟨⟨(R u78 Z696 78),Z5427,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1557 32),Z6654,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u57 (R u53 Z2524 53) 57),Z3425⟩,⟨⟨Z1023,(R (R Z5766 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u116 (R u68 Z1860 68) 116),Z7228,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u53 Z2757 53),Z3732⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R (R (R (R Z4969 u15 15) u42 42) u79 79) u106 106),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R u121 Z1274 121),Z6193,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,(R Z7656 u46 46),Z2220,Z2220⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z5153 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1429 124),(R Z6478 u46 46),(R u124 Z1429 124),(R u124 Z1429 124)⟩,Z2418,Z3257⟩,⟨⟨(R u65 Z840 65),(R (R Z5543 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1620 32),Z6781,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2639,Z3495⟩,⟨⟨Z1090,Z5801,Z1090,Z1090⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z7376 u64 64),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,(R u53 Z2809 53),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1124,Z5974,Z1124,Z1124⟩,⟨Z2024,Z7448,Z2024,Z2024⟩,(R u116 Z2898 116)⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z5016 u15 15) u42 42) u79 79) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,(R Z6290 u64 64),Z1328,Z1328⟩,⟨(R Z2264 u42 42),(R Z7727 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u124 Z3088 124)⟩,⟨⟨Z599,Z5333,Z599,Z599⟩,⟨Z1497,Z6546,Z1497,Z1497⟩,Z2463,Z3331⟩,⟨⟨Z917,Z5575,Z917,Z917⟩,⟨Z1782,Z6940,Z1782,Z1782⟩,(R u53 Z2724 53),Z3595⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R (R Z4911 u15 15) u42 42) u79 79) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1176 87),Z6054,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2064,(R Z7511 u64 64),Z2064,Z2064⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5036 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,Z6350,Z1370,Z1370⟩,⟨(R Z2320 u46 46),(R Z7762 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z684 78),Z5390,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1532 78),Z6606,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2496,Z3384⟩,⟨⟨(R u4 Z984 4),Z5737,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z7131,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2744 117),Z3649⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4950 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1218 87),Z6134,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u121 Z2126 121),(R (R Z7629 u46 46) u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5087,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1391,Z6418,Z1391,Z1391⟩,⟨(R u78 Z2390 78),(R (R Z7829 u46 46) u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3208⟩,⟨⟨(R u78 Z700 78),(R (R Z5464 u42 42) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1592,(R Z6672 u64 64),Z1592,Z1592⟩,(R u121 (R u117 Z2550 117) 121),Z3443⟩,⟨⟨(R u117 Z1056 117),(R (R Z5774 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 (R u38 Z1874 38) 53),Z7248,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,(R u53 (R u38 Z2761 38) 53),Z3738⟩⟩,⟨⟨⟨(R u87 Z323 87),(R (R Z4974 u15 15) u79 79),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u121 Z1280 121),Z6210,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z7677 u64 64),Z2224,Z2224⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z560 4),Z5163,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1441 u96 96),Z6494,(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2432,Z3261⟩,⟨⟨Z859,(R (R Z5549 u42 42) u106 106),Z859,Z859⟩,⟨Z1659,(R Z6805 u64 64),Z1659,Z1659⟩,Z2665,Z3505⟩,⟨⟨Z1103,Z5819,Z1103,Z1103⟩,⟨Z1986,Z7405,Z1986,Z1986⟩,(R u117 Z2834 117),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z5989,Z1128,Z1128⟩,⟨Z2028,Z7455,Z2028,Z2028⟩,(R u116 Z2904 116)⟩,⟨⟨(R u68 Z377 68),(R (R Z5021 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,Z6306,Z1336,Z1336⟩,⟨Z2273,(R Z7737 u46 46),Z2273,Z2273⟩,(R u124 (R u116 Z3092 116) 124)⟩,⟨⟨(R u78 Z632 78),Z5366,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1501 32),(R Z6554 u46 46),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2482,Z3351⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5586,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z1790 u3 3),(R Z7000 u64 64),(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u53 Z2729 53),Z3614⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4915 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1180 87),Z6074,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2076,(R Z7530 u64 64),Z2076,Z2076⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5041 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z6362,Z1375,Z1375⟩,⟨Z2325,(R Z7783 u46 46),Z2325,Z2325⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z688 78),Z5401,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1536 78),(R Z6626 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2501,Z3412⟩,⟨⟨(R u68 Z1004 68),Z5749,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),(R Z7159 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2749 117),Z3689⟩⟩,⟨⟨⟨Z228,(R (R (R (R Z4956 u15 15) u42 42) u79 79) u106 106),Z228,Z228⟩,⟨Z1235,(R Z6154 u46 46),Z1235,Z1235⟩,⟨Z2193,(R Z7639 u46 46),Z2193,Z2193⟩,(R u57 Z2953 57)⟩,⟨⟨Z535,Z5107,Z535,Z535⟩,⟨(R u32 Z1395 32),(R Z6446 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2403,(R Z7837 u46 46),Z2403,Z2403⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z704 78),Z5476,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1607 32),(R Z6688 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R Z2582 u52 52),Z3470⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5785 u42 42) u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1911 117),(R Z7274 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2781 117),Z3758⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R (R (R Z5002 u15 15) u42 42) u79 79) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1300,(R Z6230 u64 64),Z1300,Z1300⟩,⟨Z2230,(R Z7686 u64 64),Z2230,Z2230⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u4 Z566 4),Z5177,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1470,Z6510,Z1470,Z1470⟩,Z2439,Z3293⟩,⟨⟨(R Z885 u2 2),Z5553,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u65 Z1694 65),Z6833,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2699 116),Z3531⟩,⟨⟨Z1108,Z5842,Z1108,Z1108⟩,⟨Z2005,Z7428,Z2005,Z2005⟩,(R u117 Z2844 117),Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3883,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u87 Z1160 87),Z6006,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u38 Z2033 38),(R Z7475 u46 46),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u57 Z2916 57)⟩,⟨⟨Z387,(R (R Z5027 u15 15) u79 79),Z387,Z387⟩,⟨Z1340,Z6318,Z1340,Z1340⟩,⟨(R u124 Z2278 124),(R Z7747 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨Z644,(R (R Z5376 u42 42) u106 106),Z644,Z644⟩,⟨Z1507,(R Z6568 u64 64),Z1507,Z1507⟩,Z2487,Z3357⟩,⟨⟨Z958,Z5717,Z958,Z958⟩,⟨Z1803,(R Z7026 u64 64),Z1803,Z1803⟩,(R u53 Z2736 53),Z3632⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4937 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1197 32),Z6090,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2080 u102 102),Z7578,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R Z5047 u15 15) u79 79),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1379,Z6382,Z1379,Z1379⟩,⟨Z2342,(R Z7799 u46 46),Z2342,Z2342⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u78 Z692 78),Z5407,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1546 78),(R Z6638 u46 46),(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2505,Z3418⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5759 u42 42) u106 106),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u68 Z1853 68),(R Z7171 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2753,Z3726⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z4961 u15 15) u79 79),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1265 121),Z6178,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,Z7646,Z2207,Z2207⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5148 u42 42) u106 106),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u32 Z1406 32),Z6462,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2409,(R (R Z7845 u46 46) u64 64),Z2409,Z2409⟩,Z3244⟩,⟨⟨(R u78 Z797 78),Z5535,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1612 32),(R Z6708 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u116 Z2602 116),Z3488⟩,⟨⟨Z1076,Z5795,Z1076,Z1076⟩,⟨(R Z1919 u102 102),(R Z7287 u46 46),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u117 Z2788 117),Z3775⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5006 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1311,Z6250,Z1311,Z1311⟩,⟨Z2236,Z7694,Z2236,Z2236⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z581 68),Z5189,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1475,(R Z6532 u64 64),Z1475,Z1475⟩,(R Z2449 u79 79),(R u124 Z3301 124)⟩,⟨⟨Z895,Z5558,Z895,Z895⟩,⟨Z1706,(R Z6847 u64 64),Z1706,Z1706⟩,(R u116 Z2705 116),Z3581⟩,⟨⟨Z1116,Z5856,Z1116,Z1116⟩,⟨Z2011,Z7434,Z2011,Z2011⟩,(R u117 (R u87 Z2848 87) 117),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1121,Z5958,Z1121,Z1121⟩,⟨Z2020,(R Z7443 u64 64),Z2020,Z2020⟩,(R u116 Z2891 116)⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z5013 u15 15) u42 42) u79 79) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,Z6270,Z1322,Z1322⟩,⟨Z2241,(R Z7717 u64 64),Z2241,Z2241⟩,(R u124 Z3085 124)⟩,⟨⟨(R u68 Z590 68),(R (R Z5330 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1487,Z6541,Z1487,Z1487⟩,Z2454,Z3318⟩,⟨⟨(R Z914 u66 66),Z5568,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R Z6880 u46 46) u64 64),(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,(R u116 Z2715 116),Z3591⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4906 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1165 87),(R Z6028 u64 64),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2055,(R (R Z7485 u46 46) u64 64),Z2055,Z2055⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5032 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z6338,Z1358,Z1358⟩,⟨(R Z2316 u46 46),(R Z7758 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z681 78),Z5383,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1518,(R Z6598 u64 64),Z1518,Z1518⟩,Z2493,Z3376⟩,⟨⟨(R u4 Z976 4),Z5730,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1816 u67 67),Z7089,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u117 Z2741 117),Z3644⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4945 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1211 87),Z6126,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u121 Z2121 121),Z7599,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z5074,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1388,Z6409,Z1388,Z1388⟩,⟨Z2377,(R Z7822 u64 64),Z2377,Z2377⟩,Z3205⟩,⟨⟨(R u78 Z697 78),Z5429,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1560 32),(R Z6658 u46 46),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u57 (R u53 Z2525 53) 57),Z3427⟩,⟨⟨(R u53 Z1032 53),(R (R Z5770 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R Z7237 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2758 53),Z3733⟩⟩,⟨⟨⟨(R (R (R Z307 u3 3) u15 15) u23 23),(R (R Z4970 u15 15) u79 79),(R (R (R Z307 u3 3) u15 15) u23 23),(R (R (R Z307 u3 3) u15 15) u23 23)⟩,⟨(R u121 Z1276 121),Z6198,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2221,(R Z7659 u64 64),Z2221,Z2221⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z554 4),(R (R Z5156 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1430 124),(R Z6490 u64 64),(R u124 Z1430 124),(R u124 Z1430 124)⟩,Z2428,Z3258⟩,⟨⟨(R u65 Z845 65),(R (R Z5544 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1623 32),Z6787,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u116 Z2645 116),Z3498⟩,⟨⟨Z1093,Z5806,Z1093,Z1093⟩,⟨Z1977,(R Z7382 u64 64),Z1977,Z1977⟩,(R u53 Z2817 53),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3876,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1125,Z5978,Z1125,Z1125⟩,⟨Z2025,(R Z7449 u46 46),Z2025,Z2025⟩,Z2901⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z5017 u15 15) u42 42) u79 79) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1330,Z6294,Z1330,Z1330⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z7729 u46 46) u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,(R u124 (R u116 Z3089 116) 124)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5334,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1498,Z6549,Z1498,Z1498⟩,Z2472,Z3337⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5576,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R Z1787 u3 3),(R Z6981 u64 64),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u53 Z2725 53),Z3596⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4912 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1177 87),Z6061,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2065,Z7516,Z2065,Z2065⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5037 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z6354,Z1372,Z1372⟩,⟨Z2321,(R Z7763 u46 46),Z2321,Z2321⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z685 78),Z5393,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1533,Z6610,Z1533,Z1533⟩,Z2498,Z3385⟩,⟨⟨(R u4 Z987 4),Z5738,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R Z7136 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2745 117),Z3651⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4951 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1221,Z6138,Z1221,Z1221⟩,⟨(R u121 Z2128 121),Z7633,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z517 u3 3),Z5098,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1392,Z6422,Z1392,Z1392⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7831 u64 64),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3209⟩,⟨⟨(R u78 Z701 78),(R (R Z5465 u42 42) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u87 Z1594 87),(R Z6674 u46 46),(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u121 (R u117 Z2551 117) 121),Z3445⟩,⟨⟨(R u117 Z1058 117),(R (R Z5775 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z7256 u64 64),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,(R u53 Z2762 53),Z3739⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z4975 u15 15) u79 79),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1282,Z6214,Z1282,Z1282⟩,⟨Z2225,(R Z7681 u64 64),Z2225,Z2225⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u4 Z561 4),Z5164,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z6498,Z1447,Z1447⟩,Z2433,Z3263⟩,⟨⟨Z864,(R (R Z5550 u42 42) u106 106),Z864,Z864⟩,⟨(R u1 Z1663 1),Z6823,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2693 116),Z3506⟩,⟨⟨Z1104,Z5821,Z1104,Z1104⟩,⟨Z1995,Z7423,Z1995,Z1995⟩,(R u117 Z2835 117),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1156 87),Z5990,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2029,(R Z7457 u46 46),Z2029,Z2029⟩,Z2905⟩,⟨⟨(R u68 Z378 68),(R (R Z5022 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,Z6309,Z1337,Z1337⟩,⟨(R u124 Z2274 124),Z7738,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 (R u116 Z3093 116) 124)⟩,⟨⟨(R u78 Z633 78),Z5369,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1502 32),Z6557,(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2483,Z3352⟩,⟨⟨(R u87 Z944 87),(R (R Z5708 u42 42) u106 106),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R Z1791 u3 3),(R Z7015 u64 64),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u53 Z2731 53),Z3615⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4917 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1181 87),Z6078,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2077 u102 102),(R Z7556 u64 64),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u121 Z2933 121)⟩,⟨⟨Z436,(R (R Z5043 u15 15) u79 79),Z436,Z436⟩,⟨Z1376,Z6364,Z1376,Z1376⟩,⟨Z2328,(R Z7791 u46 46),Z2328,Z2328⟩,Z3158⟩,⟨⟨(R u78 Z689 78),Z5402,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1543 78),(R Z6628 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2502,Z3413⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),Z5752,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u4 Z1836 4),(R Z7162 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2750 117),Z3691⟩⟩,⟨⟨⟨(R u38 Z244 38),(R (R Z4957 u15 15) u79 79),(R u38 Z244 38),(R u38 Z244 38)⟩,⟨(R u57 Z1239 57),(R Z6166 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z7640,Z2194,Z2194⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5109,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1396,Z6450,Z1396,Z1396⟩,⟨Z2404,(R (R Z7839 u46 46) u64 64),Z2404,Z2404⟩,(R Z3234 u64 64)⟩,⟨⟨Z758,Z5493,Z758,Z758⟩,⟨(R u32 Z1608 32),(R (R Z6698 u46 46) u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u116 Z2598 116),Z3471⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5788 u42 42) u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1913 117),(R Z7279 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2783 117),Z3759⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5003 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R Z6232 u64 64),Z1302,Z1302⟩,⟨Z2232,Z7688,Z2232,Z2232⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z574 68),Z5181,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1471,Z6514,Z1471,Z1471⟩,Z2441,(R u124 Z3295 124)⟩,⟨⟨(R Z887 u2 2),Z5554,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u65 Z1698 65),(R Z6838 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u124 (R u116 Z2700 116) 124),Z3550⟩,⟨⟨Z1113,Z5846,Z1113,Z1113⟩,⟨Z2007,(R Z7430 u46 46),Z2007,Z2007⟩,(R u117 (R u87 Z2845 87) 117),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3884,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1161 87),Z6010,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2038,(R Z7478 u64 64),Z2038,Z2038⟩,(R u57 Z2917 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5028 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z6322,Z1341,Z1341⟩,⟨(R u124 Z2285 124),(R Z7753 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3097 124)⟩,⟨⟨Z645,(R (R Z5378 u42 42) u106 106),Z645,Z645⟩,⟨Z1509,Z6570,Z1509,Z1509⟩,Z2489,Z3359⟩,⟨⟨(R u87 Z961 87),Z5718,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1808,(R Z7031 u46 46),Z1808,Z1808⟩,(R u117 Z2737 117),Z3633⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4938 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1200 32),(R Z6100 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2081,Z7582,Z2081,Z2081⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R (R Z5049 u15 15) u79 79),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨Z1381,(R Z6386 u46 46),Z1381,Z1381⟩,⟨Z2344,(R Z7807 u64 64),Z2344,Z2344⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u78 Z693 78),Z5410,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1548 u96 96),Z6642,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2506,Z3420⟩,⟨⟨(R u68 Z1013 68),(R (R Z5760 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z7196,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u53 Z2754 53),Z3727⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z4962 u15 15) u79 79),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1268 121),Z6182,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,(R Z7648 u46 46),Z2216,Z2216⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5149 u42 42) u106 106),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1418 u60 60),Z6466,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2412,(R Z7847 u64 64),Z2412,Z2412⟩,Z3246⟩,⟨⟨(R u78 Z799 78),Z5538,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u32 Z1614 32),Z6716,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2611,Z3489⟩,⟨⟨Z1079,Z5796,Z1079,Z1079⟩,⟨(R u38 Z1928 38),(R (R Z7289 u46 46) u64 64),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z2805 u102 102),Z3776⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z5007 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,Z6253,Z1316,Z1316⟩,⟨Z2237,(R Z7696 u64 64),Z2237,Z2237⟩,(R u121 Z3040 121)⟩,⟨⟨(R u68 Z583 68),Z5192,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1476,Z6533,Z1476,Z1476⟩,(R Z2450 u79 79),(R u124 Z3302 124)⟩,⟨⟨Z901,Z5559,Z901,Z901⟩,⟨Z1712,Z6871,Z1712,Z1712⟩,(R u124 (R u116 Z2706 116) 124),Z3582⟩,⟨⟨Z1117,Z5862,Z1117,Z1117⟩,⟨Z2012,Z7435,Z2012,Z2012⟩,Z2859,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1122,Z5962,Z1122,Z1122⟩,⟨Z2021,Z7444,Z2021,Z2021⟩,(R u116 Z2892 116)⟩,⟨⟨(R u68 Z365 68),(R (R (R (R Z5014 u15 15) u42 42) u79 79) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,Z6274,Z1325,Z1325⟩,⟨Z2242,(R Z7719 u46 46),Z2242,Z2242⟩,(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨(R u68 Z592 68),Z5331,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,Z6542,Z1495,Z1495⟩,Z2459,Z3319⟩,⟨⟨(R Z915 u66 66),Z5570,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R (R Z1764 u66 66) u102 102) u106 106),(R Z6882 u64 64),(R (R (R Z1764 u66 66) u102 102) u106 106),(R (R (R Z1764 u66 66) u102 102) u106 106)⟩,(R u53 Z2721 53),Z3593⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4907 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1169 87),Z6030,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2061,(R Z7487 u64 64),Z2061,Z2061⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5034 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,(R Z6346 u64 64),Z1368,Z1368⟩,⟨(R Z2318 u46 46),(R Z7759 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z682 78),Z5388,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1525 u14 14),(R Z6600 u64 64),(R Z1525 u14 14),(R Z1525 u14 14)⟩,Z2494,Z3378⟩,⟨⟨(R u4 Z978 4),Z5731,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1817 u67 67),(R Z7117 u64 64),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u117 Z2742 117),Z3645⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4947 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1212 87),Z6129,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u121 Z2123 121),(R Z7622 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z493,Z5080,Z493,Z493⟩,⟨Z1389,Z6410,Z1389,Z1389⟩,⟨(R u78 Z2378 78),(R Z7823 u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3206⟩,⟨⟨(R u78 Z698 78),(R (R Z5454 u42 42) u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1566,Z6662,Z1566,Z1566⟩,(R u121 (R u117 Z2538 117) 121),Z3430⟩,⟨⟨(R u53 Z1043 53),(R (R Z5772 u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z7238,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u53 (R u38 Z2759 38) 53),Z3735⟩⟩,⟨⟨⟨(R u87 Z310 87),(R (R Z4971 u15 15) u79 79),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u121 Z1277 121),Z6202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,(R Z7666 u64 64),Z2222,Z2222⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z555 4),Z5157,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1435 124),(R Z6492 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2429,Z3259⟩,⟨⟨(R u65 Z851 65),(R (R Z5545 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6789 u46 46),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u116 Z2648 116),Z3500⟩,⟨⟨Z1098,Z5809,Z1098,Z1098⟩,⟨Z1982,(R Z7387 u64 64),Z1982,Z1982⟩,(R u53 Z2818 53),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,Z5982,Z1126,Z1126⟩,⟨Z2026,Z7450,Z2026,Z2026⟩,(R u116 Z2902 116)⟩,⟨⟨(R u68 Z372 68),(R (R (R (R Z5019 u15 15) u42 42) u79 79) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1331,Z6298,Z1331,Z1331⟩,⟨(R Z2267 u60 60),(R Z7731 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3090 124)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5339,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1499,Z6550,Z1499,Z1499⟩,(R (R Z2475 u46 46) u64 64),Z3339⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5579,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R Z1788 u3 3),Z6986,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u53 Z2726 53),Z3603⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4913 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1178 87),Z6062,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2066,Z7525,Z2066,Z2066⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5038 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,Z6358,Z1373,Z1373⟩,⟨Z2322,(R (R Z7765 u46 46) u64 64),Z2322,Z2322⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z686 78),Z5396,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1534 78),(R Z6614 u46 46),(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2499,Z3386⟩,⟨⟨(R u68 Z999 68),Z5742,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),(R Z7151 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2747 117),Z3675⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4952 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1224,Z6146,Z1224,Z1224⟩,⟨(R Z2131 u106 106),Z7634,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z2946⟩,⟨⟨Z523,(R (R Z5105 u42 42) u106 106),Z523,Z523⟩,⟨Z1393,Z6426,Z1393,Z1393⟩,⟨Z2401,(R Z7833 u46 46),Z2401,Z2401⟩,Z3211⟩,⟨⟨(R u78 Z702 78),(R (R Z5472 u42 42) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u87 Z1597 87),Z6678,(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2560,Z3446⟩,⟨⟨(R u117 Z1059 117),(R (R Z5778 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),Z7259,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 (R u38 Z2763 38) 53),Z3741⟩⟩,⟨⟨⟨Z334,(R (R Z4977 u15 15) u79 79),Z334,Z334⟩,⟨Z1288,(R Z6218 u46 46),Z1288,Z1288⟩,⟨Z2226,(R Z7682 u46 46),Z2226,Z2226⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z563 4),Z5165,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1450,Z6502,Z1450,Z1450⟩,Z2435,(R u124 Z3291 124)⟩,⟨⟨Z879,Z5551,Z879,Z879⟩,⟨(R u65 Z1689 65),Z6826,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u124 (R u116 Z2694 116) 124),Z3527⟩,⟨⟨Z1105,Z5822,Z1105,Z1105⟩,⟨Z2001,Z7424,Z2001,Z2001⟩,(R u117 (R u87 Z2836 87) 117),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1157 87),Z5998,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2030,(R Z7460 u64 64),Z2030,Z2030⟩,Z2909⟩,⟨⟨(R u68 Z379 68),(R (R Z5024 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,Z6310,Z1338,Z1338⟩,⟨Z2275,(R Z7740 u64 64),Z2275,Z2275⟩,(R u124 Z3094 124)⟩,⟨⟨(R u78 Z634 78),(R (R Z5373 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1504 32),(R Z6565 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2484,Z3353⟩,⟨⟨(R u87 Z954 87),(R (R Z5709 u42 42) u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1796,(R Z7021 u64 64),Z1796,Z1796⟩,(R u53 Z2732 53),Z3619⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z4919 u15 15) u79 79),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1182,Z6082,Z1182,Z1182⟩,⟨(R Z2078 u102 102),(R (R Z7563 u46 46) u64 64),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u121 Z2934 121)⟩,⟨⟨Z440,(R (R Z5045 u15 15) u79 79),Z440,Z440⟩,⟨Z1377,Z6370,Z1377,Z1377⟩,⟨Z2334,(R (R Z7793 u46 46) u64 64),Z2334,Z2334⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u78 Z690 78),Z5404,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1544,Z6630,Z1544,Z1544⟩,Z2503,Z3415⟩,⟨⟨(R u68 Z1008 68),(R (R Z5753 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R Z7167 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2751 117),Z3696⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z4958 u15 15) u79 79),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u57 Z1242 57),(R Z6168 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,(R Z7642 u64 64),Z2196,Z2196⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5114,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u32 Z1399 32),Z6453,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2406,(R Z7841 u64 64),Z2406,Z2406⟩,(R Z3235 u64 64)⟩,⟨⟨(R u32 Z777 32),Z5508,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1609 32),(R (R Z6700 u46 46) u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u116 Z2599 116),Z3472⟩,⟨⟨(R u117 Z1067 117),Z5789,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),(R Z7282 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2784 117),Z3761⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5004 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,Z6234,Z1305,Z1305⟩,⟨Z2233,Z7691,Z2233,Z2233⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z577 68),Z5185,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1472,(R Z6518 u46 46),Z1472,Z1472⟩,Z2444,(R u124 Z3296 124)⟩,⟨⟨(R Z888 u2 2),Z5555,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u65 Z1700 65),(R Z6844 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u124 (R u116 Z2701 116) 124),Z3566⟩,⟨⟨Z1114,Z5849,Z1114,Z1114⟩,⟨Z2008,Z7431,Z2008,Z2008⟩,(R u117 Z2846 117),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3885,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1162 87),(R Z6014 u46 46),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u38 Z2041 38),(R Z7479 u46 46),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z5029 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,Z6326,Z1346,Z1346⟩,⟨(R u124 Z2287 124),Z7754,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨(R Z651 u79 79),(R (R Z5380 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1511 32),Z6578,(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2490,Z3372⟩,⟨⟨(R Z967 u67 67),Z5723,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R Z1813 u67 67),(R (R Z7033 u46 46) u64 64),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u117 Z2738 117),Z3639⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R (R Z4942 u15 15) u42 42) u79 79) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1202 32),Z6110,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2082 u102 102),(R Z7587 u64 64),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R (R Z5050 u15 15) u79 79),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨Z1384,(R Z6398 u64 64),Z1384,Z1384⟩,⟨Z2345,(R Z7811 u64 64),Z2345,Z2345⟩,(R Z3183 u46 46)⟩,⟨⟨(R u78 Z694 78),Z5417,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1553,(R Z6650 u64 64),Z1553,Z1553⟩,(R u57 (R u53 Z2512 53) 57),Z3422⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),(R (R Z5762 u42 42) u106 106),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u68 Z1857 68),Z7217,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2755 53),Z3729⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u102 102),(R (R Z4965 u15 15) u79 79),(R (R Z277 u66 66) u102 102),(R (R Z277 u66 66) u102 102)⟩,⟨(R u121 Z1270 121),Z6186,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z7649,Z2217,Z2217⟩,(R u121 Z2979 121)⟩,⟨⟨Z546,(R (R Z5150 u42 42) u106 106),Z546,Z546⟩,⟨Z1423,Z6470,Z1423,Z1423⟩,⟨Z2413,(R (R Z7850 u46 46) u64 64),Z2413,Z2413⟩,Z3247⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5540,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1617 32),Z6719,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R Z2634 u52 52),Z3491⟩,⟨⟨Z1087,Z5798,Z1087,Z1087⟩,⟨(R u38 Z1937 38),(R Z7342 u64 64),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u53 Z2807 53),Z3778⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5008 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,Z6254,Z1317,Z1317⟩,⟨Z2238,Z7699,Z2238,Z2238⟩,(R u121 Z3041 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z5317 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1479,Z6534,Z1479,Z1479⟩,(R Z2451 u79 79),(R u124 Z3307 124)⟩,⟨⟨Z908,Z5560,Z908,Z908⟩,⟨(R (R Z1736 u2 2) u42 42),(R Z6873 u64 64),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,(R u124 (R u116 Z2707 116) 124),Z3586⟩,⟨⟨Z1118,Z5868,Z1118,Z1118⟩,⟨Z2013,Z7438,Z2013,Z2013⟩,(R (R Z2880 u52 52) u64 64),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27901 ok27901)
