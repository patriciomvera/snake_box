import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s39328 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277077) (lf 7674701306558673305632) (lf 90117)) (node (lf 88253503491431971867082756) (lf 1135009369605242938) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 8043699250522946633782) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 1022431474689376278) (lf 827491) (lf 827491))) (node (node (lf 5033271307) (lf 3211591) (lf 936852088934760504) (lf 5033271307)) (node (lf 97318390292621) (lf 123154362826848) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 9371927876426256826426) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056431) (lf 1022424879901212728) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 8264961094718503436332) (lf 31339638579237) (lf 31339638579237)) (node (lf 8265082710607389065360) (lf 1008919574282502222) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445818463007429755056) (lf 1044938477039058956) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12684894363) (lf 1008905279020367877) (lf 12684894363) (lf 12684894363)) (node (lf 101716906541208) (lf 9371765743541136310324) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510305357) (lf 9372081023002843512934) (lf 6510305357) (lf 6510305357)) (node (lf 2056379) (lf 1153022669609173012) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597575) (lf 3359011) (lf 7010591500505180471332) (lf 1597575)) (node (lf 10847144912192639614982) (lf 1080976069681348684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 8486484158687564480566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 1022418281220735008) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11610988683) (lf 3227993) (lf 8191291218610912624696) (lf 11610988683)) (node (lf 12819243179) (lf 131950321729636) (lf 12819243179) (lf 12819243179)) (node (lf 61029271347279) (lf 1080966173204283450) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315693613) (lf 127558584074344) (lf 7315693613) (lf 7315693613))) (node (node (lf 12282159251) (lf 3441023) (lf 12282159251) (lf 12282159251)) (node (lf 134702322458773) (lf 7600977387255553949740) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973368853) (lf 8486511200076538052698) (lf 5973368853) (lf 5973368853)) (node (lf 2023635) (lf 1153006176531857422) (lf 2023635) (lf 2023635))) (node (node (lf 12819112091) (lf 1135006071204577332) (lf 12819112091) (lf 12819112091)) (node (lf 9224227823600260169882) (lf 8855355988668131672116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1576329145255452762) (lf 1022424876948422668) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 115457101795695841518534718) (lf 1153012774138593302) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 122887) (lf 3457325) (lf 1153018272770555942) (lf 122887)) (node (lf 7046766629) (lf 1080977169192976462) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 8855473083357955145782) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227529) (lf 1022424878559035428) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140973581) (lf 3375461) (lf 1153035866567475262) (lf 1140973581)) (node (lf 1071961176328683662) (lf 126452897874022) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8191291231262545068174) (lf 8486484170782192386124) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 1022435875957178438) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805780631) (lf 981879282806915077) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855654) (lf 981879283478380588) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577667223) (lf 9372026973210245202010) (lf 16577667223) (lf 16577667223)) (node (lf 8389566517) (lf 1153022669206519822) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966841495) (lf 1080963973643681797) (lf 14966841495) (lf 14966841495)) (node (lf 69823216705591) (lf 9298140896832749518900) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587343) (lf 124807187382286) (lf 17114587343) (lf 17114587343)) (node (lf 141304157569248) (lf 1153043560464629782) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1384583) (lf 3359035) (lf 999902483181191216) (lf 1384583)) (node (lf 3959775267) (lf 1035947770123173978) (lf 3959775267) (lf 3959775267)) (node (lf 14698520779) (lf 9298077849736501100602) (lf 14698520779) (lf 14698520779)) (node (lf 893027) (lf 124807187660848) (lf 893027) (lf 893027))) (node (node (lf 14026940557) (lf 3539307) (lf 1153035867104346182) (lf 14026940557)) (node (lf 3691421747) (lf 1144052852273938439) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 1035940072535146572) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312604388730732592) (lf 6493893502061884063756) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269907) (lf 94567060668460) (lf 1269907) (lf 1269907)) (node (lf 66524279136309) (lf 9371981911925203976236) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987383320) (lf 1144037459111116896) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023655) (lf 1153009475469443092) (lf 2023655) (lf 2023655))) (node (node (lf 15100813465) (lf 981886982408585274) (lf 15100813465) (lf 15100813465)) (node (lf 175926021586976) (lf 1080962874669400116) (lf 175926021586976) (lf 175926021586976)) (node (lf 141302345490649) (lf 1022424877485293588) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260681) (lf 1153035864151556122) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286731) (lf 3277079) (lf 1153030366995988512) (lf 286731)) (node (lf 99517413499043) (lf 1144016568994218042) (lf 99517413499043) (lf 99517413499043)) (node (lf 112163609419908) (lf 918834387595395126) (lf 112163609419908) (lf 112163609419908)) (node (lf 1859779) (lf 140754333909014) (lf 1859779) (lf 1859779))) (node (node (lf 9597722763) (lf 3342663) (lf 140750106329144) (lf 9597722763)) (node (lf 103915728511117) (lf 123154362990688) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 1008908579166224442) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 972878682836893752) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11363716796102272647188) (lf 9297978762848117375020) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8855446076609772716176) (lf 113257751543886) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 8191237151226128269324) (lf 974947) (lf 974947))) (node (node (lf 10805747853) (lf 98962757812229) (lf 10805747853) (lf 10805747853)) (node (lf 32439015923739) (lf 8264979113515059462196) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389353549) (lf 1144052852273938552) (lf 8389353549) (lf 8389353549)) (node (lf 141304224653501) (lf 140750106034196) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597603) (lf 3227941) (lf 855787294299766820) (lf 1597603)) (node (lf 12282290339) (lf 112159246712908) (lf 12282290339) (lf 12282290339)) (node (lf 5973286983) (lf 9371927874227233570870) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 1022425977802244128) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13758734477) (lf 3440987) (lf 972881985733853246) (lf 13758734477)) (node (lf 12819243151) (lf 8053882887) (lf 12819243151) (lf 12819243151)) (node (lf 100949364581849158054887438) (lf 1144016568390189114) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980517101) (lf 1022425979815510078) (lf 16980517101) (lf 16980517101))) (node (node (lf 1253401) (lf 9060515845) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 8486421102795223040044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729157) (lf 9371954915616207143002) (lf 729157) (lf 729157)) (node (lf 2056371) (lf 8191075022739054264334) (lf 2056371) (lf 2056371))) (node (node (lf 14966595735) (lf 837769595309211702) (lf 14966595735) (lf 14966595735)) (node (lf 12685107373) (lf 8043708256622689763380) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862875) (lf 1022439170599796748) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099733975230) (lf 7674674279463350894614) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1171591) (lf 3260721) (lf 140750106181670) (lf 1171591)) (node (lf 11342766245) (lf 1135020364721520718) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1080963974181027894) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642281) (lf 140752723410980) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731789) (lf 3506533) (lf 7674737355146901635140) (lf 2214731789)) (node (lf 7583703085) (lf 1135039056419192944) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 1008918473428697164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974511) (lf 1022435876628267088) (lf 1974511) (lf 1974511))) (node (node (lf 14563877013) (lf 1008900883457245228) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091735) (lf 9371927868729675431980) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716375) (lf 1035951066443448416) (lf 16577716375) (lf 16577716375)) (node (lf 16980549813) (lf 1153030365788028942) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581619568790) (lf 100063611633671) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 17114325179) (lf 8855446060660679245876) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 1022435872199081998) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 1153009475872096282) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384581) (lf 3506491) (lf 1153025970023153712) (lf 1384581)) (node (lf 11611234467) (lf 1080983766396960858) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 927843784531230778) (lf 13893197963) (lf 13893197963)) (node (lf 909387) (lf 1022431476434206768) (lf 909387) (lf 909387))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 1153040265822011472) (lf 7674638256168252850316)) (node (lf 3959840803) (lf 7527082324569524437036) (lf 3959840803) (lf 3959840803)) (node (lf 114912858316945) (lf 9298239989218691383372) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057856721) (lf 1153002877862707212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627475) (lf 1144008872412823596) (lf 12550627475) (lf 12550627475)) (node (lf 3825639465) (lf 1144008871808794668) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 1144040757645852772) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 7231862348601457147924) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2886000675) (lf 102263641899066) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 1144013269855305780) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490593) (lf 1044959918052671508) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195149) (lf 1153011675298037792) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548899) (lf 3195163) (lf 1153043561135718432) (lf 548899)) (node (lf 810740302977712260) (lf 981896874993221639) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217785703672605851654) (lf 8265069186607118663734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280644) (lf 1022418280818081818) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476885643) (lf 3457359) (lf 1153025970560024632) (lf 11476885643)) (node (lf 130304812884109) (lf 1135030260460388448) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697804) (lf 1080966172667314234) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224444023323630321834) (lf 140752723574840) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 8043618180232095678508) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107586579) (lf 9298194954321929224270) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 1153040261258608652) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 846764701211852940) (lf 1035926879402246196) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11585104749883086422042) (lf 837768494790950964) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1024077) (lf 1022401787203895308) (lf 1024077) (lf 1024077)) (node (lf 1153060609606910140) (lf 1153030366190682132) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 172037) (lf 3211559) (lf 7969876235535350530084) (lf 172037)) (node (lf 8486322021408760414342) (lf 1144026464464650316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 1008906380142968886) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243941) (lf 1044959918857977888) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9961593089371192508422) (lf 3342685) (lf 140750777450566) (lf 9961593089371192508422)) (node (lf 12819193999) (lf 138547525812324) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300559) (lf 927853680135880780) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484269) (lf 140754334236734) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972893719) (lf 810742499986800684) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930791) (lf 9371864818334892130348) (lf 34638441930791) (lf 34638441930791)) (node (lf 565269) (lf 1135026961187111002) (lf 565269) (lf 565269)) (node (lf 9224480056518695862450) (lf 7674638246268285353998) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111055) (lf 927841587856785462) (lf 10403111055) (lf 10403111055)) (node (lf 139100905971885) (lf 927840487338524724) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843423) (lf 1022398488803180558) (lf 1843423) (lf 1843423)) (node (lf 141304359002337) (lf 140750106050582) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 139271) (lf 3424565) (lf 846777896827027504) (lf 139271)) (node (lf 11879653541) (lf 1144027564110495822) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 1144014369366933558) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 1022424878693253158) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436088337) (lf 3424615) (lf 8191291225207982391364) (lf 5436088337)) (node (lf 11879686289) (lf 1144046255204073479) (lf 11879686289) (lf 11879686289)) (node (lf 62127843434573) (lf 9298167931624653324364) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718415) (lf 140752723771472) (lf 17114718415) (lf 17114718415))) (node (node (lf 7969822190145161576596) (lf 1035922481355735084) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7010591510958326464662) (lf 9371954890327439704108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568621060246) (lf 8855473106447699329120) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 8121147495) (lf 1153043559927758862) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 1144014369366392837) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 1035926877187637300) (lf 17114325175) (lf 17114325175)) (node (lf 53332690018385) (lf 140754333843470) (lf 53332690018385) (lf 53332690018385)) (node (lf 3416479) (lf 8191183115727181119514) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646737) (lf 3408193) (lf 1153030368069730352) (lf 1646737)) (node (lf 1400971) (lf 1135026961791287386) (lf 1400971) (lf 1400971)) (node (lf 44535388921925) (lf 9298086856935755857978) (lf 44535388921925) (lf 44535388921925)) (node (lf 614443) (lf 140752723509296) (lf 614443) (lf 614443))) (node (node (lf 1812127763) (lf 3359091) (lf 1153049062854688862) (lf 1812127763)) (node (lf 12148170915) (lf 8486313016404165951532) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573265) (lf 9372081008709192351820) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419314353) (lf 6493974566855176880140) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627475) (lf 837768495797583924) (lf 12550627475) (lf 12550627475)) (node (lf 94300641405253634983526424) (lf 7600878312461798129716) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232909905947) (lf 138546787582052) (lf 52232909905947) (lf 52232909905947)) (node (lf 13872496542763149099064) (lf 1153018271562596372) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013838499) (lf 1080966174076698682) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 8043618185729653817398) (lf 13624729795) (lf 13624729795)) (node (lf 141302345375905) (lf 1022405086409916438) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162383) (lf 846777895753285664) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 7231916400593078714404) (lf 1597573)) (node (lf 10846928731713944436742) (lf 112156897542151) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15503794375) (lf 9298086854736732602422) (lf 15503794375) (lf 15503794375)) (node (lf 65427989127207) (lf 1044959918455324698) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9887652990688889487364) (lf 3244369) (lf 1153029269094957112) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 1144037459715145824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139655) (lf 8855473085556978401338) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194637) (lf 124807724630084) (lf 7584194637) (lf 7584194637))) (node (node (lf 1252030384766599174) (lf 3539325) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 101716973625493) (lf 8855274919476792344620) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 1135020364117508174) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 1153002877996924942) (lf 2007251) (lf 2007251))) (node (node (lf 103364428988556) (lf 98964972961844) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224227824150620029098) (lf 8043699249423435006004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 1022413881831981068) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529118) (lf 1153049057888632852) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1220741) (lf 3244331) (lf 1153043561404153892) (lf 1220741)) (node (lf 3825541159) (lf 1008919575289135182) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1080963973644058678) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243881) (lf 1022413883442593828) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1171595) (lf 3277151) (lf 140752388063326) (lf 1171595)) (node (lf 1071961176731369638) (lf 139647037456484) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609573945487) (lf 9298086866831360507980) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523751535) (lf 1022439174357893188) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825475609) (lf 837764097751072812) (lf 3825475609) (lf 3825475609)) (node (lf 34638307680295) (lf 927836089292013612) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577716441) (lf 9298194960918998990938) (lf 16577716441) (lf 16577716441)) (node (lf 991349) (lf 7305739393590442262542) (lf 991349) (lf 991349))) (node (node (lf 14966546575) (lf 100064484425782) (lf 14966546575) (lf 14966546575)) (node (lf 1564735) (lf 981883681524891700) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 1022407284896333838) (lf 1827035) (lf 1827035)) (node (lf 141304291885296) (lf 1153030366324899862) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 598041) (lf 3408183) (lf 8560118009296671146032) (lf 598041)) (node (lf 15637815465) (lf 1008926172358901850) (lf 15637815465) (lf 15637815465)) (node (lf 5302214667) (lf 918836585276473402) (lf 5302214667) (lf 5302214667)) (node (lf 128108541313192) (lf 1044959919260631078) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11879456911) (lf 3359083) (lf 1153040265016705092) (lf 11879456911)) (node (lf 132503030833321) (lf 139646903238776) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 112158239916108) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 140752387334238) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1270046982567772170) (lf 1080958477629521964) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9076653869361651826838) (lf 1135001672419672108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1080987063925211232) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 5903651739295679725588) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319065) (lf 918836587491065914) (lf 1319065) (lf 1319065)) (node (lf 4228259873) (lf 1144013269855141940) (lf 4228259873) (lf 4228259873)) (node (lf 6510288929) (lf 1022408384810631188) (lf 6510288929) (lf 6510288929)) (node (lf 3383707) (lf 140750106083354) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379454317793767374980) (lf 3522881) (lf 1153043562209460272) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1144034161046044762) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 8486484160886587736122) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 124807187726392) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 3539315) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 9371756731943835041836) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579089) (lf 8855419053356566134862) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464107210014896) (lf 7674638245168773726220) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14698373275) (lf 981883680853491717) (lf 14698373275) (lf 14698373275)) (node (lf 101717040857256) (lf 8486322028001467220020) (lf 101717040857256) (lf 101717040857256)) (node (lf 1126021967331803290) (lf 9298240003512342544486) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007675) (lf 7674674278363839266836) (lf 1007675) (lf 1007675))) (node (node (lf 1351717) (lf 102263507845178) (lf 1351717) (lf 1351717)) (node (lf 6778560579) (lf 837769594302578742) (lf 6778560579) (lf 6778560579)) (node (lf 1153045214564843680) (lf 1022418280549646358) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326223) (lf 855787294031331360) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 1153025968949411872) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1135009369000722439) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 918844288368394372) (lf 918834386253217846) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843875) (lf 1022435872735952918) (lf 843875) (lf 843875))) (node (node (lf 1812062219) (lf 3227975) (lf 972880885953790008) (lf 1812062219)) (node (lf 103915460059277) (lf 1035951068658057312) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 1008908577824047162) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 1022431476971077688) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 819749696892747820) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855378520966094717072) (lf 9298167932724164952142) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974965) (lf 140750105968652) (lf 974965) (lf 974965))) (node (node (lf 10403094669) (lf 1008905281503756340) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 7527109350565335220276) (lf 1531963) (lf 1531963)) (node (lf 8389402715) (lf 1135039055815180400) (lf 8389402715) (lf 8389402715)) (node (lf 2072701) (lf 855787293226024980) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3424547) (lf 7231952429390097743908) (lf 1597579)) (node (lf 11342766243) (lf 1080976068271767559) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 8855419040162426601526) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 124807187529760) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758472331) (lf 3277145) (lf 1153035866164822072) (lf 13758472331)) (node (lf 11879669903) (lf 131950455947364) (lf 11879669903) (lf 11879669903)) (node (lf 52232238784527) (lf 9298239979323086733370) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 17181728956) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237139) (lf 3473791) (lf 1237139) (lf 1237139)) (node (lf 6936804533563976614036) (lf 8043699245025388494892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 680005) (lf 8855446081551400173658) (lf 680005) (lf 680005)) (node (lf 2023603) (lf 6493974567954688507918) (lf 2023603) (lf 2023603))) (node (node (lf 14966595739) (lf 1144013270325116980) (lf 14966595739) (lf 14966595739)) (node (lf 103916399665325) (lf 918833288083767348) (lf 103916399665325) (lf 103916399665325)) (node (lf 12913288357932669026382) (lf 1022425976460066828) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 141304358756543) (lf 6789194535126662774806) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 188423) (lf 3506477) (lf 846777896155938854) (lf 188423)) (node (lf 3825606697) (lf 1080977169327194190) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1035927977907241014) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227497) (lf 1022431475628900388) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731791) (lf 3391845) (lf 1153040264614051902) (lf 2214731791)) (node (lf 1450033) (lf 1135033558995271782) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 981896877006602316) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194343) (lf 1022439174492110918) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393367) (lf 981879285692973100) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855638) (lf 8855419034664868462636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967005335) (lf 1135026961187274842) (lf 14967005335) (lf 14967005335)) (node (lf 958565) (lf 140750105985038) (lf 958565) (lf 958565))) (node (node (lf 14966841487) (lf 1080963975053443126) (lf 14966841487) (lf 14966841487)) (node (lf 12819325111) (lf 9371927873127721943092) (lf 12819325111) (lf 12819325111)) (node (lf 1827023) (lf 1022424877082640398) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1153049058022850582) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646727) (lf 3391803) (lf 1044938479454978096) (lf 1646727)) (node (lf 3959775243) (lf 1080983764853276677) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 9371864826031473524794) (lf 13758980235) (lf 13758980235)) (node (lf 1007725) (lf 1022421580829409328) (lf 1007725) (lf 1007725))) (node (node (lf 11879587985) (lf 3285391) (lf 1153040265150922822) (lf 11879587985)) (node (lf 3959857203) (lf 1144052852877934716) (lf 3959857203) (lf 3959857203)) (node (lf 114912858317001) (lf 9298194953222417596492) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363561) (lf 7674485122781442850828) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269899) (lf 1135001673023848492) (lf 1269899) (lf 1269899)) (node (lf 3825655849) (lf 1080958476622889004) (lf 3825655849) (lf 3825655849)) (node (lf 15101272265) (lf 9372081019704308629600) (lf 15101272265) (lf 15101272265)) (node (lf 16577781943) (lf 6493992585651732906004) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100813457) (lf 1008908580038639674) (lf 15100813457) (lf 15100813457)) (node (lf 1441185969377509408) (lf 9298239976024551850036) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 123710025179297) (lf 1022425976996937748) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293449) (lf 1153040262198132762) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548875) (lf 3293463) (lf 8191291205416773091360) (lf 548875)) (node (lf 99517413531813) (lf 927853682484691020) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 9298077847537477845046) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 1022405086678351898) (lf 1859747) (lf 1859747))) (node (node (lf 10403029131) (lf 3375437) (lf 7231979461982978293816) (lf 10403029131)) (node (lf 130304007577741) (lf 1135030259721961477) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697860) (lf 9298167921729048674362) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056395) (lf 1044936275599843384) (lf 2056395) (lf 2056395))) (node (node (lf 12147925139) (lf 3219847) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 9371765739143089799212) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1135020364117344334) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 1153029266142167052) (lf 974899) (lf 974899))) (node (node (lf 12684894357) (lf 98964972798004) (lf 12684894357) (lf 12684894357)) (node (lf 11585104751532957909034) (lf 837768493448773684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 794701) (lf 1022395190134030348) (lf 794701) (lf 794701)) (node (lf 1153060609606975724) (lf 1153025968144105492) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 882808892064038948) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 1135019265209892940) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 1008906378800791606) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 1022431475360464928) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 3473755) (lf 140750240579646) (lf 7527046280383705464964)) (node (lf 16040583345) (lf 9060679780) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465358) (lf 9372080998813587701818) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177933) (lf 1044959920871243838) (lf 16175177933) (lf 16175177933))) (node (node (lf 1677910037) (lf 126452897726469) (lf 1677910037) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 8855355984270085161004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 729109) (lf 1035947767908565082) (lf 729109) (lf 729109)) (node (lf 1859795) (lf 1153009475066789902) (lf 1859795) (lf 1859795))) (node (node (lf 12819112079) (lf 918834388467810358) (lf 12819112079) (lf 12819112079)) (node (lf 139100906021037) (lf 8265069185507607035956) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321435) (lf 1044959917515800588) (lf 15101321435) (lf 15101321435)) (node (lf 9445881521099197104318) (lf 8560117995003019984918) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1237127) (lf 3309873) (lf 1153025969352065062) (lf 1237127)) (node (lf 11879653543) (lf 1135020364117164039) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 9298239977124063477814) (lf 15638143177) (lf 15638143177)) (node (lf 108807456308923179341512744) (lf 140754334023716) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288473613) (lf 3539301) (lf 8560181070686570725444) (lf 3288473613)) (node (lf 7583703057) (lf 1135039056553410672) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 8486511192379956658252) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1022439175163199568) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458905) (lf 1008900883591462956) (lf 12416458905) (lf 12416458905)) (node (lf 101717107859607) (lf 1008900881242652716) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577519767) (lf 1080987063388242016) (lf 16577519767) (lf 16577519767)) (node (lf 16913440948) (lf 8191291195521168441358) (lf 16913440948) (lf 16913440948))) (node (node (lf 999903581619568782) (lf 100064618807350) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 17114325179) (lf 1008905280631341108) (lf 17114325179) (lf 17114325179)) (node (lf 6510338137) (lf 1022439170734014478) (lf 6510338137) (lf 6510338137)) (node (lf 3260675) (lf 1153018271965249562) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646725) (lf 3522875) (lf 7969876242132420296752) (lf 1646725)) (node (lf 12550774955) (lf 119855693889626) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 8486430117691059191866) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 1022435874480783408) (lf 909355) (lf 909355))) (node (node (lf 1204243) (lf 3457393) (lf 1153043564356943952) (lf 1204243)) (node (lf 3959840787) (lf 8043591158634331406380) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573321) (lf 9372026965513663807564) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419347153) (lf 1153003977374351372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12550627467) (lf 819754097153851444) (lf 12550627467) (lf 12550627467)) (node (lf 3825639449) (lf 9372080991117006307372) (lf 3825639449) (lf 3825639449)) (node (lf 6376087627) (lf 131949449314404) (lf 6376087627) (lf 6376087627)) (node (lf 13872496543863466164312) (lf 6789149498030877360148) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87650737709102135901454371) (lf 1035930177802911802) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13356277955) (lf 9372080995515052818484) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441489) (lf 140752723279892) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244301) (lf 846773497706709024) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244315) (lf 1153049058693939232) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 981896878013235276) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736542807803314182) (lf 927841585507975222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076773038304280612) (lf 124807187480602) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624369291) (lf 3490127) (lf 7969876246530466807864) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 1144037459110920197) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 102262635266106) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941613) (lf 140749837393976) (lf 1941613) (lf 1941613))) (node (node (lf 10256632912558071889926) (lf 3441021) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916265447589) (lf 8264979109117012951084) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794259) (lf 1080977168320561230) (lf 1794259) (lf 1794259)) (node (lf 2023669) (lf 1153043559793541132) (lf 2023669) (lf 2023669))) (node (node (lf 87971266199692) (lf 1080962875541815348) (lf 87971266199692) (lf 87971266199692)) (node (lf 94905178124557991190806554) (lf 9297996781644673400884) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567320846489043020) (lf 1022405085738827788) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 1139548161054703804) (lf 1153035863748902932) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 303109) (lf 3227943) (lf 1153030367264423972) (lf 303109)) (node (lf 1384489) (lf 1144026463994478599) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 9298167919530025418806) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755045) (lf 140748226584608) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1216014781417381894) (lf 3162463) (lf 1044949475376562256) (lf 1216014781417381894)) (node (lf 12819161231) (lf 139646433263621) (lf 12819161231) (lf 12819161231)) (node (lf 122609573945543) (lf 8486430127586663841868) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906480301) (lf 1022425980218163268) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797333) (lf 819749699107340332) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930775) (lf 8043708252224643252268) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564352199) (lf 1144034160576069722) (lf 14564352199) (lf 14564352199)) (node (lf 2007157) (lf 8191147080333092323342) (lf 2007157) (lf 2007157))) (node (node (lf 12819062935) (lf 981884783251111990) (lf 12819062935) (lf 12819062935)) (node (lf 16980091061) (lf 9298086853637220974644) (lf 16980091061) (lf 16980091061)) (node (lf 15101321423) (lf 1022399588314824718) (lf 15101321423) (lf 15101321423)) (node (lf 141304358904033) (lf 1153025968278323222) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 204817) (lf 3473717) (lf 7231952435987167510576) (lf 204817)) (node (lf 12416524453) (lf 1008926169741606917) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 9372080996614564446262) (lf 6107537483) (lf 6107537483)) (node (lf 131957033582792) (lf 1022425978204897318) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5436219409) (lf 3457383) (lf 8560226106682844512324) (lf 5436219409)) (node (lf 16174686381) (lf 1144046255808168048) (lf 16174686381) (lf 16174686381)) (node (lf 44535523155985) (lf 9371954907919625748556) (lf 44535523155985) (lf 44535523155985)) (node (lf 2089199) (lf 1044959922616074328) (lf 2089199) (lf 2089199))) (node (node (lf 1269787) (lf 1080958476085460997) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1035922479141126188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004269683425430) (lf 1035951067651424352) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8121147447) (lf 1153049057485979662) (lf 8121147447) (lf 8121147447))) (node (node (lf 6509830169) (lf 1144014369836744758) (lf 6509830169) (lf 6509830169)) (node (lf 2089151) (lf 1080962874132430900) (lf 2089151) (lf 2089151)) (node (lf 53332690018337) (lf 1022401787740766228) (lf 53332690018337) (lf 53332690018337)) (node (lf 3449251) (lf 8560117997202043240474) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384601) (lf 3440961) (lf 8191291214212866113584) (lf 1384601)) (node (lf 12550758563) (lf 1135026961187028999) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921869) (lf 9371873833230728282170) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133264657432618) (lf 140749300523056) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8855247897879028072492) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 8265123242996786741326) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 7674566187574735667212) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698111123) (lf 918833288956182580) (lf 14698111123) (lf 14698111123)) (node (lf 101717107974313) (lf 8043600170231632674868) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825607806998102042) (lf 139646433427556) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1024123) (lf 846777894947979284) (lf 1024123) (lf 1024123))) (node (node (lf 11476983971) (lf 1080966172666970119) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 8264979114614571089974) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564909264) (lf 1022407285433204758) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211535) (lf 7674674284960909033504) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 8560081973902582349860) (lf 1138823)) (node (lf 10847144904496058220550) (lf 112159246549068) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165251) (lf 9371873831031705026614) (lf 13893165251) (lf 13893165251)) (node (lf 57731273252903) (lf 1022407286104293408) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797105876965343236) (lf 3260753) (lf 7674737348549831868472) (lf 9887797105876965343236)) (node (lf 8707709974640019669132) (lf 126452763508836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784587) (lf 1035930176930496570) (lf 52232238784587) (lf 52232238784587)) (node (lf 7584194605) (lf 124807858847814) (lf 7584194605) (lf 7584194605))) (node (node (lf 12282175639) (lf 3359103) (lf 12282175639) (lf 12282175639)) (node (lf 134702591025317) (lf 837764096744439852) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569875) (lf 1144027563506466894) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 8191029986742780477454) (lf 2007219) (lf 2007219))) (node (node (lf 103364831641740) (lf 98964099989511) (lf 103364831641740) (lf 103364831641740)) (node (lf 9224227824150620029082) (lf 8265060178308352278580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701903) (lf 1022418279878557708) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544902529086) (lf 1153009475603660822) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3375405) (lf 1153049058962374692) (lf 1351813)) (node (lf 7046766631) (lf 113258623959118) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 100063612010550) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755017) (lf 1022418281489170468) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13892706443) (lf 3318163) (lf 140753059151976) (lf 13892706443)) (node (lf 1071953479747289230) (lf 1080990363332509798) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967695) (lf 9371873843126332932172) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 1044959921273897028) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972959257) (lf 918828890909671468) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 9298086849239174463532) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054487) (lf 9371981937213971415130) (lf 14967054487) (lf 14967054487)) (node (lf 8121131061) (lf 7674674275065304383502) (lf 8121131061) (lf 8121131061))) (node (node (lf 14966841499) (lf 100062269456391) (lf 14966841499) (lf 14966841499)) (node (lf 4228341815) (lf 8486484157588052852788) (lf 4228341815) (lf 4228341815)) (node (lf 140202699612367) (lf 1022408384407977998) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304291885280) (lf 8191291199919214952470) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 79791760605869320014184452) (lf 3424567) (lf 1153022671488221232) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 119855693725786) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 8486421110491804434490) (lf 6107521035) (lf 6107521035)) (node (lf 1080992019110232232) (lf 140752723427366) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14026940559) (lf 3391851) (lf 1153043563551637572) (lf 14026940559)) (node (lf 132503030833297) (lf 139647037456504) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553310987325458780586000) (lf 1135019264605716556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 140754334498910) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1270064574753816586) (lf 94566053412869) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9076653868811560468630) (lf 1144008871808630828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 9298240000213807661152) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 6789095454835348815892) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319057) (lf 918836587625283642) (lf 1319057) (lf 1319057)) (node (lf 3825606689) (lf 8855473082258443518004) (lf 3825606689) (lf 3825606689)) (node (lf 6510223393) (lf 1022413882368851988) (lf 6510223393) (lf 6510223393)) (node (lf 3178761) (lf 1153025968546758682) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138699) (lf 3547567) (lf 1153049059767681072) (lf 1138699)) (node (lf 11068532859376786292772) (lf 1144034160575987719) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436448781) (lf 8855419042361449857082) (lf 5436448781) (lf 5436448781)) (node (lf 1941707) (lf 103366442049592) (lf 1941707) (lf 1941707))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 6863008545114027376684) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353737) (lf 981897976518230094) (lf 132506252353737) (lf 132506252353737)) (node (lf 8892402629997261095088) (lf 1153018271025725452) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 120409073868947) (lf 981883683739484212) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717040857240) (lf 8855256909476329340980) (lf 101717040857240) (lf 101717040857240)) (node (lf 1126020317460381850) (lf 9372026979807314968678) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072827) (lf 7969822183543728963604) (lf 2072827) (lf 2072827))) (node (node (lf 29140078370853) (lf 102262634921991) (lf 29140078370853) (lf 29140078370853)) (node (lf 6778593349) (lf 9297996782744185028662) (lf 6778593349) (lf 6778593349)) (node (lf 9445746397715736690848) (lf 124807187447830) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178773) (lf 972880884343177248) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 1153029267484344352) (lf 155655)) (node (lf 88255274414891845003001860) (lf 1135009369739460666) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 109964384813188) (lf 8486421108292781178934) (lf 109964384813188) (lf 109964384813188)) (node (lf 811043) (lf 1044959918186889238) (lf 811043) (lf 811043))) (node (node (lf 2885804043) (lf 3260743) (lf 999902483718062136) (lf 2885804043)) (node (lf 103915728511141) (lf 1080987064931844192) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 8486511182484352008250) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 972878681226281016) (lf 1958059) (lf 1958059))) (node (node (lf 3556941843) (lf 3473785) (lf 3556941843) (lf 3556941843)) (node (lf 11363716797751741530148) (lf 8855256905078282829868) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8855446076609906966672) (lf 9371954909019137376334) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958515) (lf 1153025967607234572) (lf 958515) (lf 958515))) (node (node (lf 12684845205) (lf 1008905279020367879) (lf 12684845205) (lf 12684845205)) (node (lf 34638576115755) (lf 7600896326860307644468) (lf 34638576115755) (lf 34638576115755)) (node (lf 745549) (lf 1144046255204139120) (lf 745549) (lf 745549)) (node (lf 1711436586065756268) (lf 882808890990297108) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335443) (lf 3178789) (lf 8560118002699601379364) (lf 1335443)) (node (lf 12282306727) (lf 112159112495180) (lf 12282306727) (lf 12282306727)) (node (lf 4899528773) (lf 981884782378696758) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 1022421579755667488) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11611021453) (lf 3342681) (lf 1153040264211398712) (lf 11611021453)) (node (lf 12819243175) (lf 8053882885) (lf 12819243175) (lf 12819243175)) (node (lf 52232104501263) (lf 9372026955618059157562) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 17181925564) (lf 8389500973) (lf 8389500973))) (node (node (lf 12282159251) (lf 3506559) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424759972) (lf 8265060173910305767468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 679957) (lf 1008926171352268890) (lf 679957) (lf 679957)) (node (lf 2056419) (lf 6789122473134578204686) (lf 2056419) (lf 2056419))) (node (node (lf 10805764239) (lf 1144013270459334708) (lf 10805764239) (lf 10805764239)) (node (lf 12685107381) (lf 9298077846437966217268) (lf 12685107381) (lf 12685107381)) (node (lf 15101321435) (lf 1022431474018287628) (lf 15101321435) (lf 15101321435)) (node (lf 9445881521099734106334) (lf 1153018271696814102) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 319495) (lf 3522861) (lf 8560118003799113007142) (lf 319495)) (node (lf 7046832169) (lf 113258624122958) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 9298194941127789690934) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 1022435873675477028) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473615) (lf 3424613) (lf 1153043563148984382) (lf 3288473615)) (node (lf 3288703017) (lf 1144040758115811430) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 9298140910026889052236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114734831) (lf 1044959921408114758) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563877015) (lf 981879282806915079) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407757334) (lf 981879284820557868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14161600663) (lf 1144034160576233562) (lf 14161600663) (lf 14161600663)) (node (lf 7852564533) (lf 1153025967741452302) (lf 7852564533) (lf 7852564533))) (node (node (lf 855771900466610318) (lf 1080963973643681799) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12819325111) (lf 1008905279289163828) (lf 12819325111) (lf 12819325111)) (node (lf 2089183) (lf 1022425976594284558) (lf 2089183) (lf 2089183)) (node (lf 3187075) (lf 6789122479731647971354) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1187973) (lf 3440955) (lf 140750106263600) (lf 1187973)) (node (lf 10994520700901422022666) (lf 1080983766262743130) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893198019) (lf 8043708259921224646714) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 1022424879364341808) (lf 892971) (lf 892971))) (node (node (lf 14027071633) (lf 3375473) (lf 1153043563685855302) (lf 14027071633)) (node (lf 3959873587) (lf 6715425585324827770924) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 9371981929517390020684) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363537) (lf 1152999579327774732) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1532059) (lf 1135001673158066220) (lf 1532059) (lf 1532059)) (node (lf 3825655833) (lf 9372026947921477763116) (lf 3825655833) (lf 3825655833)) (node (lf 15101272217) (lf 126451891093604) (lf 15101272217) (lf 15101272217)) (node (lf 2023607) (lf 6789140490831622602772) (lf 2023607) (lf 2023607))) (node (node (lf 1335331) (lf 1008908580172857402) (lf 1335331) (lf 1335331)) (node (lf 175925618933792) (lf 9372026952319524274228) (lf 175925618933792) (lf 175925618933792)) (node (lf 141302345490641) (lf 1022431474555158548) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326217) (lf 1153049058291286042) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3326231) (lf 1153035864554209312) (lf 286739)) (node (lf 6641602578041397330052) (lf 981896874993221637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630151028807) (lf 9371864823832450269238) (lf 56630151028807) (lf 56630151028807)) (node (lf 64328477483045) (lf 1022407285701640218) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 13624254603) (lf 3457357) (lf 7674701319752812838968) (lf 13624254603)) (node (lf 103915460010125) (lf 1135030260326170720) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 9371954898024021098554) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056363) (lf 1044959920468590648) (lf 2056363) (lf 2056363))) (node (node (lf 12147957909) (lf 3375485) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 7527109346167288709164) (lf 101716973740181) (lf 101716973740181)) (node (lf 745555) (lf 1144027563506303054) (lf 745555) (lf 745555)) (node (lf 811059) (lf 1153030365653811212) (lf 811059) (lf 811059))) (node (node (lf 12684894349) (lf 98962757812231) (lf 12684894349) (lf 12684894349)) (node (lf 11585104751532957909018) (lf 8486340042399976734772) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1024097) (lf 1022398488668962828) (lf 1024097) (lf 1024097)) (node (lf 9445872513900345131196) (lf 8191237155624174780436) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3309861) (lf 140750106165284) (lf 1089541)) (node (lf 127005875298467) (lf 1135019265344110668) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416069) (lf 8486511180285328752694) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 1022435873407041568) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 3490139) (lf 972885284268736580) (lf 1171471)) (node (lf 16040468623) (lf 138547391594596) (lf 16040468623) (lf 16040468623)) (node (lf 114912858300615) (lf 8043708269816829296716) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177901) (lf 140750239850558) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214797335) (lf 8926461959) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424645268) (lf 918828890037256236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973254165) (lf 1080983764853358682) (lf 5973254165) (lf 5973254165)) (node (lf 1859763) (lf 1153011674090078222) (lf 1859763) (lf 1859763))) (node (node (lf 14966595727) (lf 918834388602028086) (lf 14966595727) (lf 14966595727)) (node (lf 16980091067) (lf 8486430114392524308532) (lf 16980091067) (lf 16980091067)) (node (lf 15101321423) (lf 140752723214348) (lf 15101321423) (lf 15101321423)) (node (lf 9408965512754617893054) (lf 1153022669743390742) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1368199) (lf 3375413) (lf 1153030367398641702) (lf 1368199)) (node (lf 12416524455) (lf 1135020364855738446) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 9372026953419035902006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 1022413883576811558) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957261) (lf 3359079) (lf 1153030369411907652) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 1144046255204073477) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523156041) (lf 8855446073854818779212) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 1044959922079203408) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942553) (lf 94566926286892) (lf 14563942553) (lf 14563942553)) (node (lf 100617327796375) (lf 1008900882584829996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621060294) (lf 123153356193888) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2023543) (lf 1153035863346249742) (lf 2023543) (lf 2023543))) (node (node (lf 999903581619536014) (lf 1135007170581987382) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1564855) (lf 9298167918430513791028) (lf 1564855) (lf 1564855)) (node (lf 6510338129) (lf 1044959917650018318) (lf 6510338129) (lf 6510338129)) (node (lf 3293443) (lf 846777895350632474) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253521) (lf 3350935) (lf 1153029268558086192) (lf 1253521)) (node (lf 1400995) (lf 119855828107354) (lf 1400995) (lf 1400995)) (node (lf 14698504331) (lf 8855364999165921312826) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 1044959919931719728) (lf 811083) (lf 811083))) (node (node (lf 1543675923) (lf 3482023) (lf 1153049061915164752) (lf 1543675923)) (node (lf 12282405043) (lf 8264952087519248678956) (lf 12282405043) (lf 12282405043)) (node (lf 132505178595529) (lf 1135019264605880396) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057660081) (lf 6493947545257412608012) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111115) (lf 819754097288069172) (lf 14698111115) (lf 14698111115)) (node (lf 8120639541) (lf 6863008549512073887796) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 1135039055815114852) (lf 6376087579) (lf 6376087579)) (node (lf 13872496543863466164280) (lf 6789194534027151147028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11208532131) (lf 1035930177937129530) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 7527109351664846848054) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 140754333892628) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260685) (lf 7674638256163890004000) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1153012775078117412) (lf 1204357)) (node (lf 810742502202318980) (lf 1008918475777507404) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027736546106405347334) (lf 8855364996966898057270) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076771388835266596) (lf 1022424877887946778) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7453250302387237781643) (lf 3178833) (lf 8191237175415384080440) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 1144037459580928096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027648652) (lf 1135009369001066554) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194661) (lf 140754334187576) (lf 7584194661) (lf 7584194661))) (node (node (lf 1252013892092182534) (lf 3473789) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916265447573) (lf 837764095402262572) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728707) (lf 9298239990318203011150) (lf 1728707) (lf 1728707)) (node (lf 2056437) (lf 1153049057351761932) (lf 2056437) (lf 2056437))) (node (node (lf 103364831690900) (lf 1080962875676033076) (lf 103364831690900) (lf 103364831690900)) (node (lf 105016045559979) (lf 9371783757939645825076) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 1022407284762116108) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1153040261795479572) (lf 2089087) (lf 2089087)))) (node (node (node (lf 565253) (lf 3309863) (lf 1153035864822644772) (lf 565253)) (node (lf 2751782949) (lf 1144026464598868044) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 9371954895824997842998) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642343) (lf 140752723378208) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187983) (lf 3211615) (lf 140751448539216) (lf 1187983)) (node (lf 16040583311) (lf 139646903238756) (lf 16040583311) (lf 16040583311)) (node (lf 114912858267791) (lf 8855365009061525962828) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 1022431477776384068) (lf 1957999) (lf 1957999))) (node (node (lf 3825410069) (lf 819749699241558060) (lf 3825410069) (lf 3825410069)) (node (lf 65425170178103) (lf 8265069181109560524844) (lf 65425170178103) (lf 65425170178103)) (node (lf 14564352151) (lf 8855473103149164445786) (lf 14564352151) (lf 14564352151)) (node (lf 8389599349) (lf 1153018271159943182) (lf 8389599349) (lf 8389599349))) (node (node (lf 14966546583) (lf 981884783385329718) (lf 14966546583) (lf 14966546583)) (node (lf 16980091053) (lf 9371873829932193398836) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 1022401787338113038) (lf 17114603743) (lf 17114603743)) (node (lf 141304224686305) (lf 1153029266813255702) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 335889) (lf 3522869) (lf 7674674293757002055728) (lf 335889)) (node (lf 15637749925) (lf 1008926172224684122) (lf 15637749925) (lf 15637749925)) (node (lf 5302214723) (lf 8043699252721969889338) (lf 5302214723) (lf 5302214723)) (node (lf 131957033582760) (lf 1022431475763118118) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9731956877) (lf 3309929) (lf 1153035866970128452) (lf 9731956877)) (node (lf 16174686377) (lf 138547391594616) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192783) (lf 1035940071327170636) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958095) (lf 140752723837016) (lf 1958095) (lf 1958095))) (node (node (lf 50031738707987) (lf 1080958477495304236) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 1080958476085919788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568620961942) (lf 9298194964217533874272) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 8523800679) (lf 6789077440436839301140) (lf 8523800679) (lf 8523800679))) (node (node (lf 6509830161) (lf 1144014369366392839) (lf 6509830161) (lf 6509830161)) (node (lf 4228325425) (lf 98964100382772) (lf 4228325425) (lf 4228325425)) (node (lf 53332689952801) (lf 1022405086275698708) (lf 53332689952801) (lf 53332689952801)) (node (lf 3514795) (lf 1153022670011826202) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646745) (lf 3473729) (lf 1153035865627951152) (lf 1646745)) (node (lf 12550758539) (lf 1135026961925505114) (lf 12550758539) (lf 12550758539)) (node (lf 5436448837) (lf 8265123232001670463546) (lf 5436448837) (lf 5436448837)) (node (lf 1958125) (lf 140754334122032) (lf 1958125) (lf 1958125))) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 810742498980167724) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353741) (lf 981897975176052814) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419117745) (lf 1153009474932572172) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12550627467) (lf 927840488210939956) (lf 12550627467) (lf 12550627467)) (node (lf 101717107974297) (lf 8264961099116549947444) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967331868874) (lf 1144052852273938532) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1040507) (lf 7010591491709087449108) (lf 1040507) (lf 1040507))) (node (node (lf 12013854883) (lf 1080966174210916410) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 837769592960401462) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976446263456) (lf 1022408384944848918) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244303) (lf 8191183119025716002848) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 1153018272636338212) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1035940073407561804) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777987) (lf 8265123229802647207990) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563847118798918) (lf 1022408385615937568) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797121270128132100) (lf 3342673) (lf 8191246182614638837816) (lf 9887797121270128132100)) (node (lf 8707709976289488437388) (lf 126450683117575) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 9298194943326812946490) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 124808529936464) (lf 8389501029) (lf 8389501029))) (node (node (lf 1253527) (lf 3383707) (lf 1253527) (lf 1253527)) (node (lf 134702591025301) (lf 9297996777246626889772) (lf 134702591025301) (lf 134702591025301)) (node (lf 729171) (lf 9372081009808703979598) (lf 729171) (lf 729171)) (node (lf 2056439) (lf 1153003977508569102) (lf 2056439) (lf 2056439))) (node (node (lf 10805797015) (lf 98965107179572) (lf 10805797015) (lf 10805797015)) (node (lf 9224227824150619963546) (lf 918833286741590068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 124807187365900) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902398014) (lf 846767999477399574) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1613957) (lf 3391789) (lf 6789194543922755797030) (lf 1613957)) (node (lf 3288670245) (lf 1035941172919189582) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1135007169977810998) (lf 14564270279) (lf 14564270279)) (node (lf 66527500754985) (lf 124807187562532) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695887) (lf 3342687) (lf 1153029269497610302) (lf 1695887)) (node (lf 1071961176731369614) (lf 1080990361923141639) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122609439662223) (lf 8265123241897275113548) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735143) (lf 140752723673156) (lf 8523735143) (lf 8523735143))) (node (node (lf 5973155865) (lf 918828891043889196) (lf 5973155865) (lf 5973155865)) (node (lf 65425170161703) (lf 9371873825534146887724) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577667271) (lf 1080983765390327898) (lf 16577667271) (lf 16577667271)) (node (lf 8389566565) (lf 8191183109130111352846) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819030159) (lf 1035927978779656246) (lf 12819030159) (lf 12819030159)) (node (lf 8523341883) (lf 8855419039062914973748) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 1022413881966198798) (lf 14967070927) (lf 14967070927)) (node (lf 1157564759124345056) (lf 1153035863883120662) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1187975) (lf 3178809) (lf 855787295105073200) (lf 1187975)) (node (lf 1400875) (lf 119855827943514) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 8855355991966666555450) (lf 13893214411) (lf 13893214411)) (node (lf 131957033337000) (lf 1022418282294476848) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 10805715085) (lf 3457387) (lf 1153049061109858372) (lf 10805715085)) (node (lf 1080961228892078224) (lf 1144052852273938437) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901283135817486237712) (lf 1144026463994675276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 140753059471464) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1270064576834265106) (lf 94566926450732) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1515577) (lf 8855473077860397006892) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 9372026976508780085344) (lf 8120901705) (lf 8120901705)) (node (lf 2089207) (lf 1153006176934510612) (lf 2089207) (lf 2089207))) (node (node (lf 1843361) (lf 927843786880041018) (lf 1843361) (lf 1843361)) (node (lf 175926021652528) (lf 1035926878395613236) (lf 175926021652528) (lf 175926021652528)) (node (lf 53332287299617) (lf 1022418280415428628) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 1153029267081691162) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006739467) (lf 3195205) (lf 855787295641944120) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 1144034161180262490) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5167947789) (lf 981886981401952314) (lf 5167947789) (lf 5167947789)) (node (lf 1941675) (lf 855785090914435128) (lf 1941675) (lf 1941675))) (node (node (lf 12013756563) (lf 3375481) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 7527091331768779194412) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353681) (lf 9298140911126400680014) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107209818288) (lf 7231952416195958210572) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805797013) (lf 981883680853491719) (lf 10805797013) (lf 10805797013)) (node (lf 833265998702641304) (lf 819754096281436212) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956382669815962) (lf 1135033558257041510) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089211) (lf 8191183112428646236180) (lf 2089211) (lf 2089211))) (node (node (lf 55528894308389) (lf 102263642062906) (lf 55528894308389) (lf 55528894308389)) (node (lf 6778626117) (lf 9371783759039157452854) (lf 6778626117) (lf 6778626117)) (node (lf 1153045214162190496) (lf 1022424877619511318) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195157) (lf 999902482107449376) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155659) (lf 3227927) (lf 8191246169420499304480) (lf 155659)) (node (lf 99517145063587) (lf 1144016568860000314) (lf 99517145063587) (lf 99517145063587)) (node (lf 112163408068740) (lf 8855355989767643299894) (lf 112163408068740) (lf 112163408068740)) (node (lf 1892579) (lf 140752723296278) (lf 1892579) (lf 1892579))) (node (node (lf 5033385995) (lf 3293511) (lf 1044938479991849016) (lf 5033385995)) (node (lf 97318390243469) (lf 123154228772960) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 8855446063959214129210) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 1022435875017654328) (lf 1859787) (lf 1859787))) (node (node (lf 3556974613) (lf 3539321) (lf 3556974613) (lf 3556974613)) (node (lf 11363716797751741530132) (lf 819749698234925100) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8855446076609906933904) (lf 1035941170838798414) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1007735) (lf 7969876222341210996748) (lf 1007735) (lf 1007735))) (node (node (lf 12684845197) (lf 1008905281637974068) (lf 12684845197) (lf 12684845197)) (node (lf 34638576050203) (lf 8043618184630142189620) (lf 34638576050203) (lf 34638576050203)) (node (lf 1024091) (lf 9372081028500401651824) (lf 1024091) (lf 1024091)) (node (lf 141304224719037) (lf 972880883537870868) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597587) (lf 3195173) (lf 1153022670682914852) (lf 1597587)) (node (lf 127005875314855) (lf 112158239719431) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416071) (lf 9298140897932261146678) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 1022424878290599968) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13758505101) (lf 3391835) (lf 1153043562746331192) (lf 13758505101)) (node (lf 11879637135) (lf 8926462052) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465414) (lf 1135009369001230394) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 1022424880303865918) (lf 7315497005) (lf 7315497005))) (node (node (lf 1499287) (lf 3539327) (lf 1499287) (lf 1499287)) (node (lf 9002857885867424759956) (lf 918828888695078956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5570600981) (lf 9298167939321234718810) (lf 5570600981) (lf 5570600981)) (node (lf 2056403) (lf 7674566188674247294990) (lf 2056403) (lf 2056403))) (node (node (lf 12819112087) (lf 837769595174993974) (lf 12819112087) (lf 12819112087)) (node (lf 139100906021045) (lf 9371864822732938641460) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025195727) (lf 1022435872064864268) (lf 123710025195727) (lf 123710025195727)) (node (lf 9445881521099734106302) (lf 846777895082197014) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 581639) (lf 3244337) (lf 855787294433984550) (lf 581639)) (node (lf 7046897705) (lf 113258758340686) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 9371981917422762115126) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738601) (lf 1044959919126413348) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957263) (lf 3457381) (lf 1153049060707205182) (lf 5435957263)) (node (lf 3288702993) (lf 1144040758250029158) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 9371927886321861476428) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194319) (lf 140752723689542) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416393365) (lf 981879285827190828) (lf 12416393365) (lf 12416393365)) (node (lf 101717107957927) (lf 9298140892434703007788) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966907031) (lf 9372081016405773746266) (lf 14966907031) (lf 14966907031)) (node (lf 958517) (lf 1153029266276384782) (lf 958517) (lf 958517))) (node (node (lf 999887088542466190) (lf 100064484589622) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1564859) (lf 8486511179185817124916) (lf 1564859) (lf 1564859)) (node (lf 17114587343) (lf 1022431474152505358) (lf 17114587343) (lf 17114587343)) (node (lf 3195139) (lf 846764701210902554) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253509) (lf 3473723) (lf 7674701315354766327856) (lf 1253509)) (node (lf 1417387) (lf 1080983764853276679) (lf 1417387) (lf 1417387)) (node (lf 14698537163) (lf 8265069188806141919290) (lf 14698537163) (lf 14698537163)) (node (lf 909411) (lf 1022425978875985968) (lf 909411) (lf 909411))) (node (node (lf 14027202705) (lf 3408241) (lf 1153049061244076102) (lf 14027202705)) (node (lf 3691405347) (lf 6862999537914772619308) (lf 3691405347) (lf 3691405347)) (node (lf 132505178595533) (lf 1080976068808933452) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347177) (lf 8191020978444014092300) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1794203) (lf 1144008872278605868) (lf 1794203) (lf 1794203)) (node (lf 8120639543) (lf 1135001672419835948) (lf 8120639543) (lf 8120639543)) (node (lf 123159866572952) (lf 1135033558256894052) (lf 123159866572952) (lf 123159866572952)) (node (lf 66528440295481) (lf 846766899831537684) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2617548835) (lf 102263507681338) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1135006070466347060) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 1022435872601735188) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178765) (lf 8191093047033168429088) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3162395) (lf 1153040262600785952) (lf 548883)) (node (lf 774711505958748292) (lf 981896877879017548) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12027628456416746422278) (lf 8043708257722201391158) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731139018789) (lf 1022413882771505178) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403045515) (lf 3408207) (lf 7969849224932702535736) (lf 10403045515)) (node (lf 130303739076749) (lf 1135030259721961479) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1035930175722520634) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 140749837197368) (lf 1663147) (lf 1663147))) (node (node (lf 810731505810817156) (lf 3391869) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 7600896322462261133356) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586627) (lf 8855473096552094679118) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 1153035863212032012) (lf 679987) (lf 679987))) (node (node (lf 12684796045) (lf 1035926879268028468) (lf 12684796045) (lf 12684796045)) (node (lf 11585104751532957843482) (lf 8855274923874838855732) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389402701) (lf 1022399588180606988) (lf 8389402701) (lf 8389402701)) (node (lf 1153060609606975676) (lf 1153029266679037972) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 106501) (lf 3162407) (lf 1153025969217847332) (lf 106501)) (node (lf 15503646887) (lf 1144026463994478597) (lf 15503646887) (lf 15503646887)) (node (lf 5973286981) (lf 8855446061760190873654) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 1022439171941974048) (lf 1908841) (lf 1908841))) (node (node (lf 1215980696489771014) (lf 3539291) (lf 140750643232836) (lf 1215980696489771014)) (node (lf 11476983951) (lf 138546787418119) (lf 11476983951) (lf 11476983951)) (node (lf 122609573945547) (lf 8265069198701746569292) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484301) (lf 140752723623998) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410071) (lf 810742499852582956) (lf 3825410071) (lf 3825410071)) (node (lf 1499191) (lf 9298077842039919706156) (lf 1499191) (lf 1499191)) (node (lf 958533) (lf 119854821310554) (lf 958533) (lf 958533)) (node (lf 1728691) (lf 1153012773601722382) (lf 1728691) (lf 1728691))) (node (node (lf 14966841505) (lf 927841587722567734) (lf 14966841505) (lf 14966841505)) (node (lf 12685058221) (lf 8855364995867386429492) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 140754333827084) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002353) (lf 855787293360242710) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1630343) (lf 3391797) (lf 1153035864956862502) (lf 1630343)) (node (lf 15637749927) (lf 1144027563976278094) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1135007169977974838) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 124807187578918) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288604689) (lf 3408231) (lf 7969930296323065118788) (lf 3288604689)) (node (lf 11879686313) (lf 1144046255673950320) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412365) (lf 1008918474770874444) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 140751447810128) (lf 1958119) (lf 1958119))) (node (node (lf 14564139161) (lf 94567060504620) (lf 14564139161) (lf 14564139161)) (node (lf 105015642742935) (lf 9298167914032467279916) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878626533526) (lf 1144037459110953056) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 8523817079) (lf 1153040261392826382) (lf 8523817079) (lf 8523817079))) (node (node (lf 999903581216882830) (lf 1135007170716205110) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 17114325175) (lf 9371954894725486215220) (lf 17114325175) (lf 17114325175)) (node (lf 6510338081) (lf 140752723230734) (lf 6510338081) (lf 6510338081)) (node (lf 3326211) (lf 7674674281662374150170) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384593) (lf 3375425) (lf 8191246178216592326704) (lf 1384593)) (node (lf 1532075) (lf 1135026961187028997) (lf 1532075) (lf 1532075)) (node (lf 1679437) (lf 927843785873408058) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 140749300326448) (lf 811051) (lf 811051))) (node (node (lf 1812111379) (lf 3539313) (lf 1153043564893814872) (lf 1812111379)) (node (lf 12550840499) (lf 810742497637990444) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353743) (lf 1144026463994839116) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419314385) (lf 1153006176397639692) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14698373275) (lf 837768495663366196) (lf 14698373275) (lf 14698373275)) (node (lf 8120639529) (lf 7527091336166825705524) (lf 8120639529) (lf 8120639529)) (node (lf 6107521051) (lf 1144046255204073572) (lf 6107521051) (lf 6107521051)) (node (lf 13872496543863466033208) (lf 846773496901402644) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476967587) (lf 1080966172666970117) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 7600896327959819272246) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441441) (lf 1022401787874983958) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326221) (lf 1153018272367902752) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 6789194542823244169252) (lf 1335429)) (node (lf 1368103) (lf 112159112331340) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 927841586850152502) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 1022435873004388378) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3211601) (lf 8560172056890246201400) (lf 1155085)) (node (lf 8707655931444491223180) (lf 1144037459110920199) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1144016568390025274) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 124807321976894) (lf 8389533805) (lf 8389533805))) (node (node (lf 1252030384833748998) (lf 3506557) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 134702859493557) (lf 8486340038001930223660) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728659) (lf 9372026966613175435342) (lf 1728659) (lf 1728659)) (node (lf 2007267) (lf 6789068429939049660430) (lf 2007267) (lf 2007267))) (node (node (lf 103364831690892) (lf 98964099989509) (lf 103364831690892) (lf 103364831690892)) (node (lf 105016045559963) (lf 7600977391653600460852) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034767) (lf 1022408384273760268) (lf 53332690034767) (lf 53332690034767)) (node (lf 69826975096895) (lf 1153043560330412052) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1155205) (lf 3326247) (lf 1153040262869221412) (lf 1155205)) (node (lf 3288670247) (lf 981897977524863054) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 1035927976699265078) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243913) (lf 1022408385884373028) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13892722831) (lf 3244383) (lf 140751985410136) (lf 13892722831)) (node (lf 855780697633505422) (lf 139646433263623) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131406606508239) (lf 927853681478058060) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584211047) (lf 1022435875822960708) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893717) (lf 837764097616855084) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 8855364991469339918380) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967054535) (lf 1035947769116541018) (lf 14967054535) (lf 14967054535)) (node (lf 8121131109) (lf 846777894545326094) (lf 8121131109) (lf 8121131109))) (node (node (lf 12819062927) (lf 100062269456389) (lf 12819062927) (lf 12819062927)) (node (lf 1135011022429913260) (lf 8265123228703135580212) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14967070927) (lf 1022405085873045518) (lf 14967070927) (lf 14967070927)) (node (lf 1157564759124345056) (lf 8191246163922941165590) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 598033) (lf 3359031) (lf 7969822198936891752496) (lf 598033)) (node (lf 12416589993) (lf 1008926169741606919) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 8265060181606887161914) (lf 6107553867) (lf 6107553867)) (node (lf 1080992019110232232) (lf 1022435873809694758) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10805715087) (lf 3342697) (lf 8191327254005001420868) (lf 10805715087)) (node (lf 16174686353) (lf 138547525812344) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434513) (lf 1080976068271964236) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 1044959923018727518) (lf 1974385) (lf 1974385))) (node (node (lf 50031738707979) (lf 1080958476085460999) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076626847213796245654) (lf 94566053871660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568218308758) (lf 9371981940512506298464) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8523800631) (lf 1153003977911222292) (lf 8523800631) (lf 8523800631))) (node (node (lf 1297089471455625232) (lf 1144014369970962486) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228325409) (lf 1135006070466183220) (lf 4228325409) (lf 4228325409)) (node (lf 6510288977) (lf 1022407285298987028) (lf 6510288977) (lf 6510288977)) (node (lf 3547567) (lf 855787293628678170) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646761) (lf 3506497) (lf 1153040263674527792) (lf 1646761)) (node (lf 1417261) (lf 1144034160575987717) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 981886980059775034) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941731) (lf 103366441852984) (lf 1941731) (lf 1941731))) (node (node (lf 12013707411) (lf 3473779) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 9297969755648862617644) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 8486484171881704013902) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445818464107210014928) (lf 7231862344203410636812) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14698111115) (lf 927840488345157684) (lf 14698111115) (lf 14698111115)) (node (lf 833265998702641304) (lf 819754094939258932) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126021967331868826) (lf 1080990362460094566) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1007707) (lf 7231952420594004721684) (lf 1007707) (lf 1007707))) (node (node (lf 8338730055520019054755) (lf 102262634921989) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 8855274924974350483510) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 1022413882503069718) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260687) (lf 1153022670414479392) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335431) (lf 3326241) (lf 846777896021721124) (lf 1335431)) (node (lf 10847144912192706764806) (lf 1035940073541779532) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15503843527) (lf 981884781036519478) (lf 15503843527) (lf 15503843527)) (node (lf 108203214782563847118798886) (lf 1022413883174158368) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797121270329483268) (lf 3178841) (lf 1153030368606601272) (lf 9887797121270329483268)) (node (lf 11879669927) (lf 126452897726564) (lf 11879669927) (lf 11879669927)) (node (lf 44535523106831) (lf 9371981919621785370682) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 124809066807384) (lf 7315693645) (lf 7315693645))) (node (node (lf 12282175639) (lf 3408255) (lf 12282175639) (lf 12282175639)) (node (lf 103915996881045) (lf 9371783753541599313964) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973368901) (lf 1008926170010091610) (lf 5973368901) (lf 5973368901)) (node (lf 2023651) (lf 6789095451536813932558) (lf 2023651) (lf 2023651))) (node (node (lf 10805797007) (lf 1135006071070359604) (lf 10805797007) (lf 10805797007)) (node (lf 9224218816401005428890) (lf 8486421107193269551156) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1576312652513886286) (lf 1022421578413490188) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 14093884496544365527102) (lf 7305658333195195957270) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3440941) (lf 8560081975002093977638) (lf 1105927)) (node (lf 3825541157) (lf 1035941173053407310) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1144014369366769718) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642341) (lf 1022421580024102948) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 3514795) (lf 1153030369009254462) (lf 1187857)) (node (lf 1071961176731336846) (lf 126452763656294) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297862) (lf 981896875664425036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 1022431477910601798) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268893333) (lf 927836090298646572) (lf 10268893333) (lf 10268893333)) (node (lf 65424633159703) (lf 8265123224305089069100) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564253847) (lf 9298239996915272777818) (lf 14564253847) (lf 14564253847)) (node (lf 1024117) (lf 8560117990604973473806) (lf 1024117) (lf 1024117))) (node (node (lf 14966513807) (lf 1035927978913873974) (lf 14966513807) (lf 14966513807)) (node (lf 8523341879) (lf 981883682867068980) (lf 8523341879) (lf 8523341879)) (node (lf 17114587355) (lf 1022418280012775438) (lf 17114587355) (lf 17114587355)) (node (lf 141304291786976) (lf 1153040261929697302) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1253511) (lf 3277113) (lf 972880885416919088) (lf 1253511)) (node (lf 3959791659) (lf 1035947769988956250) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 918836586618650682) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 828759096714264624) (lf 909421) (lf 909421))) (node (node (lf 11879456909) (lf 3506539) (lf 8560226107782356140102) (lf 11879456909)) (node (lf 1466419) (lf 1144052852743716988) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 8855473095452583051340) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 5903597691702104670220) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1270064576834265098) (lf 94566053412871) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 3825655861) (lf 1035922480349102124) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 1135030259722158176) (lf 8120901657) (lf 8120901657)) (node (lf 17114783927) (lf 846764700808249364) (lf 17114783927) (lf 17114783927))) (node (node (lf 15100813465) (lf 981886982274367546) (lf 15100813465) (lf 15100813465)) (node (lf 175926021652512) (lf 9371981916323250487348) (lf 175926021652512) (lf 175926021652512)) (node (lf 123710025179345) (lf 124807187431444) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227913) (lf 1153030366593335322) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1812045835) (lf 3227973) (lf 882808893406216248) (lf 1812045835)) (node (lf 11068532857727317475340) (lf 123154228609120) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827885064449117683724) (lf 9298140900131284402234) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958115) (lf 1022421581366280248) (lf 1958115) (lf 1958115))) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 8043600165833586163756) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966728) (lf 9371927887421373104206) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9445818464106941382832) (lf 1153022669072302092) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805797005) (lf 981883683873701940) (lf 10805797005) (lf 10805797005)) (node (lf 101717040758936) (lf 9297978767246163886132) (lf 101717040758936) (lf 101717040758936)) (node (lf 794715) (lf 1144040757646000230) (lf 794715) (lf 794715)) (node (lf 2056411) (lf 8560117993903508357140) (lf 2056411) (lf 2056411))) (node (node (lf 55528894341157) (lf 1135009369000722437) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 7600977392753112088630) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1022425977131155478) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 140750106132512) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p39328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ae3c0916b234a2ec28b5c1650e5e0bf417d83c70b2a1e044ce89990afa2efc2cc8bcb235200ac20d916b017a072c2f684c0a35316541e3899d01760bd417d86d523521324160824b083e08c2232c46908ca00aa8ccd1a122ff1dd43aa86bd0f3545f612c86588c43180c310515f8c0e1b3420f87610c59024e235846d0b2a1e044ce8999012600ac28d857693370f243d34997879e1e9a468c7d911b219ca456c673121a247446c47d58faa22b23e9c911114d05ee23687c48127024c0bd87c588d600aa282c3490a090fce231845f005503fe04983f301fe00aa282c26f0f8a1ae43e98af511a22e8c26886990a0a2efc2ce89970fb2239436f82c31336440e2c48be693370eac3588294932f246c8df45058f0214142ca91c28a0b23445d186990fa62bd435c917d042e45fc4cb915f17aa1ac45f3873d0eea1e144878505237d265e4688ba30d321f1426887d315ea1ae43ba867b237e246c3ec88e5121a1b7c16182950756266a468c7d315ea1acc1d491968fa71f1435c87750f0245f410b899d133247145d191c723a245fc348846308be1f4c3cc879f23320ee48e0802a8fa7234488187d291a318045ea47d38f8a47145d191d10f0245f410b91c722fe1a4422f846317aa1ae434d877512421f4c468891b0fb224343c08217133a26648ea8bdd045600ac17e8169073e0eb44cb51d785921b728eac6310c3d45fe35c85ff0c0e2f545ee87550c6245fa8e9d19b124147465d191c70d361ae43ba878102ca47443cc879f0eae0ee45be82f50741474648d87d9121a47328e7c6090c1600aa8e6c6af1335472e39f8784a393144c2dc857ca38f1e042ce8bbf08c246928e2c69b0d721e0426882c90dbe23943ec891b237e16542ce8bbf2387144c0bc8576a37f1e64881c7550eae440c5ee488d91da22328ddc6af0f21440e1178b7ca04316542ab47c59762440c5ee86070d721dd43c0917d045e09bc5be8757077e1e6c48d87d9121a46fc3e282c305922bd41d482950d62266e5ea899797ce1cf43c247c5a2fa1e045d8910317ba181c13791bf0eea1ae41178b7d077e1d5c3cd89210fa6216c48d87d911ca21bc1bc83c7042e46ec36e86df204210d45d886d70f2a266c4cb83e103a2034402d87db0f8a1fc405980bd1e8a1efc0b285b30395470617e8169074146fe34986990d2211745d151bd921e24444735021848e090481051bb86ca0d1409683e2a37343f447251b7923a23928dac3ad0f2546ce35c91b18eea1e6a8d6c2c90dbd440e30b899d235a440c8d7c781078e09bc8bb51ada2fa092c8d451ab8f0245da8d4c0bd04de0f1c15e51a78eca049c1aa51a58b2a16745df81792219468e0548296a34345d448d519f8fb224343c2519d8e5e155a8cdc90311a145fe8bf861e86f70dec33951998eaa1d5c5ee822d16f9465e054829aa32b0b941c551938d2e46463b98784a31f1a0c3408574a31b144c3b285b9024e155a3ccc7750f31462e26586daa31316345e551858b0e2f9a8bfc77522fd45f68be86cf17ba1b4c5f487550eea180c3648be10d6a085c3cc89210fa623448c25187853202a48c151858c3e18c45ea51838b0a2e8a8c0c14f070145fe46887d312421e628bec6d317d21b545d886830d0216542ce8bbf22f7144c2ba517985ea45de0b283a0a2eb2474486517381e6043a42fc05b10be1f8647187e0890b0fac210408d807a023424280aa869300ec12481ed04210cb61a4837686470c8c38d832c82bf242c40c415d82be001c0ae517181f203dc398516f85de0e628b6c2710d2143d63b190f4a2d71c8c397854ca2d317a42f386fca2cf00e40a38078a2cb07b410751638496092414a5161887210ec245515f8f0209ac348515d829e112c8ad515384ce454a147c037051e1224055515b809a093403c4fc7a2b63d640c78fc6a2b7060c0c38f5ea2b3099c359915788c21a428aac43b0966141a8a9c6cf05754546027843f00f1453e80986d92019453614482dca29705f40c0832aa29306240c6832a904f242c4134017809a005a8a3c249009a07b411840178462005c03c46618cc21994388838b11ea240c43251238efe169c89141778daa13220b9c17302ee00aa887c5130efe443c2be846b0841451648e8860a28706c41ad45058fa2247a27fc4ff00e214128a0c127039d43de87b857ca27f02f415e51178c021d143509116a27b049c2a851338efe44ca89dc2ef065544e62e491378ef61ac41da87bf0f2144d60e482a9038d44c60b3877b226144ce0b391318b7244be2898576a25b0e6c1ce871b0cfa1e4a895c80711f61fd2894c7650e61449e3bf84610af521e649383e10faf1f5c43c51258d621e4a2dbc77f0a2616dc891c4670ae944863bf85130b6e119c2be511f8e821a943c251198eea447a431c77522321f64486911510c61f4448f911f8f3a1e7c381865f0f0944561c687052229447648f911b9222218a88cc77510c2246c1c6870b0f39445e0ff8614a22b0e3c3328784a22709ac1ce51118fe2242444a510f88ce4436289857ca21719cc884c91f06f7244446d437986f601cc1bc51078e6a1a8c3c2510585ca0e42881c2f505f608c2880c73b06da1dba87fc86f21fb247448d50fb8af61cbc1cf50f98af643de28c851b005543d630386cf045e18b2879c75f0f591956036807305b9194e32980770ca9) (ReplayFast.packedGroup 6 0x45ec5df44038f2e2f9c3578ba30806223c5d885ad0b022f2a447c4030b2a1e5c5f386af1746114c3588af504be2f5430086a917c21de434986770cea1aec268888f0ce6102c46c891d11ca1b6c317863117ba1d8431248938ce61b6c8db88d8911f1aec2688673111e129a282c8bf1125100e3cb8be70d522f845ea891b0c622f7431786af0a0a19e433b8675133246d43b08be90c4e18941a4841f083a10645d884030b3a436c307903892371e5c5f386af1746114c3588af504be2f5430086a917c21de428286930cf619e433a91b517d21ae433988d9123a239436d84cb09a247845d848dd81ce01e2469c87b10d51e5e3cb8af50d6616445d1479f91da234a3cbc7790d26472c3cb9211177d1e6e3bc83c123291e5e430825f0ef2141433c86750f2e2fa42e287ab241a0ee48ca8b7c8f2f097c3bc867d0f360ee41e08b7d0f2e1b048fd80bd17611e5e46c83b912362334349867d0cea16245d186ab17aa2f84300867308ae2ec405e920905821e5c10b822f23aa2f723cdc25f10c21de41c582e516fa246c8bf921917ba1b048ee8bb08a0b48445df850517c21aac354879e8a0b14145f487750d2623743cd479fa2062e8a3cdc50517d21e7c2ca9211177e16745d885991796473435c87750cf619d43cd917f0eae2f745be841f024e12fc2f5854ea39b1f641de8b908f3f14145f486b90fb22e443ba91cd077a1e7a8e6c50517d21dd434988dd9236247448688dd239a2e8a46ec92311da23742828be90d7248445df87d917221dd434984530b122f9c3588bd515ea180412f8672a4371dd446c891b0ce648242288bb0a4131e648d4920917b9486648d8861242f1dd43cd870b071548563ba83bd0f35484628986790cf6059c2bd45058a0a48445df51cb923a472a909d145121948462df917aa41f1b7416182b8a2f719ec33c917aa41b19e433a83d121e5471e3bc83bb2329441603b82dc8a0b14145e585830b022f9c3578ba28a0b14145c887790d2619e433a87b30f622f845f3858917461acc8e68af5076e245448682c904be23b448e884110c209f404b81dd0b6a065c0a9838f220a0ee48e345058b8a1412905d1cf0d2148263ab91dd16f91f663ec8ba3240e16445f351a98eaa1af43cc47d98fb21a4c3ba86ab17c21ae48e691a123511f66904878124162efc3ec88db8d0e1cac2bd47d9a4162efc9038be704de1e0490788db12361f6490686970d462f845d186c922ad483e35a86c10d22119c5d8520da40e2f9c3ba91cb921a472a905d207230948269038be702de47ca903c3ad240b0594901c26f24031e041e3839ca3ff19548fec257070147ee35a86bd058208bc5ee51f989ce130a8fbc45d091547d6222807882f71e0487c839f21f60bec17e817aa21b205c407c909101d1f863f0805aa1f31e04347827304ea43e246dc7752351223e46d8911111d024e8868be7012647ce2c38bbea3e3188c32c51ef823601e28f6c7d9107547ae35586f6a3d31ae43cc510d875a4432892c8dd0ce51e9636287a4a21b024c5df85050f0246ec8c1409382de1e04049846d0af1024e8928be7221a11845d186a301261f6448691a58ee6472a049d10d08ce2ec43418999133a1f143c091a507420ee48928be70ee61414049891b236a476c5f451b58eba1e92886c781221946963c0868f04e643da3e2c7810e5e0bec17e87c50af914162828bbf22f30f1c487c78102de15e42bb868f0e5e0e823e8c7d1121d44963c085790aee19ec38c91b48adf134436f4505a34a14140a991790f0215bc13583a9073e1c6c17d82fd224a26744cc8be70b122e8c05483f30f721ab48f3c4f5092115be8c187770a0a054c8d28be915ea479c2b786af0d561ee28f3c0930f02181c344872d17aa2f741cf86a10eaa1af41d6879917ce246c39e919e8adf2bd48d28be923ce45e428281530eee1e042b791850f6a0eb45f0879323521a6c38d891f073e2f543e8825d0c02236c33951e78f021ad43608bb108ba47961378690a34b14140a991a4a3c70fcc34851a58f0209bc8d251e1817a13128e2c165238914168bc85050f6246128c3c6b323c114168bc8be90b0e2f9c3da8be10a0a0b0c1648af504de0eac35891868a0b1ddc35c91a9123e1f44453891b0fb2239428283ad23c619d433b86930dba2f54317863117ba1d8431351e38eee024c3c087930e261c5c2868bd50ae61a5422b86dd176218bc3188bdd0d9a189a8f0c0a9053146fe3c083c90da61d743d651a9812646fc049879f07720efc8d48b7ca3bf1dd43cf51dd883e43d28edc6c10f3d44b63c0912ca3b3243c4888870a3a31d5c3ce51c7a1e62df28bcd1d10d1e0f1c8bc91d90f7605948e351d9875a1a3c33d878107321c6c3c95179878e474434187810f562fa43478093218a0efc8bc8b7ca3a31e041378165238e47448ec83c707420e7439686910f121eea8ecc3c7238e2fa4049878123b147468e38be901261e048e883c723b30e8417a8b7d077e43128e8d1c70d921efa8e3c781234b0f2c1d08723234947163c082f5078a0e6a8e1c78107961eb28e0c781078e0e82049c26f012546a617a916a8127024c5f4875d0b2a46963c083cb0da61eb28bbc78102f247228b5c765024e0d6a049c781078e024c8bb455584460b022a7c5550e42153a049c99d13320bec17e916b012611945df859d1761)) (q (ReplayFast.packedGroup 6 0x11410d421d808a087210cc045043108860228220843f011410f4411808e1042209c0470825103e023840e882b011c20a479d8eea1e7230fc6030c3d20f6488883c918724444614821923a20823f1c91d0fc5226e48e88cc90af247442b47cb91c61f2a415c8e310551fb647187ec9093238c42447f791c61fda442c8e31135220e47188848f9323ec3e4487f91f621fa419c8fb1065201e47d88068fff23ec3ff487b91f6220a42ac87b10a9211643d884491af23b489248d591da23aa0f5c90303d52316481890090a3240c42848bd92062312436c86d117922c643688b0917721b446b48a590da229244ec86d113922264368888916722ec46a484b9176212a41ac8bb106920b645d882c8f8f242c3e3487d921621f2408c90b10211f0e48487c290732424459482f921220ba388c8f90e21208e47b8710904323c4388467391c219ca3f2c8df0ce5099641c826483d7208c0f547e3904207aa02dc7e500b51f763f1805a8fb71f7402d47cf8fb6016a009c7cf00251f2e3e580128f9b1f3400947c98f92004a3e3c7c70025229e48f8911114e15ca8edc77523b50e2e3bc838a87271de41c9438d8ef20e321c8c7790721441e3b991068f431dd43d045738eee15ca309c6010c251856300861487e3013c1f844ad809e12b292dc77d24b549663039258a517139c94552738d5649ca93dc6ab24f522fe3c088be91b31e0446c503984ce40e28dac77d236945ce01c9172890b013c24251bb8ef646ea8e4c77f239144be3bf912ea2df1e048b7516584924592147c0e1051d08c602682308843013c21047a98efa1ea23d3c77d0f4d1eae3be87aa8f5b1df43d650f38efa43ca107c03b041d15e63bf85788aef1dfc2bb43a18f020e822bec77f0af915d63bf85748af71dfc2bd478f8ef61e3a0fbc60b03ed0fd630483f48c5b181c31640ab806e02aa087c039021d18ae303862a8c53181c31446278c0e189a312c6070c49083601d820c842b00ec10a421180760842109c03b0425100601e8400880f00f42034405807a1012204c03d08110e663c0839887371e041cd439d8f020e721cfc781073d447e3b9911e8f271dec3c947918ef61e423c6c77b0f191e2e3bd878aa52f1dcc94b528980764a22935c6ad24d5236e3bf88da8f871f0c00952ab8e62040495052a98d1209d413992a78e624a9628a851700554a8e7ff90b50bba42da950c6890d0e02548e7529f9ffe42241ed9064a53b1af430f44ad895a0fc61f88420a5371a840ff827aa5330bd41e2916aa52f1ddc3ba8d46a52b013c2a7529388a2133c2555291a14e0f6c808513d8b6244f2946d28d251f166c2cc8cfca51b340c2ce8d26a5171b1c22e84c4a513018400f8210a50f012c026835aa4e71b1c27386fc90d721ac43d9272a33f1dcc8cf51eda1fa23023c2c7730f0921868f68860a50b14c418452838e7a1a748c8528190a621064768840a4ff0efc499527da05a3e241819088a4f700dc01e84f5092949e601c803b24ef377c71e83031cf1486636384ef098d43fe87f83dea2eb1b1c27786fc8f0b1e148ba9218912323b4448519fa33e21828ccc77323321e12299c5330e6149c60ff9270a4eb0b8c1825273924e45fa938c6a10c021d14170835f0c2649be18288c7918e23b4429526d84be471a935c03700760b4c1338296a4d32314481883ea4cf0b841af8340a4cb08d472c526385460aa41d0524180b6490404f52618d8e13bc37b525f8d9209bc1e182c0a4bb1b2437c525b8d8a1e9a92cc6c30c4d1e962e287a4a4af4514437525591da231a725ce751c9609e46d740b3808202ca929c6bd0c39494644d88e310391f7e47d87df00b5207e44e81d710da207a8e6d1cd00b5475602d91d50401493e39e869d0c020ca40fc86130f0a493646289031225492e0a18078a49314dc29f81cc913f227c401c9091005491e0a5921c91e724444798710a48b075c915d22b100d1ff648587fca48716246695241a4461f7291fc5890b06285291ec5911979331607681148fd31fa42bf858519a11fa6693858b1989057e0af87e8a47713f403c52398092013415d52378776314a91ac2e305ca2dfa919c3431242216e481885aa4631d1447ac90311ea1c42427c911109d228647d88a0a45f205c3f8c9090fe148b60eb88a1245723ec40d5229877a0efc5fd52278b0a33c2912c8972447242c3f45221824e0d5a90fc14d243b038c03c521b81ca01e2908c0a5053148363f4890b1009482602188050229297652e8a5b00f129fe53f8a8100f147ee02d820323ab209c3ee51cd8fbe23ec44c51cb80920b02414c8fb105146de55a8ab900f1465606d8078a2f70b5c03c5113a1fe0f72884c14f00f1440e12f838ea0730b4c4cdc6c90579246e11e820091b3059445fc3a92225223e17e82fb07e51f663be86d313351e5e435887b115d16ee3bc83c123a1100e2018b9101271f645f485c50125100e349879717ce1aa435786b117aa2f845d18af50c02097c2018bbf117e19a42288bb1111e16542d385bb17962fa426c921b123a23948d648bf8f2e2f9c3588af504be2f5430086af17461aa45f087790d2622fc5d886bb09a219cc46c891d1182222c47286df0e860ff430a827908fd22fe2018bbf0f2e2f9c3588af504be2f5430086a917c21de4349888f0b2a16ec5f486b90ce64424904488f8806) (q (ReplayFast.packedGroup 6 0x508e0ef85650bf546d636291b49047235c4115421a6a246c2a0fc36d05c623cc47f876ca6034e1c1709300842b095410a541d888a1022a0dc2e1104150663da913ca82f1ae41de9394a82b0d9c1dd926d2827495c1ee54118efa1d7ca07c2ed0e61503616483dca817097c1c554098d721d3c31f93ed236147de27291f6a58b248c4909255118a184c3b681f925894fc616193f0a7ef4fdc491540783f21b7430988c39186239aa02d37d1241500e31f94018c264ff43b653ff8c7e18429fec8c311fd4b6e96d8904a65f495499753fba1fa46c29fcc6310c214fde46a86dca7eb43f43cc53f3a3721e629f8c1f905294fbe0b78513224d4aa63c092a8a7db46e436d53eba7d615fc2c68b46a7d72cfc2c38b4ea7d3117436a93caa7cf103c3fcc8890ff1125636782b8891b125433d848c903f034440f84da85f70bec139839ea7cb186c10d53e3828609341a5837c906f186c10d8415111220da9f0c80302254f7e33e868f09214f762258658898f222440644c18982131a9edc6cb0f59212e3ee884b05994f662ee90eea3f708ec022803303ce47ec10d882f104a1f3c3208202a7634ec441253d780ee4d529eac0e70a114f4e0708506a7a3044c0068218a79f059c2bb53cd8cea1a0c24853cb8d664c829e4d145278f21bc1ef53c58db243c28fdc0330c6e18c48fd53c388561f7a9e0c697277f1d048c8519d8eca049c8ce916aa77b1d8c367822f0c4d4eee33d868f05294ee635893b78e921e4a1acc48309121a421a8c3590e460d429dac0ed02254ece36a84c4a76320bc10d538181aa4e029d7c109000e02629d6c56d27414eae003809aa75320bc41253a380fa4e8a9d3d2230fe54d1e084934702294e961f58556a74702c49ce87f2a74303c40ad8115100e204a9cfc15303914e76911809aa737056c40787e6a42f43f48a29216a73321c4437911b21fa485a9cbc72d0e3e0d5a9cac7792726235c4338923242d4e4e384870d272346c49c7d11d07154e3623385bd0af94e2e1288210a713094c107538785c20d7c1825385825a4dbc07893838fea201c08a51f5807a47d29c0c08901554dfe22e92e29a4316342c38d20a6fb23143b6537b8e6e1d3c3b6890511fa495487e86110cbe46c29bcc82111f949369268610a6ef1c2c1c5537581e2044a9b9c0c501863fb29b8c147062a0e029b7c08301614db606880c71e454dae40381129ed300c401a80331ed14da62198ecc9d83051c1954e579d82395c30d8ed2a6cf35843198d4ea6cb050c1bf53638d4a46929b0c7390e8e2fa29afd2a50aa14d763aa917f23a623c29adc72326b31cbc2a85357820200aa9aac07506fd4d4e3aa917f257a4d464628920a69f079c100534d850e083a9a5c03d006e123a99dc2f526754d26366822d0c594d1e3fe8804a68b214418353438cfa0e7a98cc26f26314d0612087e0a67f0f2413787d90e460e8299ec69f26354cee1e1933984de0e8299bc74f0f394cd6117835aa6670d7c1708342a66309ac1d48398a65f07e4309532d8d9a1d8420f8624a65707fc3a28612a6531d243c648fb8ebe1b4c47d53278ea223d2992c26705314c8e13382bca643099c348531f8192027a98ec1ff06094c6e1fe8614a5db0e9417792eca6330e948b752a985de4aa48b7531786ce1dba98ac7610e614c4e272845d25cf1b349735311811200aa987c7570ea63612982c2e526094c363b086268eb3180c3ac88f4a61723143b753098fbe1fd2983c07700e6159a982c2e1171d4c0e172838ca603215438852ff82960dfa97ec75d0f594aee1d492ba82f705bc0bd52fb88c24b8a97cc9210f394bde35892f5876a1e4a979c6d50d214bc64628864a5df0bbc39852ed84de0e7a8e6d1cd09b944b61d6912ca5d7082414a52e988c215d2973c41f097d4b961f78400a5c71acc0548490a5c31a948c852df8e8e23d296ec65f0f314b6e92a8610a5b305bc1cf52d78c5e15643b552d5a3424642969c6cf0c4907c60f8820ca5a34644909838c83c7078c2fe52cfa01a4026804849f1e552206440887d07fd4b362968f96a597133c1fe90d4a5931dac44dc89b11f94b1e479891ea58b0d7419252c38fa223fa960c14f0acd4afe12d8656a57b1cdc319876ca57709ac1cf52b9874a0e7a95bc25706ed4ad63ee883504314ace11d87dea5630b8c1c65291a52241e2957c63321ef1a7c87b52ad89ca17e294ec2470472240a931c11324a7200c3e7524f875a1e3a923c67b0f154906272845d097d474636991b48f571b4c3d5519788ce15d28a6c6d1236944f6357878aa24b094410a511584b2195a887c7390ab61daa881c5a521f7144c2ba50f787fa1842260c68309813316853876921dd265e319876a923b00bc920491b8ee6493a331c77f21ed1986331866092231dcc88a490b809e443a484c78121f5240e301929c92031d9489e48fb8efa265a47cc78124c523de0218cc491e3180c92947a58efa1e92476c257248d23ae3bc910291c700cc48d432d82860cb2470c6b3232d1556136855491bf1dd48e848cd81be45321c7c779071d18463008610821300c4084461d8c061872101c033040508160198204840300cc10043ff806a0ffa04ec02f013902660178098813700bc04d409f805e027a08ac043022904660218118822f010c08b41138086044a057c041015d02c602080b08437) (ReplayFast.packedGroup 6 0x5502ab6c7df0fea02baab5c7f529f155a623d956780fa030404d556580ee159aa9fc49d2a7d558e2e6856d0b3d55860f38218aabf00d421687e0a70b020c061812d270a4e842cb953caabb10f403c551d81065472aa7c02f01a204b4021954f0f9d5276a4e809aaab711bc04d55598fc220740eb55578dae13faaaac5db03ad00562238014a7c304249f087fa853b05342b34293852619f414e5553900a524200ac14d01ca0052aa8c0eb2921553e4018114aa9b131c209554ba256044a06ec14d01b9444688884dea8c351840eb554980fa02baaa3c3eb08721002aa2c4870a01550e06684790135550603f809aaa7f109c207553d825a491408a553b84b601e2a9cc0c108f2128c9d1553780fa03040585535829e0dfaa99c3e9081d454612a9150aa631d7c3d453c384b60e0218dc0472785005600a801d00f10c2e18d830b0e6154be213849d09b54ebe91193aeaa5b11f404d406d80da01c42b3552b888e0394280552987da1002a93c8f3119e1882a92c25b0cb1548e087830d063a1cc2a90c4a30161547e06880c71e49516e222840484930924a2d551d893e02c2a8dc3e90c36104206ec03701ba01e2a8cc4b109761a42a8bc4470bd61422a8ad3a102b6014ca89c8150fda026aa88c6d5097d543e39a9190aa1b0ef412f9216a29b17048a6550b8eae0efc1af911323614ee61d893b8aa130fbc20347e9aa121fa291ed2271a8d1fa63f4858d247954262c387e8aa0f0a8c1568690aa0b03bc1818108aa0701b403a85070d561402013c07300ee1014013810e805300a4012840500ea043aa80c12d01e2491408954ff846a079c10254fd8a0e1404a7dc6ab092553e604180aea9ef1d241084de387ae3a5a6eccdd90c36378aa7ac3d91cc153ce73083db1cf153c604791cea9df012c0269396a9db02e404a54eb8186371aa74c6d91c55539e15492a0a9cb018c02f8566a76b04ac9da54e3953e45fc55c54e18e3e1cb40d581a506b54bd6358871725e9537e1548dc2a9bb053ca6dc4470acd535e30394d707fa339ca6cc63119c1535e31f863307fa337aa61c60717a22f5431a8bd2a97f52fc75d842d1d994996a6192651c8d53563788652a9a704ec0998de6a9a30d2c11854cf807600dc14d54cd8192532e03f8098a993182c9c554c78292159aa62c1ad05815286a508bdc9d830de4760837ea987090411d8e36a98300d40198e40a97f10d42188eb4a3ab079c8ea54bda6a245faa5dc0c901a236929d7c7fd275d52e601880351bc152de38f872b0a9952d618c8d50a96750ac36e54b18db2212aa57d4af1cda08dc72c54af848a08ec72654ad829e52ae21e8566a953202408a52bf8de64afaa53c06f00da0e02a52c07500ee0e02a04c6952811528e2f8878aa94318c45f0549f81821f82a4ec15f03ad526e1b38b74a4af181c12d865900ea0e026a8c60b24ad352e6a58d490c7e35426a5c6330c6a352aa4cd1451099525e7088e0d0606374aa4ac4b50841524e3078e26a92304b408a548f808e010c6ff548d8286522e38f872b0c0e18242a9855109661082a3cd48928f238b2a44c5db0bb23b22a43c60b290b095410854839d7a14b476a54818c121012a3fced51da2177471a547d88821002a3dc2d904b61be2a3cc5d71c5547c601c91f0a8ef1c7c39683cd06a951d67238de906063a32a39c441080951c622080e1090e1422a37c91f28db446c1c6546b9d1a0f6c7365467829e01e412b9466a8d30d2415c546784a60a5aa32c0e10a014d9641787cea4af094c1084e719c6a3a441ed8e70a43b0b4c37c51f181ea022c8e7492d81ce141a2e3c6d10b8e43ca311c3bb24da495c1f0434d8d721d3c8d841f580863c740238f49069a07d42a58f4683eb07d478c80471e9214fc2968f4e83eb0d340238f490a7e3d3c0fa80451e5e45cc190831d1e5a3d042a58f470c463d4c12791f08c471da43078aa88a970fac202434d808e3d2429f8f4f087214a47a341f5808e3d2429f854b1e5605047a780451e5e011c7a4804b069a07d43118f530832069c7a2936525fe3d041ea87691e6a24b490e41f5808a3cbc0238f491ba2373c2a281a703ea3d1411893658496093479a83d51e810d360228f2f008e3d246e88dcf069a15122a5c0471e9237446e793650a8b15142a58730a6cb01147979465069a519c9b28f40a8cf0f6c1eb8f35054a3d12a32c24b049a518e79a83db1e81518640c945f8ffa0422a2ec24d046145ce09f9172a8b707b410654598496096431554578d660a6a9ffc73727fd1f160258049039d09d60bc827384ea09ca331c4610af109ce0bc8273074109d639787c484e71a3c13982750cc54c2e1df88df06ce4c2c49054558eae46c29fad3f511f9514e0128210a8a31fdc40a544fa5aa1e62380c1ff26011bfe38086750dfd513635584f50ded470e36885c72385512e97091bd23ad40067f6900107aa3fcaa24d2c30edd1f162be846d0f89511e20f87610a9945de8bb81790d1e0e82a22c63f0ed54b3686d92cd21dd510e49088c50ed551064698927236150fe2d2912ea87b1f448c854018d420db40ff9400a8770efc8d854398c621adc8eb54378b4a4ba2a1ac5c3024e153aa19d3fd0ed550c68d8866b071550be42888c511ea0c1c290876ea85b1db4a15c8c511d150a6164827aa84f0db493a51d78d36475aa12c6c12729)))) (q (q (ReplayFast.packedGroup 6 0x4ce2900c1652d1a593c1359200ad1b0ea4b2754038d2a500aabdc3c72af55a2e2f09082ad131d4c9bc961aad071a5431f93ff2ceb230c36e566f88ba4782b27d2071b0e593cb418d7516d659bcb3a5683a40e2dac6c38d752c9e59bc1d28beaacdf0b2434a87432cc607fc6c09683265618bcb3793bd18a55a1e33a96858d06122ab37c35f270e59bc1ee5683acc636040ff82c90d2a232c45e884510aa23a494d938704ba19ac62983c3241d0fb61f68406ad03095c1bf567f9ee614c4295907f2106110c202567d9a8a1614677567b9a6659e62c28cdca0af14a482b5579aaf20e7ab3bc36d2c360b8447f884f060d59d68b78bea9edf14ac7b7516f878e45bab39c05b113a136ab38cbc306da3512b37c84f10e159b6b2b8be906be3142b32c3b911b1593e1dc96652c9d59ae0a4810eacd318fcb2e5667809e10740155665ac865992b1ed16505720b04128963caccb0eb43dc56638d2a18c4a1c88c326555986265848c892b08bc24a565f84b20b7299ac76326695816b028574acbb18d46b4565b8d9e08ac0fb82150c4d596616e82bcacaf0db41b38b80acab012c02481ccaca7039c16e5651809a472ab27c26f2c9b05941ce564b8ea21adc31a861f11361db2b24c69b04f9591e3bb850d11e559161b68b7eac8716d48df5641a8561daab1fc37f065158f606c82dcac770594b19563982f216ac13956378b6602f40e5563582ca4ceab19c2f5078a0e828f0c6d523c14bbe17791c102ea05c48e783c72532469c3b28229062e4a949775631877e51528e0c26f238158be46888e4a65f18fc39b869527ee0d341618923265e0a52b16c25b2c5710fc32e56298d5a1bf2975c6ad0df61794b0a826925d5082617682092c3d589e1178763277a0d4c317835d0ed945be137916e816f02dc26056258b5e4742b11c0a903ba065ab10c75721fa45148d8866b238d587e136822903ed4b46941890d228a43f439e869d25a20e3c385866b2361587634e873d0c25586e31f95ccac3316acb0a56178d5a13d405488e1092208241f95615ac1e05cc2bb85790a36584e236802aac2308b40fb560f8a3211ac2ba560d88c202a43598492ab9b1d4cae6560b807601a401c806706fe0c8ab04cec10649581e10481f6ac0b1cac34856038ab207442fa560182ca4aee17792baabff1a5431f925511aa4ffc23a86daabfb11ac23681730056042c0ca55fb8d5a09ac14a55f98c7e5016a02834ca7ef1ae434a834d0c7e4fdaafbc1ff2bbe5264a1355f58d2a57bc43095deabe71ae4164950aabe30d7c1dd907cabdf07fc12f9428a41f1b3c9de822f0c5e483aaf6d191121a45141de8757238e19ac91d55eb8d92099c16986ad05720d2414a55c5921a19acae255e984ce1ab4348537f89ca4dfaaf3c7450c7e5772af2c513286d4e2e359945727160a62a16d42d0db9578e35087450c7e57749fe932aabc34d441a652d5908a246291dd2d5236113ee27d923aabbf0b8ca0547cb8f9620540ad55dd86c21d4c3b655278c06549a885c7752215573e34b95ceaa47051ca91530b8e9e4c2a41bc42b106d50063a29400a8831d5ca20559d81825672ac3c6972b0d4e160789384aa7b03c4a9e55738e9e55caaa7c0f12a9d576e09681d6abb3096c9ee53938cce4e4aacdc2e52b35515635c9454ab971aa4ae555d782624dd290dc04b243555ee1da957aaa0b04d4a82551d818e5472a90c0c72a41546e218951aa8f704c408a54238d5a51ea9d1c0c127454f9611d93e4a57b16c4a1146058ea24af20f5c60503d51f8e30287e2ab831d6cae055b384aa56ca9dbc3b3276d57562228400aa5717b4a9551c38eba470a9a7c235269d4ffe34a93fea6931d8c9a4534d84a24d329b9c0c726e54db6069936ca53b1d5494e49038eaa240a47bc12b11ed23c63aa88f08f4b1d743d248cd84ae23320fac04103e9152e21c854a8b8f0f442e355d3888652029edc75b27b512b621d84ac890b10e4242516580764592ae8c6d5017a0b02a20c3c128821e6aacdc25f07820e2a885c603221645fa179c2f32b3505a61f9888f02d20e7aae7d2d528a957361b3876ca84f1ceca13532585a64c92ae5c3b50f5e1e42ae4c3b50f21571e0ed81d900f157168a2838aa6530ec499453918cbe19949c855c38ec618b2ae0c5c527b556fe2258566a213095c88455bd8802008c05555bb88921bccadcc2590cb956de4798859068156d63578792ab67111432c462b8ec218aaad8c04302621f7aad7c23b0c1e56b60f38202ab57170c2a7400b881e002c05855a98d8e1becad3c67b0989569636a84c2ab471ab437d55a18d0a1a3c264559f8002000c0ad559d88fa4e8a424c8491039566e178802aab3312e4acbc0db0a015656363845d0d561a42ac9d16503da0fcc9e5521b8282486aac8c75d24b54bbe3c092eeab1f1b4c1e987a6ab1b0db494192c32579562e17882f308c905ae0b5958982d2473aac3c2c925c256168de86deaa971824303872b0e3e1534384c43b08411c1e9b780f12a950afe3f888030162001c08942b7857e1a1415b46738e121c1c33955838c061adc4685581986a43d46ab557f97fa43d464f557d84de0e72abdd3310d621c6c3c955798cfa1e4aabbc91f22364c0aabad2550c294fe634a93f8aae71cd4a2750fb8b7243eaab8c42d07d2127420748a38fc2228c2b0556fa446) (q (ReplayFast.packedGroup 6 0x5b3436b87b92da62be412f95e6ac0b1b5423385a72c2a09b4b0255e7974e1a64b5e95e717b15b4e5d386b1076a1e4c5ec87192cae2ed489196d2adc718bc31a96dda77a34eab5ec62f0c6a5abe9de8bdea4435b3436b87b924420b241618e5f040e142c01396af15f15aee39c96dcac0f1ce4b0356af85c60db4b6a8b5b04d31ce413483070a5614c4b5d877084d31ce4b5e40278d5e0ed4054918705261a3c13484932d5e009c10856e18c5e18d49de8ce4adbf1aecb3b56dd90a22314b6dc3070a561dc2b5ec85310aa495448393ff0a521dc2b44c6d508ce1a42a59c3fd27fd488616496cd24422cc4a598585169152ce1648b3116b6595ca595221ad9a1b5c3dc86b105860ed41338299014a397c14a83490f261c6c389850b2d7a5a2491056d3974e16145e1568986924a2438d8713294a094c03c81432c230f341ad4e5fad9a1b5c3dc96d91cbd42ce202848c9e0308bc1a94e5fad9a142c10396d31cbe1b5c3dc83b31e01418e3b1822f06ad3c0617687490dae1e4c33a867d1e020c940fc96692c7a0ee43c986930cf61ce4b08825f2d1209ec66e967b107621148a288ef071e1b840a984d10af2169c6864f018e921b5c1ae83732cd258b436b86532c22418c16e80e701be42cc780847b19ba50ac672562da77a58b487a542ba87250ac30256698c5e4ef4b3456d98d5e4edab6bc3f716b6152c9ff90f524aa2d844828604adab18bc31a93bd16c15b4eb6682c90dae1ee43a493b907665846ada8b3116b61614b2b8b49296716dc59e4207ad9a480439c94b3163e081cb085057891a414c2f59056ada30344a9e56ab80ea5a7e039865cad131a6c30988cb117a2114474827b0cd61b72103d6cd0dae1ee41d996cd240252cc58f8739040e58465ca836d192e55fe34d81ff0c7e500c309870b24dd081eb66920129662c7c164850b0dae1ee43a495b518c60bb45048a07065e1b5c2c287931902325c33e96572d5a31cc35b85a7193e55fcb0a93bd087e5844103865ca9675b3436b87b9076a52cab3bc4d10db552ceb6686d70f721ac490094b319021e4c64b8719224631ccb2b95e518c5595e35d863f0d2a0ff426893ff1187230c36d54b3a4025b34a598b9506da1ce42c28c63192e4dfc34a863f18e61aecb5582c31d17099c8c3450bad9a48042858e8b16162ff416496772cae2e04a0983b92d120b24b2b8b81282607741dc82e304be5b441c881532c6e306c35d969f08ae30a42d58662ad3f097c5c082e32cae1a6cb4f8739107e211442888c50ce65a8eb518306ada31a6c43388412d3f57bc61f5689981a425c2c28c28a12f07742d58167212d504ea0995deacef1b5c3dc83b316160b24b3b95b50e9230fcb2b8379170207fc31f9087042a407ab3bc25f181a1a6c61f863f2bcf0ff49ff88cb117a2114af1c8e92c9211ec37055938d9e4c3284bc1c9039645cc9c081929d173a2c28596cd0e72480484b96c315f22d6cb4485252ced425e58f8b952bc6325a745c50b2d9a1b5c3dc92010e920eccada8e8b2d862cc4b0d8b5a9d1756d4631961b192d142eb6686d70f7252ccb2b850b076a099c4eb89d306f21b5c61f863f210e194c3678e8b187e3034a0e83fd20fd3a2e97a877b2c4623848c3816104a2564cb15450bad9a1b5c3dc83b50a1652cc1bc96cd2cae1b5c3dc826707760b943bc86b12bce07e4470829520fa0b3c133875325ea1ac43bd86d70e720a9415586912c560fb4b3486532b9a3a2c84b88ff0a4623caaf3c7530ef21ce4a018bd9284e5a7c42a851d120e1dbaa59d6cd1cbf1b5c9dc87b88a175b3436b87b924022ff49dc83790b62099cb68850b193e1b3c72f82cf076a4ee436b962b192e0d24b0d88e118c5397e90096cd0dae579c3dc450ba4025b3436b87b92da6099c9dc8b9505c21d4c1b387390c0618d4b2594b32b9a085c72f88ff11fa0ae441096470d06142c2ba8c80ada7099c16195e6ada31b5cb6882cf054a0aaca598c9f076a58ae35887930e26189cb15862ca9670b0c9dc8b950d6e52cc64b56d184ce579e1da873906ce1d4c358829503f2500c64b53db87a64f6aa59c6950c7e52ccaf356cf842e0d741a956078c061d44b2342f185e2581ab66c5b525fb1b4c1e992fcad97085c1ae964aad93041c18348a98ef222a445788f511a619bc1c956c78ea60b8c1b6877910e621c4a17911b0cde471aa17c739285d5b162968770ad2f110c2005693ad2e5a4ab03c2692c0d5b0e1649414ad830b241f056bf84da08ac0fb56bd807600dc149561b8e720ff4b0d96bba7fa4ffab5cc6d3079e43cab44c6010ef20b94b4456b790e20f72239c4730dbd5ad634c869519b55ace27296b188ba1242b57d2e30be25a42b56c3fd2d055aaeb4186dd0a5223a44628770a40348043da87b315be2b8c1e396392d5236246a39297078e09bc39c816526760e74629875307522fac2868b6b1aea180438056a9878e4c62b53c7530ea2314cb52d3bd1b01455e3559156ad4714ac3b756a18ec24962b4fce7726015a7606f80aaad3735d436186331b014806b219200ad33060c18c8292ad2f14ac2989092ad2b09341c056939eee14a47bd56918152066ab47cff10bde14ac841568d88ae15ca2b7c6bb0add591631a86dca0bf417c5f3835f189d417e1b396449edf3dbc82f4d6d9b0635b43198d78ac9f18fc6be53398792) (ReplayFast.packedGroup 6 0xaa7afc46723c1142e3a186992cea43da1c7d6cd01d20bc43a483b30f2619ec881967c868318bc31893bd1afd0bc6b6687b8840f0f3499a40e985e203a435787b524025b34103850b0e724edc1a0836d1ebe5a94626838f0c5e3dbc5b29413077207747e388c50eda1dc43a88559024e50ac6bd4fc796ca097c17196689edf1abc9db87b5004e02a413383b52716194c16782290d9e58aa1c7c36d0d5e0e3c9de80a904ce0ed46bd8d6f053618140fc88ff109e509a7afc6af276e1ed4161802716ca0e3c3178f5f0f6a1ce435793b70586009c5b2838f0c5e5b1c626825f06da0ee40ee82e32d7659a27afc2e306da5b4a1c7cb6504be0b8c1b68779071e0ee41dd8c4d03ba4ef46bd86030ea250bcb34438fabee35ba074d6cd2402081c285838f068203a4b528c5306da1ee436482e305e213d457187791ebe1bc416996a7277a2dac6c0825f2826180c1dc942f10ca077482b4f5f8d561bec7ac83b720a25294a5393c304b6459c0a78f6e81d35b34103838f06820bc43dc92010a1613d435586c905861bec1b68ae31eb22dac1db8fc707b207740748ff1294a4f0c12d9167029e3d7c2958ffa9f8f57dc6ba4f5981524b8c43ac48d08be516a370c3cd234d0e3e1c782f12d9a1ee427a9201040e142c39c8f590de20b4cb538b6b04be505462982ed10ea0ee46ba86e11f8e2414987876c90eb5b341c79201040e142c3dc8f5905a62daca0a8c5304be0bc427a87391aea1b847e388749eb35b343dc838f05e213d490082070a16585c5b5941518a60bb47ac941518a613d435586c90df62b7c1dc81dd01d216c48d3916b22ba17d27acd6cd071e4804103850b05e21ee427a961716d6097c35586c90df618bc39c88751f8e35d243ac87507c207447ac4fc78d42495442096d704fa0fdc04b848c9eb31ce4433890507161c2c3b585b10ab217d21c7c2f12d9a1ee490082070a165b145b5873909ea1aac16186c90df618bcb638c53071e0f641ea81dd077213d4b30862f04be1ce47ac8d752dae230492a9145120a0e44385876c81d3029c05a80e89eb30fdc2988fc709190e3e39c84f50d560b0c36486fb0c5e5b1c629838f02a3054c0ee8150871f1ce435582c30d921bec31796c718a6097c1c7886710ca495446296d51eb235d4b6bc6a10c213d6639c83f70a5214c42468771030e063c0c683db1eb15b5631786ab15c62b7c6ba8865118a219c92a82ed0e721a84308861307ee14a40fc848b0ee2587c1f9835d02160c8ab63d26d25e25732b62c2c309ea585e1d780a927be461a975c1612c2d48861dd9302a3df072c0e480b523dd05461e69640823f0dd4086811f02a10bc690096cd040e142c17892210f6a5b141a096a5189a0db41718ceb0e7235bc1fe869f25d61844465925510aa2414b6d56c58f6a4ee45b2825f282a31341768ceb27722d943538acf15a61ce46b783fd25d618442c288cb1a82211413d81f92c3e5862b52c36d07765b1c1ee530f86ba469a178d2012d9a081c28582f1068248843da930f19d60b0cb528b652d8a35bab69d5df2d762192b62c6a70e7207fc1fe9427118e1852b52c7390d620ed46b783fd0d3e099c97582950c2207e44658855284d4c3e67582e306da313498796bd10ca49b4b528b64ad7b1ce442888c52d455a9635883b50b0a1e4c6a0969b8e325a0e0b3967b8b5615da178d6cd040e0bc417692210ef61ed43a483b319d61e4c33b85851a821d94af3c5130e614bae3178633277a35ea910d6cd19e216146a38e5f82ce50fa65dc6bf11a12cf60ee85f48dc318bc31996a485e34804b6682070a161de439c82f10f6a4ee46268b65261e0d9c172926d1ade21944698601118a1c44256c51d0edd0bc616192012d9a081c285873919e2314c1b3875305ca0eec2c28d4705e22dac9368865228a216c462886f06861dbc1ef81110ab207442d285130aa2153c2fa85750ec212b2178c3bb05e10d065f587b517c90bc6172875306ce1ee45718adf0dc2573447e88570682085c17896188dc30ebc5718adf0c5e5a6c975450b99561ed465242079cbe081c28596cd244232ec36b87b90d5e579c59e86e0acd3219482b566182a659062d8939f824e072259ec2e306da1ce4b348b3d282655fc1dc81dd273e23143b687710ea215640938d69285724043979334a73f097c43288e90722475c0a986bb2c6e343259ed6690e725b5c5ad91f70d2a2cf435d86dd2d0623a442888c52d8a0c1a82bc5b1024e4e7c1c84f6d85f200aa370c6d70f72579c57c825f2d7a2f647b6835d0dc2219c0ee83cd0b62049c8d381c905be054c1c846e18d36495442088d527fe09f437083f7012e59827b6cbd90dae50ac5ef93bd21ea58b42a5843f0cba0964828905320ae14c40c78f6cabcf1ce41da937f04ce56d4b3488e10e3207e4af3836d284e215448387712c2b156448055e797b22ed434a86130d7659d2af1c25f04f64a04a135097ac82475a65dd2211cbe081c28596cd2bce1b5c3dc961505c60db465d95e32cf65aec439909707b959ee1b696d52826425e1dc909699770b8c1b68b312dc2097ca0996bb07722194474839123ae07740a986bb2c6e32eaaf1c2e30d3216145a496e304be5aec41f95e2ac2b0b8c1b6877b0d620ed413394cf2cd209a4b5d8cdd2cf62ae447486992c0a1b7435d8d0cabcf488472f82070a16))) (q (ReplayFast.packedGroup 6 0x355a08cd6fd05da027c39c811914ab049c1e6916b234e4cd410b835d2c963552094c74f0d7248ea08cc6972e861ae4ab9409fae662a3452a809f253201343c086ab0d924cec137822902e205d48f1409f824e5bf4b9c87bb065e0f34ba3846f1f6642ac08c83b7100a02a413b82d324463c1483480cb013d046608b88f7023204a47c580eb021d5d1e1de97459ac65d0e2c38d28ae832edc5e7859d1755479636491e4ae7f1674633573ba16e42bc2968f88951b2954546973aae7b1a9491d573b85da1d941e692872e724bbe977916eae7331d42c38c8aae6f4a346b14a8d951a5cce69185871ab52a36b998a8cae6b2a442c38a58ae672954231812705da1d941e6916b250e08a41f992a502165cc60b08100abd31b24af44a8dadfa29543dd873915195cbe2218566ae5b1c642ab45158aa2153c28a8420951b049c35582ed252e1d943648663079a45ac8d39287266a08a454683bd1ac6355c6948b5125c21a9412f890d1976341427392a78b86478265dc60308ae32ea546d72d1d5e3ac48558271062e4a9a52aca8d0b0e2952b96ceaf1d621a423d4c5c50f511f663ae87d8ae5750bc4894c2f8ee6526c5e48c2f2c2e244cb9357298d5e5c8ab93d50f0b0e1a5c69157218eba563a905d20b2e415c963179258ae470eb43c850f982de43e292dc75f07a2496ab90d2831a3d587eb7688f2a4171ce4b0f8c1c9edf0fcc9054663875e5c7228dc1670cc5146628c851b1ede1a429a5c06b007a00dc03294fd26955ac635584e72d611f2e22a87caae3f139c22e848eae3b0b4c745571b88821022879c3d10b8a43cab8cc36707765c5498b5717838a1e8c0e35715920e1f5c1ef53e181da04ac9f05221a4424bc498b571396aa18cc5ae570bae164c5ab88c3ad23895c3e1b6957eae1b099c470569fab7e112cb4f570b91fa506e3a9941aae131de4172875326f24c5ab83c2ed021a0dd419353218d624bd499057058886102284bc6b70c6a1d4484b55c187a65702b81c3cb263106460e88190ae0305142ab549b86da526ab7ec75d2def1714074c6d301d14c5e3a99316acff52949605671ace2162c2c28c74ace3315c2bf8c549eb3156c2af4027804e50fc0b3802683db07b414b4771828e043a014c16f25d9009eb7b87b32e0a5c0427a802700520e0c39f87830ee259c45e182e31eb20edc5a4825f25c2244c4868851228a0c1c1c8810302a659f60ee81949eb31b2435582d31eb21bea3b8d7012dee1eccb828d4509ea009c014873f2dfa244c462967d18520bb4b3f81dd079a16c48d385f506ba15643b8567facfe34cab7fc76b0a521842b7ed2831a655bee0928517020159f61dd967cacff18bc31996dcac670f3424a53278c064c9aac4c63319c90bd604b819680535bdc3d980272e025c146408029078a5bfa014cc8114f229f46a284f50e7e30a43a9836705ea2f0c1bc82e100525af45a4891325c100a613580a925c60ea4246845f02d200a4b3f42f599021cfcb818b4925c2244c48c88c50fae30a435584f52dfa1b24b7d41758e3e0bd41e2963302ea4a1cac457058b0e009ab81c3a504d60b4c8c35701adee1eccb7c8026adff0594254455f8aba157ab7ec3b9263232022afc55f2ab15bee1b395cd07ba18bc16186faadf316442c38cc6adef009c3c182f0adeb0e948e256f3879a483ab78c22f1a755bbe1d79622acdf16ccb3756ed8cde1c341c556eb899617d2b74c7c30fcd5b9e0fc82c3052d489621a9224adcb183c1ff56e3886a5562912c0cd244a026a95cc2ef25715b8621a87dea73f0f349cf533185ea0f0c998566f89ca59bab6dc3c72c6d5b560689558ada70f741f08435048e5b3606881392ab15b16b548bc2ad77484c970466188a2235a256c73f095a587c332950e895b1cfc1b3875305ca471cb0f88652a1e23142568660ad4f127430e485f90be0dc2b47c76b0a3e4ffab3ec73f2c3d59d631793bcacd30134027862cac8b1adcb22562b859654f2b0fc90d228a244c462885b06ce1d4c1729221238e1dbc1a182630abe4e82b0bc75305c250ba912d22509b5581635b86350ea2187aa06d2e123b250329b2c551042e04441a242e786860d14173804526ca086aa4ec16f287d5186058942ba45e075aa03c12d103d4c3e03f80c9293948060778108a2bb03bc0999460a0af226443f83fe9ff718d43a8876c89530774b2040e987a61eb2013d6cd01d2009c3da8d88871f02b42544341827210d440f4027a4025b340748ca91ff62fa46c2838f1b12009c82b834116d245741dc81dd2c82097c34d82e302a60e4443388412bde35ca8aecb6917d257d46b94341a6c21abc9bf80a9076a099c6b98d1b05361a541a086bb280d009e16182c9004e2da27fdd6cd01d236141c796d91b110e3e90096cd01d232a41c782f117d20b8c67793611ff6415c8ae8d73068243dc28588c10cd61adc35d91451afe346c1c58763045e58b489183b90e5e0d4a8aec0e92d9a59f282bd2012d9a03a46548be905c64d84b36837918a20eec1ee941310e621c45b4885122360ed4183922102065a3c0a981d103293fee90096cd01d232a4171869915b22b6c3bd82c305922da435883b504ce0a546b981f907fa185446088cb117a451442a88e90b0a4e1c1828d4518a20f54b0283410716346c33596768f9b20d43e64fc785ee587a7b7c27104da) (q (ReplayFast.packedGroup 6 0x526c1bc83c720f92a5e4c183f3072a0eb43a7809f1aba0e54b7e949b06f242243df86af0f261c4c6158a972e3a2c0254bcb7529360de413b81ff2802407c317863304924964616498387e65bf4694850d0eee0e541d696fd013e30d46ae8bcf05c2526c1bc87391cee1576a0d970b109a3ac21f9c09f1aba526c1bc96fd0e720fcc3a7855d077e2a4c52a82e118ea208c6428761152e3a3c4c1920b190d2a5e17083bf0e9e1efc90596bd0cce24848d84a9397122edc172850d0e2115766ae809f16ea29545f943f3872a027c6ae949b2dfa1ce454b8a93179e323461a8d2905c61d4c1dd850d22da216443888ff07e60d0c3df96a507be4c5cae696bd0dae033c122812d0aba2194936884a872b0e549f793ca872b027c6ae837929365bf43dd93930e9e4f2c7478e930e7242241d48395077e2dd46198b0125c205948e0891305be50ba1cac09f1aba526c1bc96fd0f7642249e583a925324fac9e5809f1aba526c1bc96fd0f764224848839527263a5474892f92b2a30bc5e695f31ab530be04f8d5d06f2526cb7e87bb1d1e1ce4a068c2ea5f34e4c3a7809f1aba0de4a4d96fd0f763a3c74994a7179a5cdcb0b92f8a94f1d3c04f8d5d06f2526cb7e87bb1d1e3a4c39c92e12e7a244c360961717554a6694c8c1ca79744ccb9c8d5d272629545e68587176d4e4eb7e9744a6cf05e48e04d5dad523572993c6c709ce1bea905c50d06ce1d3c3ba87392c8e56dc47f82172e4a5732388c7750e2135768998d5ca3c74e44af650fb88c243ea6aed20b2db2478cb9c850d2db21ce41de93270b0e2a2c54787972e120b941b383bd0e9e1dd439c87972c4256dc43783dd07be08dc6ae5327813e4a662c38c32a417478c63a83bd2db2027c9058d26a3c75bf464696fd013e30d41dd96d91ac6161c25651ad8d3646b28b6c7792236587a28cc8db0a3215ea7b7c3cd2c4d2f2622e84e723c12f169b38d5696271d8c92c43f38d5e0fca54ac16f26752a3635c86972475278e31f93ff130b14a43b5409fa266027a4c0c3b52e39138e3bf86c922b10fce54687908233152c84a409f82325c4404f4119813e5bf439c83f30dae1efc271898102322e24357879119060ed4b878b1293071d3c39c95f919052606b7e86d70f7e0ef452a96d90d5e1e445e283b527ee0b2457644e3adfa0fcc36b87bf013e1abc39c8119179e1e446a783b52e1e2d421f9c119013e1d9439c84e30e9e260463a89e5190e278c28686c913060ee409383f3190a2614a5394a52cfe2a543ba82df0e5e4c9c2a889210b2a46a254ac6bd024e1d948b58217049a08a48ad916702962a540b192a526be154c2ca840b2352474c3104a958d5e1dec0c981c501460abc95281011edd261635e81270e9e1dd43b291a706a20b7c3978217264e549c490840b204246a24c1c6c917120db44f189e5013e0fcc4c18c8487e70f3409386af0ef6181c87a933505ee0be4b3383f322d9260e8bf8921118a1814641498194aa2f241de8a55176e2a541ae850d079a049c3a7809f2dfa1ce44c08983178e43d499a841f05be2eacba088a92d19260e1de917f124223143028bc493030ef452a8a95294a529c4c38983079a049c0a9898110462f1c9de90f5266a19449e182f705f2459c0a596670146064a4c0c153294a529c1ae8a55130e260c4c08985079a049c1de874f0e720b7c1c4916b266a09348ad8bc722ce052c8bf86bd032a24849cc83b5118a0f741ef8aed0ede0b146aec0cf0abd2a561e68127234e0d4416f822f10462f1a52ac3bd0e9e1dd41b682e30f2e50bc4a4c86512911c463cb871111ea234c4a4c9212861208e8bf9607123d1e5e337939289c7046404f86af0ef61d94b7e8c8d1aba2a6454a8d29179e1b24286836d05c625241dc812714aa59fc41184e322d61cb439782f705f215441f985950b861a44682825d08ae0e443cb857290475bf45e7836d05c625241dc8a552cfe049c2868779152a2a64357877b0eca1ce41c384e322d61c6c396872f05ee0be43c985510aa60fcc1da85c30d222d44682827108ae599c6ab86030ea21afc6a786a11045138e09382e306da14343bc8739068e138c30187512c0e1c4447f88552d453ac6295830694ab049c39c8351045e355c3a8960711fe4d9c3b64949adfa2f3c171836d0a1a1de439c8127079a2524a5394a51d6245ac99a8a551aae054c993886525613ac65e786af0e361e4c546c3b516a257dc6a74a5585c61de454a8a99049a08bc8ad91671aae052c0ca9327076a2194aef8b5092930b8c3bc907d06a20ed41178b511aae577c9938864825318cc302889b12050466b6c809fac6a5bf404f8119079a04a44a48c8b077a358a4a4c09f02320f340948949077a5ce24a4c09f0d2e0464b7e8127079a04a494b832f0e72323454c8a951a522f3c9df850d05c6244c99384e31aae560417b82f907e6599c0b18271014653b2094d6fd0f761ce475681291a4e322c5e68d6305c61d3c1a684e9ac8e247a094c7390d2e04a4b7e974282335bd409382ed013e5bf439c8119077245ac8d3821706ba592c27193351909138e1dc83bd15190466176809f0e72295408c809f2dfa1eec39c85c308ba0bb43b283cd0daa47849438eb122d6469c75793cb09c613a4126835d06ea01e4a0689488233027c36b96fd02325cdcb93890d21fa0d34ba14a8da66a) (ReplayFast.packedGroup 6 0x4c0e1d99792a4bb14a47c7486190c20e2a910c6cd2efd46d605e8176a2db19ec3c94a978d76135436d48a98d6e1b6a42cc083274116be0548292871b1ecc1c6456f82560d0a134d6fd04d112b60b381c6871b16bc8da426984d248821a1c0ed268d09a6134976f004e22a2134c26906860eecbb784ad1a8d09a6bb780270e7209a42d5856e84d309a4354976f004e1ce442c82c3071a5b1c317925c871b0d0cbb7802706ce0cbc1c6485986865dbc01394152d4a4ca2134c269244115be1dd885884d35dbc013962504d248821c9c6990add09a61c982690f7222a61dd87390b562166981885887274884134976f07265c646a3439384d21ee439c850d03ba16c41c9466d82a6588a1c9c3bb05ca17dc2ac93172e1223fc3378ed922360e4a134d22107761ce4bb782e5004e19b413485a9248e51b442c4269868609a242cc36710e223fc1ef931703a25e42336d76f077619b4981802706ce1ce443888ff07be4c5c0e885590b5617da336c3672ede0d0c013832f1a825b0c1c6d32916920bfc1bc83b521110d0ebb7857f0ad22a5c013850d07760d9c39c875305ca1de48b6885910e223fc1a183df07ba4c5c0e880cf0ab254f4454838d10ca17dc47a85950cda15cab8cc3bb09594886910809ea6532d249948bc2a44315fc172875307760d9cbce88fd10ae0d0c47f911b0ab61ce4b8c9221071604b413193a084d35dbc013832f06ce5e7c1dd82e5076a0eccbaa96c316822bac31f8268aeab34b45a1975517795e7e3c787492f3d5dc63b09770af534edc5d457a79ab6166469f57a585a6568abd1c58516815e8635487b50f2153160d794c4a43b1ab4364921caf3f0de4844579d8ab61ce498b579b8d8e130abccc4d50dbd5e5e26c86990dbd5e5635c86da8cc31a8c33057938e921e3abaac73705ca0d840ff95df2eaa2192bc8c5590bed5e3e2e19446abbb1cecaee578d8ef2097c34d88d6af17085cac954458e6e5112bc4c8c5129132c626a84d919615d663bd9758af0f13bc2d985f8ad0b1aac27a844b08865a14a2657858b5a17ca994c6b126515de636a9778af0744aca7c578186ce4242bbfc41f2e895df621b87deaef7099c36482d305714ec634782ba840b079c9d88204aef302f415d577782c200aa8bac6a90f6a45d2bbac78b0d522f4a981d11b260650faa36c15328d95dce2ad809eaee3107c2ab576f8e720f043a982e50e22252446287390a3a4c5abb6c6c1175d5da612f97688f431b042ce87a0a48f15dc2bc8719248d478e17283c123c55dae13382baaed31ae4a20576781ea59aabb2c6c30c515d8e27a85f8a62716b4989576182c602e40e556eb8ed61b6c2ac96eaaebf028c2318490aebb31642c88c94ad1f231439c86012d1d4c0e0a99302aeb74e4491d57598daa4c82b47d68f11e94c56303931493c71ce44f15751803a5d42a19c73907fa50cababc6b92b9d5d564288304a6971aac01e80372e3e4d2aba9d6670c595d4602f810eae9f00f401b8492a68b4d14489574d8ace154aba5c41d02e54c562899314ae931184ada87190ae9584eb09834cae8f097ca2057458ec216e428985570a9a1894ba1c11d2b7d5d062248500ae73054c89343938ada0e4ab47c7390c7e5a3ab9bc25f26c6484c1c554338c7e50cc9ff573384de59361d6964c89d33ab427452af8e724aba139c1790b7209cab93c6350c3959c609387650e321c6cb3851e98e9e47a2b92c749074e4aa2b76c6070ca63b72b5ed26925355a8e2ca8578ad1b0b8c12f81ff072252641845671a95a469a180c63f0d2a1d3c39c89231242584c92a88c50c260c043b6561f8b2a1e72b09c63f0c021d3c3ba87391246248492a88c52d1e23d2b07d1e10d1e0af2b03d145118157ae3a483b30f1956de317861eab2b1ab414b457d8e5e3db4235857cab03583cb098574a86343f48a2943082db05b4236857caa4f18cc48152d7a65a4b5ca2346218d7a1882a56c551295a155aa76c63f1a9152ce34a88d6a94f1c5c8b283249a07334468184d11ab550463b28513024e16e42a853ef818a53e27b6c2f71ed92c0658093cb8f7e1e421f6c3ed2a1215f29e1c0c303ad218e1de8862978f4bd45e353938b7e474297cd50d1075027e04f8167013e4a662dc912ea4170f1c8485203a42623aa8a0c6c12e79348e3538d22a03f159cb494eb1a2365bb41bd43f18aae10f41f84e9582de0e7c347857a9abb00ec01c832a9a471b042289394985b1a94af64bf38e922bb25e3c74928210e568a295de813f0e5404f83ad013e0594901809e97131af48854b75874e471245fc165078e22fa576cb890f1d2a4e0c081cc813f2a4c04f967095272a5c3a78739077a29541ca8c2d17e6348c5db8a930a1a114c5ba871105be2f1c1da8aec978f097c35393950d7a0f345e393350ec608bc9de811b27860d4a691cbf307660e525f9ca97072a30b42c28bf2999b0d348f694b2991b08bc1e6916a985f0f348a04bf394aa0ef45db874917e61e3468f86a90d62348c6178b3e97e729545f98bb6985b295404f8b9b0766027c52a8b9b0e920ef4616878d19921aa43588ccd164a30be16493f6985b027c52a8b9b17e71d243ca8b898f7e1aa43c94a97adfa2a5a580c3cd2bd52a5e694809f0b0a334a4c1c2ed0dc10fce096930e872b1fa404fd0fb072a0fcc1d68983152e0efc1f9809f1aba))))) (q (q (q (ReplayFast.packedGroup 6 0x4c641de975d295b579463b51598b0e1c641de968318ed448e3a892c91205336e63b915916290f462c683cb8e9252b46ba8d710e260f4436983cb0f4d0f463a494ad1aea336c3e086c51ae20f2c3a48d7119b6027ca568d750e261eb42df965687970f441e59122a95b1d246b88cdb0f2a52b461e8269192a0f1c8b787bb062e0efcbc054ad8e9235c466d809f0e361c6438983cd024e469ca5685b92caf15fc69856158d8216743cc4b178b6a2c5a66dc7491ae2336c6ba80272e0616d464a8b172c29336e3a48d7119b60f1c1e69122ac2b09a461e5123987a09a464a4d0b83ba17e266dc7491ae21c64b0a86c11a16336c8918d3099b71614b378cdaac2b1d2498c8c9504d230f43a787330e320ef48d88921118a595c1ae96150edd595e38d91a6ac1f248c4909255118a327aa9dcc5904d2300aa98cc3f04d2325aa1dc6350c6235c2908cc7f21f716146304301860247a264fc74f13c53276356921099370db41ee4c99893e3ef2647c4492a7532161b6873b0ed931e623391b498d70b241c94c5b82ce449a5c6c16727192c5e1e8953081c7038c64745558e9e1e62111c6a90f15038e0718c6b0aaa3212071c223162e038c89e878b18b61aa464c965719352c5e6358c852dfa327c07187b51932326cb2b8c5b171a43ec63c422398d63214b7e8c9f0b62038c64d82230f6a1e1c64c9657171a316cba48c78844731ac64285b122620774ae48c79162e1a842c282232ec6316a635cc6b0afe31e2635c58d22623272071cc6b01c616dc63c49eb85c21d1c47940e381c627ac2bf8c8481c7161462d4091824e1d942e186d5017a0f3461781cd01c650ec11482252bfe4d7ca1a85510122105c39782bd11da0d52affc14d00f210f4ad4c447098150ee1e685c3233a45acae8841b04e23db2071c0bd0daa0394071960e971b15fc2c28c8518b61ed4b6c8c9919362e34a1d8301191d50ee8f4859d13d527b63ab943a84470774b7e8c9f19361d3c2d88c99044627b464787370c7e5bac48288fd2bfe43f462d87992cde5794635859d18f127b6b7e8c9f19361d3c64c88e9117a23144f18c8e8aab155464e49ebacde31aa2aac5910b0e316caf28c788447088c64c86b92dfa327a111d7af0446059c63c4223adfa327c3608c6b017a170c9458c5b0d6a27ac4f695a904da088cbbb8581190a13bc0ee84c1039a105c08e8554aeef1b0463580bd2516316c1528581190a45d42c48c9c844756a413682232f5e5bf464f86c118d602f42e1928b18b61ad44f589ed2ef20b0416b81a10b02321427784c1082e01e42b285f4ab535bf464f86c118d602f42e1928b18b656a42778581190956a6bd796fd193e1b0463580bd0b861ad44f589ed098a05842324223af5e5bf464f86c118d602f42e1928b18b61ad44f589ed05aa56a42778c852eee5de411197ad017a170c2338173083605dabbbd6fd193e1b0463580bd0b8627ac4f6827104da568420d9776ab530b5405e84c52b521a3c1279778af5f5bf464f86c118d6170c05e928b18b644842c28c788aab15548bd82bcaf5b160463c579f8df61bfc35487baa3ab08d48ea53d1900e20cc9e85617a0ee3dc4296906ca5b7181431992da9cf70f6484840df81be0b722aec6ab0df61be427a87ba8a3b09a473d855d0a3a0eb45ca50f9804e44f228ec55d1cf60cbc1bc826905c21ce41b38753075a0ed458f90f9270e213442a8907262e5e7404f80271d263a3c28e8820a1f307fc64b455da10639ec197837906ce09a42ae87731d1e43e45ca961712261634883809f18c6161caf28c80a1f30d9c74787730e720ea487c961712264b842c68b510b0e52745a450f987521ce457c92e112262314bce809f293a161c5e1455da1060cbc1bc826919562fac87c979f05c21ce41b38e931d1e1572bcfc50d293a351a87ccae315be1ce41b3809f1d263a3c2ad970b0a1a351c1e382729cf739ec841832f06f25e7a841c0270f7539ee87c832f06f239ec04f836704d2156c23797ad07fa41fcb829082af5b481464b579f86ce422287cc32f06f20d9c01390889cf71ce4197837904d21d4cbd68e7b013e009cbcf8c63146228d466e817b2b9218046638b310eee14343804e7baf3a0d9c47f884f11fa0b8439c8e7b060e149487c57ad84d22e545d389a3134a2424bcf8bc30afe027abd5c45d09ce122abcfc027237543e673b941a921343e448452b9a57215ca447c6ab23821cb444791e4a573054c95c51eb89ce1b1c8f552f384de4bcabc9c1ab057551b6355946caf235a0c6a356bbad7649b2b8fc45311ad081611a8204a94f1cb4a534e95875a3a5265dc777197547963c091e4a6371d0c98d56e588625b928acc77f22b15a263bf9688a2af1dfc8ab534ba4f64d2a98ac77f26294cf63a1933c8c431d5431047a98eba1ea2b5ac6ab2e3d4c863bd932082eb1a240ba50f78e8643da995c6972d693d7e2de8f5ea2db1a849954909875a05bc1cf871b22da2422bbfc04524c54b1639b92c4aeab18bc31986251b015c6635493b6a4df1a8499581ff24dd56ce35586f8ab471aac36480a905a6099c14b848d2b66568a9fec6a10c664cac9fe8604a48f059c2d59246ae13111c28055c98d625722b63c4f5092212349e6845f28b65132b52c6c9289951b627a86fca82b139c25f5347899612422d4c5a925d14ca631a863317a5) (ReplayFast.packedGroup 6 0x155a190c3210e9205e410287192d52329c1f6846d1a32431c6a194371abe166c27183d123b5138e0bc83ed0e2e1d2410283212d52329c23690c71a86138c38c891f22362d9c65383bd2e7223aa863cd190d821dd43008457077a22a449188d70d42198c5b348a98b3a476a236c17907da139c235c45d254d0fb63a48ced0e3216146a1968319da162c6af43d18e925aa41de8ca686431d241908b6704be5aa46534321875e05e43a482d30642350c12e8585230e33b2190c7490642329c1d287490642329c38d825d25b10c8633586650e9205e410287170e2a097c5b384e32bd20b4c6768321189e1d5c1e083d1277607e498d93fb11810f463a4825f075e2d9a190c74904be2d9c1d7874902f2097c5b3871715aa2b5c38a95e908d611b4104802b05a61c6c9dd832102e65bea0bcc8a907da081469e817907a21a743ca87490e6645dc8cb8c7d2bda30948f183cd0ca634dc3dc8631218d465e1e888a922ee34f435c8a6b14da1ccc97795cf184945de5358a6d077a31f497783bf18490fb68bb85950e324ba491083ed0b6e344a1f6c20525720f443ca87490b921edc8bb92210b2a465c65b84ff07fa136486a816707d9465e38c9196a57348848bb85950e325a6c8cb8d00a44345dc2ca87190aea0f448bb859b0e3211849109683199d48862c88179a2ee22a43a487191a8605e4b418d5e82f308143a48d830d2a22a46a1859507a21c642e4859b1a324e3491092b902f235f465395fd124645fc1dc83c12ce2313aafec6b90e321c4c3cf88d511e21b6c20584cb0aae06c426051778e9257f48bb8d5f2cf2162c6765679acf254ee38c8c5aa2ef081494183d12a761ae448690fd0f321d5c8ef96792bfa0ee41e8871b0b7245dcb3883bd17f159e6afe88a90e92350c2c68d24abfb1d24454969b1a860f44a9d86b9040a40a4afe56578fa24a0aafec8a907a246a43cc8d370eae478c612553baa7622a4b4d8d3caa7735643a4858d1b0522a62c388a8a95b340461892d7a3ba354a454c8a90e9215fc6af48a98e92161c45485852cde33b295cc62f0c624cb46be48a98e9208141e888a90a1a0ef430085871b06346435d859d08ae476c491891f2f1a1f4c5b385850ae633b40a996eea053468494148a987a21dd410286010e9214342c38d831a32329c34a86bb0b3a115c4548923123e235c3e9825d257122a61e8874923b646a41df8d7d23c6313a312c6b923bd0f46102874907a236146c486952506245446a90290c4a35fc31888a88c4b0f446c287490f723624b548ca925ae2da48148267040a4a0c4869145122a235434a87130d9e478c62891c70cd61b7c36d82c30c5e18942a583af230e42bc1fe8ceea5af1d241e88d89040a3614b548ca92506245446a87332d7650e46288d7f23c70f348c7d62d1e0140a63a48d890e3240a468d84d109aa33bc6b094371ad540a626587491b123d7c6b5c5871a890f4638983d10b6a03a22d4d6a70db50f463a487130f82563a1e5d18f0f5908161e882050b5235ca102c3d1040a4b5c649420587a20ef41e591e318761ccc38b8715079a08143aa86bd23325cf434b86a316ae161c6b58cd92bd21184697420587a20bfc38c87170e2a1c4c6b28f01045e0c5c1859047040a40a28f1d1e307a24b5e1e5871b26ce161c69751e387a20f2c3998c932dfa35cc8b4c75723c5456601387c08b530f441e587190b22163466c8d4d0b0e16a46974cdb8d92455a1e8c3cb07a223862c6809e8aef1ccc38c92d687a35aa41e891690e9e1ccc38d88e10b2a15dc489890d118a43f43cc879d0d820ee4b1385ad2bf915de1e585870b2215dca568c588aef0f2c8b4874f11c216542c383bd0f3a543c48f865f223615da470c3d10d9e45a43a783cb0e661c5c470953b0b224b8466d83bd2a1e197c8ac91b099b7336c62c5159a2d21ccc1e888e10e9e1c6c8ac892099b7161c66d553b8e9e1ccc38d891322b323147b748e1a2d21d3c1e596572bfa1b04470890d21fa45648d848e18796161c1e886cf0e661c6438b859125c254ec66d92e911c1595e1e583d126261644a9d55fd98d209a460953dba65a5e3cba19770a2d345a41e893db0b8a45a6afe9531078e45a2afec3cd22d13c0638d87131e01480e9019362a66b4cd429f90f4a2d34c641e895311223049c38d933491c309a460f47a781521accb6343d191c20f4404f87a71222009c47d491192221b248b4491191c20f4404f80271ad224446b786530c6a57f45ad83af217545a647083d1013e009c6b487a7122245a45ad95fd87961ccc970890d0d4a1c6498c8c9704be5a0c6998cbb1a1a59bcb3c5169aef61ab416982250df21bf422486589a0f1aac8f247a7922223843d393192a611e9e47083d1013e1c4c36980270f4d244647083cb12220f341e9953092230f2401485871a6523861e8809f11c20f1c1dc83cb1a0e1af48bf891f0b22244462c8587295924463e8911b0796161c1dc857787964d8c2c8874f0e661c6491d89110d261a5c0a996572a7632fc50d8a17164e335c2bb857b04120ebc36482d322d257f2b2bd1271682198c6964d0781c609a41e68c3691c30f4404f96572e060f2c38c8d07123e1f442c893632d06077465f8b4104ce0ebc47083212d21341e3a7871922fe46c43ce8d2b0d8216548cb8d06ae07161c1e5565787a2027c1e585870e92)) (q (ReplayFast.packedGroup 6 0x3c1c83582792061488624b8adf15c6039c280915703e64dda8bdc7130e92081401481190c6636048cb863f1b0e009c317925924421bfc1258adf15c6106495e917aa443081408c8749005218fc6c384f519e21c642c29790a32f18cc31f8d871b021b0cbaa49118232570401496a918c609a460683cd00520464ae096a918c609a44888c0c87a3161c9778cc6823300a41e881190e3248848cb490ba822463421e890aa32f0f443a49197259a4b442db8cb8a5a304642ca83d10e324ba2966c02926360f428cbc591232d4abe1fe874f0d7218fc9ff96ad1182495487e890523620f543b65197a55e0f443a4871b232e4d9c63852af87a21c645c6820500520ef4671976f07a21d2438d8d1118324a9ca08469f8e9e1a7a671cce322fd48862cd92ea91e318cc478518ba31647828cbc719171a0f4287dcc0f2ede31922bbcc7f2ede309a1e8c3d1040a00a42bb874f2506244c46292e68aef465c01483d1040a1a7487d976f023216543a78733077a4664941923b1842244c36088c50aee303a8cbc58707a140a61de923a8d3f5784a2243d18052046434f8599013e167410287490e661c6c38c919725b6240409383d1081648848148d11254f0f3499a50298e9e40a2910c02902321a7c2cc809f232e049c2ca83cd017a07740e651978052046434f8599013e167487d976f0e9230642c2966f18151a7e3a4802921f65dbc613871b077a0f3434f92a71a7143ee3a4919721f65aa463f51c9877e52f4ae650fba32e5aa401481190b32027c2ce874918e259bc87d51a18b3631928cbc58700521d3c10287332d524a0c489890d118a465c87e8bf1077e57348d8917f0c5e1b04071932d18c9465e1e680290e9e23148d0935101c5450634e863f25061ae43a789151226243446a88c521fa1b743b683d5069942561df9140a05318cc96488f0998b2414b75469fa44245fa1a2c63f2ced0c7613f80cb04f50466014834511c200a43a78345063a1e6436081190b0e1a7c38c9437255e59bc607431d840a40a41a2411980520d144708119063a16c4014873326161c6438985590a5214ac2a6854b1f1904662d880290e661c6438983672616156429481190a990d1601482050e661c6438991972ede0efc1b3930b266e1564bb98921118a18141a280e30b6215342a58cc50a524252662c31722dd0d160148733232e0efc99b8921118a5734317885b26165dcc2ac83670e9e1e543a487190e2616c42a685510a9604441a2821724b21ee4662831d2599465e3a492af040a00a434f938d188a4b448cb8c4b0d9e273c4e6871727b6027c2bf8c2708c2455cba291c904da5d2a9edc749255e081401487190d3e4e3462292d1232e312c367874f0f2a1ccca1b966f0b62309c60c850d08ae5854490891f118a1f4c3b585730c5e054cac9855d054e0a949bdc1dd03954b469bd92d118954e36014874f040a1ccc38c87130c6646a449189210f3e2314478876b08161564bb985b10a994dee2ac97730b6213d459e537788c205cc8e452af80524abc1de9337124223143a792e7879a4b9a957c0290e9e08143998719255e5bd40718633235224849b2c8c525b61daa973c7330e361c6497352af80521d3c9579337124223149a8c7330e363dba957c71b07724a9e117916aa4230efc1b383dca3db31c4bb78c18a30f312cbb78ca299c747b4957469f8e36338c9b391870d3e1d2495396f519c7461c3a49133242244cc8c3869f0e920ef495383cd19c54a9e6058585184d338e014874f0f3a248446291870e921ccc38d92a72c4e338a973d1a706ba1dbc96dc55912025dca671cce30b0a34e28c3c0290e324bbc8c3869f0b0e1644b7a8c00a30f08140148ce90b0e164462a4ce98e9e461a34fc69f25ce00a43a782050e921ccc38c8713077e0d9c98593372bf21564bb9892119d2216c46295cd0c0a18bc9a8858525b6338a9a8c7190e2634e496dd2590b624d9234fd2e700525dbc197874f040a1d2439987190e264d44630922906ce4c2c99b869f07fa586c96d85592ee624849bd8ca301c616ac42d862f26ca49629a8c71b26cd4b9e014873325ce4c6e38c92ef8b1a4baeb41809ea5cf161c2c8976f18aa0efc99b891f02ca1f4495d92e1164533a63a48d3f0b0a33a296cd25109bd4b46b0791e8a5731a743a786332352248c4909255118a5bfa953d1a9244324848d0c8c5233600a4102871b0e26549cb678604a30f4a0c48690fd230d465e3a791e926a251128c3c3bd0f3945de1df88dea24f45fc69b50c78b864f6a7c1c3bd21510c868d091de805300a42c6832082f35dc420f92e72692049423240298052161c1904029805205e4b548c7c805305e4014969b191105e6b7e832102f23e0c6b550a9a3be1e7433593769f070c84102869d0e6657b47c1858718493e0e19082052506245492a83bd0d3a1ccc8cc83cd040a0c8434e85871a6e0814399871b277a18bc3088f01266a0c5c18e90a90a5a3e0a14fc2c3057905e619096fd040a1c640bc8d61077a4b440a98591224e333a0bcc321040a1c640bc83bd25a2054cb3d417982f21b24b7e87170e26009c8638cef0d5613d4230944d28da455c2458259053e152c222862d0cb1431e2c883208b7f16fc07444e3aee25d0c996446d89ea17f2190c74906425bf46c443ed815213d4b1193df25d50f4638c87130b62) (q (ReplayFast.packedGroup 6 0x344c98988af8b0a339a456c3bd256223ac5f093b916c521deb1a88772c86361243bc3c71892481cb548be10f2a0efc1af87b906f24242434c3792441210e1a981b306ad1f9646f917f23b631246bb91dd1a251ede22e93b28f4345fc8e989028f0b21444a44389871244cc6924469845a570a07fc3891a4a03fc9c98d6081ff0e24692879501fe44c46af439d8a1a4b7a1c4d6fd1ac21e841ce8c89077a0e246af850d0f0a5bf46b0859d1a0216545448a870eaa1d5c6a98c31083e4d2436690c7254a02ee23480bb09911e861ce8c892dfa35841de8585199e1edc28687e50f411ede1c48d5f0b0a333cb6c8bcb073a3224b7e8d61077a0ed43db8b4c8fcb5bf46b0875718621d546a983891abe56d438d8c8c8f6f577c4698927115d1e86b7e8d610712357c1ce8c890f0b161466796d917960b8c3a387108ebf1804a59470d8146124a385c6010d3a22b494146d3a33e0e42339c6730f41171e3038658871f00a41d98aec87135bf407fc0ff0d3a353207fcd61073a32241de839d191203fc1c48b4d071e30c4282c2e52e6d0e3e6b080ff0d82340435e92d68713358435e8d530d8234041c48d59073a322416982672ef208bc6188d4d0e7a57b207fc3891ab235843c1839d1912151412e867104be2d3435682d325ce24346b090fd22fe354c36480ff0a0a0e7464487bb0dfa132cb108c3121ea08bc8ee840b05760e3c68043899ac20e7464486970d720e245a685bf84be0ef42a2c7850a8a1c149c74545a3621c0c3c243899ac215145e593c1122a243446a90fd04ce0e2461886b90d2e0e7464483bd22fe5bcc6a945459ac21e0c36b87b7071230c4973890d21fa0bb401483af073a32241de8ea51d4645fc6a9962d21ea15148314389873a322435c8757078246c448f87d125cd0e161e0945481ff03fc9748d5e84131a5c8d241198eaa585207fd6fd02321efc1ce8c8901fe097cae48b4c81ff5bf46b080ff10d20e7464483bd071503fe1ce8c8901fe0e1408c820905ca30c43868d590ef20e246b0875f25a234042df86bb257a34921c4c0ff073a0ef464442098412356207fc7050232356448b870b1ac2464c6af80ff0b8e082634a8d4c81ff0e7464482e518620b8c5e58a89150e097c1c48b4d0da60f3c5e383b12642082407f8fd68b8f1c2c6b089170232356438291931abe0e7464482e518621c343bc86d310862d34990844f0fca1aec2e38d009087245c08c8d590e0a464c6af839d19120b8c5e5802905be21dc42182c928520f740fc835d07660c92385c70b0232356449291b282334ba46af8119076a1ab4464826705a6260414a8ccf03f24cf46a652e9922e4b9e9418d4c82332d3408c8b4d10d20e74644926d1862245c47d8d61077a577ca058bcb0e0a4b846af86a92bd50466434839d191249b46188925122e04646b087af26c6357a95ec4570fc904661ce8c89077a04648bf91b11aa61b0487a841f1a0122be1ce8c89077a4af23eac7d5124a22bc4698f82a5a30e7464483bb0b8e30c2913c255041d0e760b2826f078e0e7491383ad259b5bf43dd522782ca4cec61891c105de2f2c1af8379078e489c84852cb923e1d1cb2352bda3b646a446f94aca4b309e46c95227ac6a30c41df96fd1ac148861af9088a347022c015468d8efe579a08cc1190eaa354c3ab8c3123ba340436086cf0c0e1e5412f870b0f761efc1de877b0d52502c6a6869111a61a84227867282331d546a986070eae30c43a6870b0e062a24543868d0d0a4ef487a822f04da09c4317841d254a5d4c7b68731024a04648318bcb06ba49bc6a650ad8dae1efa818c3bd1f0f4e44bad95c523212e36014803b00720ca2488c02900d200ec01c80672c7d24167c385312159238622e94148e93312c1348ca28b5f0ebc2d744198d66468a014c713083203a4014470f8e1e15ca20cc5c500510d1635d834487a310fc21043178d5a4c92102c6ab09ea118424540298052081404f858d02321d240148205013e44cc5c6420582321d2438c82052f221d2408c8205244e046418b802707a1081608c874921060c5c10283d18b620774bb1420587a2081434e8419023200a439987190b2224446068ce52a1e1d449b2891287a300a41348419023208143a4871b0e320f44482925521ee40c4a1b91af1956161c64043d18052106439995cc862f488410283172cae23fa18bc8e1005248842c8831708320464399871907a2161ca1b95cd185123864709220862f1c6c3a487b908320f348f191a70ca60c5c85d5221823200a43a49221195609a462987490232361c01487330e360f348f1916b234e5b2c6c052218e3646ba818c3d119e110668188205083200a43198119244216446725221a06224442c88418a2f71a3c2455031883240c4470c8e1005140c6818917aa32f41b4307901ca2f7081401484190c7e0464a9d85871a8140c681881190c5e1b0c013944ca0d716c438c87130aca04742a85031aa76106410280290c6604642c38d3a88331d248bd87bb08313c1e655826918a5106601481190e9245ec04f8419171b15fc6a3441982321d2438c8419171a347220cc02902321d248bd809f0e2608148cb854b0c7e361c31786331b024964361841d08323c1c37b86ab259633c2783c497005204643a49773040a1c5c91086f90d5a1aaca818b6b22ca33c4a32856707fa) (ReplayFast.packedGroup 6 0xca40ba81871aa600dc305860924b24b7c0508121005549663038b5b16c22dac5b487512b19354e13b933b076d05d6878872d0e2e356455994ef1af644a48f383291ea21a2433b8297076e05d491392591c3e0f5c1e28d5282eb259c0ba51e79ea21a1c34486770072063c0b9829726ee2dac98d8b490b12479c59853779ce21a1c33b922724b239b46cc86ef092239a423d9367adf233c292cc3db24b2386a96fc72b0d121cb433b860b0c120a5c0c780a1030e4d5a894cab31ab244a496f53658de23a429a8c44b0b8d44a66ac82d321e253bc396871726a20edc5c68329030a042c0c79128a6a353bc992cd590d0e4cec0b5934b15be16445184d7ba1e235646bd82d3264a4d240c0933aa6931cb438b83b7266b062c19453259ab235ec55992df9d421bc475152279cba38ec13c8d9aa1e32acc6ac90f12992521c33f8677264943c66ac860b25be1cb438b9335064e2acc34486770c163a848789226a66b2acc6ac867f0cee182c6c283af244e4c9637c87bb28d638c433f86770df217c437d531b96a2160c5a44ab395663b1c989c12725d13b1e7638d58a5df2b143198ad8a36f56246774ec78c5e35d633b867f1ae9381e5b4863316c12ace31786771ab219fc5598d75a1061be2559d0831566356431786770cfe1bdc7518d851c92183c75e8ab788825202559cd590c5e19dc33f90830dee095c1618d75065e181c5598ab71ad235cc31d863d0e6a46dc763861b1cb60d2c1538e07243a373c5ad92e112321f5c1ae8ea326e237ac076812b022620243f080c307c946de55c8ab501ce095c21d91b722125232563cac70c662b6a975c16b073d35d63038d751b0218cc6c452e98e3e1cb41aa82a5272d44a689492a0a5cf524c70d52df84a20b4c10752d7831205f495052d18b02351a964c4bd0909490e0b98d32a3f347e42c19242a3f334a42c78cc68e1b1a1c33b870c82e7182c30481729ab34b246ac802723f14b263df92a8a57b19dc38b818d0f254aa63038653239347246ac52679c923a441818deaa443181c038806f0cad47fe35b944a87a3181c30483d0a3f35bb48cfc607233d05ce0b988daa3a7520475d51d1a8d638c28e4c6071dba467e8ca863f0c6235fa8cac6072cba35ca8a8c72d0e2e0ca43038edd1c923a446f5830317bd44a638f872d05520a9c1a9510b81e64a82878c29903123d46a798e229b0b182c1428d8384a2083a6bdc67f0d120f34a3b81a5057935de71894e91c3d0d3e1a782bc9ac307fc5b24d598c0e35643298d609ab335646bb8d4d05fe35bc30592f516ca084c0ff8e3b06da16d2430c25f05c60f6c1eb8861253535665f28d831ab235841d98d4c9ac335bc3038d611af535de6b786071af635dc6c28f50a1cb0b8c3a2825f03fe4a6c9408304a18f1a1c33b860908823f5e24884069b0b35bc3038d7b0b6a18cc6c292f5076647fa7a8cd6f0c0e35ec6c186530b6a18cc6b786870e561a2433b8f511aa22f9472381ff16ca4bd414b8d870152061c2bd8ceb0b1235027a8c3b31b0b1ee4b764d839ade181c6bd8d778b6a18cc3298ea081f703eca784d618b6a357e3198edc8c3f1d4439b86332592187a6acc6070ca5354e73f8e6307b638926a6c0270f7934f6366841f2b8534960368d13888e141a680c4490b8d2f7e5f48bd90c662f7a673c67d0d0a1be2667c0291aba4aa2650c447232932269be89128c4346a48e986209893027c1c44be18d4a543a5a6c6752b4d27d62ed85d921d127a6bb9876e932f3db4894465b8e261c6449242238446140a1c6c9fd18922f844f28997009e012c2ac873913d227741c6865b1412278428991030aae19ec38987610eca1e2c07189a90f6a27d431a91c893d32d345f089e5132e013c0248559243232244fa89db286627a232dc9fd0e722d341c68a092c2a24842c288c513b61dbcb6c836d12e10e364fe804f0092018403187b10d960e34071865b13ea18d48788f53094a439a624cbe113ca281462495e50b0e2782644c4e5098131266248a04990f3d3425290e0989316444ed4c31a1d6439424f8f5097e71b4422e84c897c31724a724bcba352038a5e3c6c7009e012422e91f896c716344f24b4d8e9e1d4450486cb01c5265e2d894e48eb71d444cb45558d821552365c6cb0eb659a2257c6c70cf612bc37b4a89887a111c25f4a8780764542520c757077e499a492c04b009e155a487ca43148200aa1e5c3cb0b2a243c1e383cb8796329472f8c870b3616dc63643cb87a61654289875d0795245e03e9460920711ec25193a2919304c49d048af87b242aa43bc04f2ab921a6347867d2e9d1f9635887928b6b16d43f291311a7916d66c1858d0b691f962da96fd10ee17243f2913716c51f964348ca10b6a5bf46c28599115e0ef43f248af90d232842da96fd1b0a21dc2e488af071e2f82457c91f223622b61de95de90d321dc1d696fd0b6a17245f988772e2231241d696fd0b6a17245f087bf10d121de2da85831b0516d61c488771b0a16d401391d090ef0e2443b8d831cbe161c69e4877915a054c43b8ca1077a232448f911b115e5b645f095df16c60ed4b1148af9cbe22bc69e46a78d7a097c353910a9193077472f8d3d22fe1f946bb85950b3a344c3b086cd083e4cb4316824f0cba158c27585f4915b21dc65083bd1cbe34f445688d3124e45fc3f28d770b3a)))) (q (q (ReplayFast.packedGroup 6 0xac0de8100a21717fc9b24e13a5ea17fc30582131c76355c1648e5d1a9e17fc8cf8e8c9bf714745f44d4fa442597a306c0a12cd90e7e303860b049e08c20b5c5ff1cf23a5c0b5871725ea17fc050867f0d121cb4b368325294e2accbc98f5082d717fc73c92590c1a05ac93c8d4e82d717fc0b58e7924b2268c6a7416b8e5a1a241cf8e7924b22e340b5460da6aa18346fd85ff1cf249640d981a7037a384c7a88e231b82020c15280c31c9e02bc3fa882922162f645f58b9529921cf471e96bb269d442e396860b0e2e2e341928327269a442a306d3550bfe39e405086890e5a19dc303860b0e2e0cdc7278231228e093c8b183251c7a3a8457c8bd917d62e5430696baa6ab17fc1af8e78a4b3012c0269258a64b1adc36e531b9bea381430d8dfea5df058c8e752eb86be4afe0ff8e3aa4b337ec19b8e4e9bb337646f452578c125b6420351fda3fa3afa8e9d1d31c5117fe2ff80a127ae5202921d243086e10d47645243a6d23b4a8fececd0c3639528e9ce1d0c3638c2894c46f080d356603194808bff17fc05091291ab1379e29485311bcd465621884371d6d381e72094ff1ca135666ac8e07210544a618a8378a1e3181c305945c9c8714ac75b4e07814219dc9db83789ab3390c89445ff9ab217fc050867f0cee381c87891950f7646de33b87170f2546566ac91950f6a420a8cace071ab217fc050867f0cee43c637c9681028e44a2703cd590bfe028433f8677029e43c4703814f0cfe19dc2f596810df543c60a780a12aca0dfa721c14f1ab217fc050867f0cee381eb4086f89b3b05ac8e04d838bb231226acc60b1ab2094c10792f51aa20c4c6a68ea29ab3360c33b87170f261ee46ac4d839ab21ee405083b306f135fe12b96529ac33b7475e860f1c9135662ff8edd1d7a392430791951add355e6b78d6117c9353e344872d25d534061dd8a069977181c22492be8bff181c050825b26aa19622add16d2c0e577a18bc43309c1028605086770e2e1e2c6ac80a10ab6340418b8d4f0bfe112cadf80730b8d17fe18b855b1a9e356437780a125ea1824a2d8d590ab6340462483170d0e19dc38b8793276e122ca4483ad24ae32ec0c088db0bfe3ad42948ec88bff4d842eb85ff1d6d32ee65d8e2a9a9f19fc33b8d590df602846808c491a9e3b4cbb98adb15b205cc2bf8d449a9f111c2b3814f029a47422adc31701424bd46ac86870cee2acc6a787b50de21bd46248d7f16d2162c2ad8d57166135fe7238d831afe35cc0ff8be89aff31246bf8bd90ab60db4769967f1d1935fe0ff8d7e9b070ecc7504d7f8d0e19dc2c5855b174e355e76995d30915353e56380a099cb112c5e245ff8c0e17fc1fe8cef166233945d38751280117fe2ff86071ad235cc6998c9717b21d443bb850d05c64de48874d018f6a19fc33b871717be528c37e4cbb8e3e1cb42eb85cd1c5a38bc22585c7049e14ec1ab4bdf8cfe19dc37c86fd1ce2096c6804bc584b2171a222c6071c0e2d6a195c60717890c5e05084451ab219dc38b8317257a2b1c3da86f50f264edc0c3818f262600dc395872d0c1618248fe94a50286017c0a7810100563124a4080a329120cac71584751c4d2b1e33b87170f150c5e05084451ab219dc38b83170dea1e2a18bc609062e2b1c203432b8c0e0caa563c6870cee124218bc6870cee181c2478317065746dc66e43178142356431786770cfe1bdc3da92f5088a2acc18b8ab515720cac6a74ab38c16360a222c62f0142356433f86770c0e1bec37c87b5088a355c5598d9d0c0e35fc05092f51c0e1a8456392ef1ab21a1c33b87170f264edc0b983ad17be3514654874503fe097c2c091b709ce124c68d83f71976230430a4d9d888a18cc30380a11ab218bc33b867f0df21ed46ab8ab325ea381c56392ef0d12182c38b8793075a0ecc0718bdf042657dc0ff836d077238e491382b907b2529411295c71af5355e1c486331aad2ace33b80a10e2e19fc3178d590df211143c9860725ea381c3da860b031a0ecc5ef821303fe38e470d83db0bb238ecb3f8e44888b02846ac862f0cee19fc37c87b51a9e0f0e55c8ab502e615fc699432b8b02490a18bc29b0c1e11d4721429b9b4211ec75a40a181422acc6ac829b0c0e0cac12d8d0126e24c6c33f8677062d0cae38f867f0e5619dc3038609065601dc12b86fb0df21eec2f584ef0bca10842a6432ba6e23a8214dc29b1566420c76e429b8142096c14d860706561964680844b210606348e9432b81420a6c6ac825b0cfe1cb433b860b0e2e495c680832b269a0c5e84186fc8537182c05083c321e20dcc14d820f06260c5c6ac429b81420f0c87883731566181c14d925926e23a8432c8d01088a1a1c33b848f0c0e38f46ce8e991d3a11e459882791cc24c6ea6a8ea2a4b3028455992592106181caec8edca4b349648639480a4b3420c89451d3a8fe17f4624429b878643c43448677075e0a6a894d4831bd543c60508ab30d1219dc6a89257294a43c414d829704ae47f49b8814f1bd23b4c29691d2a1e30edc7504e0fa3f2358a1e1c71f0e5a0f0c94393249af7364c70f82791c35354e4b4896702d505d67078e1107b6382a050cd7b225243c47a894ef15663564396871723ce0ca40ba8037030e05cc6a980a117d62be45e180a90b122e9a050cab321e235ec8948f510e5a1c5c6ac94ef23ce) (q (ReplayFast.packedGroup 6 0x10ac71dc53f1d65381e1ae885d104a0dc242ec72d0e2e361419394c886e3378409a94b90472085c0228e4103ce0c0c10c8831105e209c42e8e0706e20d4c6fb87cf0c8a3aea6fbc60729aa3af21a9c2391cba39040f38ea31cca37dc1a98e27105e209410c43539bee389c1a98dc3018239c2412c337066237f40d38ea686a737dc713882506a6217472e8e4100a608e41548ea706620dc474c8303031637821a9ce5d1c82085c1b683671c0e38ec9a78dfd058e39941a98e271bef0f5c06194df1d4d0d4e1ae871f0e5a06946e180c71d6a37dc0d383529cbb39747328ea3819e032c73cce271ce33684736c18d1d3139766c28e989c770d7410b8111272e0d9c1b68e411c0e4d3c13b82c71cca37dc75a80cd1b4238ec0638dc29c771a1c33b8e1389164e026fbc6072b763aec319863f1d7a1bd46204de384b21bc432b4d5f956609dc04c4d53a1e2442c7408d4f87b63992680c04b2541314611c8337043127563a2874116b121e643c917e869f19fc344834f073d274606180cf1b7917fe6f18e78878700e496b43998d721af45ae432b8c6618c42da416b9bee03cc6ed410b8cfe1a24b2840a182d60ee433f86892ca205ac19583991a020ee408585ff014219fc344860707762e541af8e790786274415c82bd1cba451c1ec92df034a38821ccc16b07721a2439691aa82170e640b583b9014219fc34486070216451c15c8ab305a61ee495449d1992e0e64655873d0d3a181c07182c305a6329431886b712371b748de9192821717fc396871706522e340b583b9014219fc344891b009a442c08582bc923717fc396871706522e340b583b90cfe1a2416080490217042c308c0b9239d0f0e58f8c970bfe182c10992bf17290e6697a83c307320ecc1e185ff0e5a184471d8d9d1729184630592f504260f0c30886890e5a05ac1dc83a1065617fc48d92eb1aa5246e55a8d9c8c230cac2ff8c9725d62c7a1ccc32b02d60ee42ff86890e5a182c1cc8c97163e184410992eb1729184633f86890e5a1c5ca53832515660ae2222ce8d066239621e1c16b07760cae19583c321050cae05083c302d60ee433f86890656442c16089d7187e17fc396871725520b4c5858ab31d22392475183d703fe38d45c09349065218341d043c386564bd41e18bc5158d0f0e1e1832b25ea2acc0508b0b187e391c0ff891b1d410f0e0508607188e111461f432b8142181c6238c3f02d617fc19584451d1a0f54736432b82d60ee4050867f0d120e7c15c416b8cee1c5c195878b0bfe02840b5832b07863a8c7388c3f0e5a1c5c6298e130c5e3a44941891524aa58740fc93352cd90f0e1958ea3065605ac05086770e2e0f0c3c58c5287870cac050816b0c0e311c61f83c31abe31421e1c32b25521bcc31780a102d630fc39e869d1b0a442c16189d113aa17fc7488e491cb64a0c768823f03ce245448c92550fae18441f0842d0272034495a432b8142181c0b58c47187e0f0c3178d4f18a61a74941891511aa0cac16186f1264a31326bacddd07b6376a195c6890cee02840b58c3f1a9e314c1e1862f06564a0c48a92552c3a07e46ba82970d0e1cac05481870af65be26bac0a102d630fc6a78c53078618bc1959283122a4954b0e81f90e7a181c62389d70bfe1cb438b8b0b178a47fc8b68c4d17020ca40c591e69a9f0f0c97a816b01422c2c195862f0c0e311c61f8c510ea2500448d4bc58de2353a195c3c30c5e02840b58607188e274c4eb8c3f0bfe19dc38b879318a61a741958173186a30a42c49283181a24540ee966f11aa3d4460d82c30de21afc36e8c4c87870284303816b188e30fc1e184458c663142195c0a113a6275c19543c3814205ac4e98c3f0786314c97a8b0b1d42111472381ff12370ecc5c04445a5ea182c6c28d7504250f0e050816b187e1a7439e8ea12506245492a961d0c2207e41e180a1187e17fc396871728ea246c5c043c387ee02843438677031e36ac249847d18190cae2c18173185105ae0b5832b178a0f0c76392a905a636142ff872d0e2e0edc1948185031e042c5c68eaf088a539a5e2cec7078605ac6c285ff178a454401c8d9c978b0f0c5e2806b1b39442e303860b049608c26cecd9d009a19fc34483c723963672763c02706561eea222cab915c628244b4873d2d750f0e195816b0bfe028433f86890e5a48e41e18e3b1d8e11148859163057606ac8418e70a2c702842ff8607228e0e7c8e89349034e4b7a885c3c30d1219fc91c872d0bfe38ec6cec72d1b393b1e1958ec69c772e344d14d758d1219fc91c872b0e5a181c3058609228e0c7c15d82b9017206f40db935687870f0c1958e131aea1ee2709c67f0cee1be48e443c3814218bc22283c70785183601c860b0c12023c07a802a888b19fc34482b9073e3aaa1e1c2ff065605ac1db835f0d1219fc91c85ff014219dc73f8e8d290e0e7c14b82bb006e06f496f432b82d60ecc97a85ff0c1a37ec1958b5b0e8a11141e1862f158e1ed43778b6916a23a0cae685db2e29111697a8b5b0c0e2d842ff860b042638ec6ab86310ca63a321e1d2f50bfe1114746432ba5ea17fc30582130c1a37ec73f816b25d6384c885832b05860f1ca098c96865717fc746867f0cee1be43da83c30655442e55c8ab50c164bd410985ff014219fc39586890e5a18241cf910b244e0aec044818f030e) (ReplayFast.packedGroup 6 0x4e844028581273934866908d550afe34e26fbc677276e59fa6a9c82507110d4e0c4818b06a5042e0028de1007205ca07ac371000a378401c80f502c606ec08591ce86a7124c1a94d4f80924c426a5ce81066e354c7284bb78dea4f52412c6071a95195e07991ce8c1b1bbc32943719d720dc470a856d0d0e1cac2ba80051bc219dc30587170c1a4bd49db87930426062c7208e270b9e195a306c6870cee1834249872b0aea1fa232bcd1f176e07fc59f460d800a37841cfc18f1d310dc60028de106e2060c6d04371800a3784343872b0aea19dc38b8097092606141a9c7930fd10a6e2e795da8403012430641438292536a006d7730ac1001600281431d02040c121823f1cca2174720400586e2050c7408135000a37f4076800d1b420a6c084882504010a6e0a18e810c160bfc1818e411d320a34109400d800a37f4076804306e23ad40a18e81026a040c018860b019a080408482ff0606390442e94870426399475d94bf00190806076804302863a0409a80310ff6200440187e1297e044c1978337073e3942002c3711d6a050c74081350062012c32b8d4f10020d4c0028dc300821f6c91182011c820c0ca8281091c2a03ac14d8d5f8c16182401b91a284030dc475a83530062195c0a18e81026a00146e180410fb6488c6a788010096182c304803b04020bfc08480eb01de00ac70a808b0537368414d95668403050c081885d1cca010474081350062182ca4382131d76003613b94b0800b0dc475a83531a9e200432b804b02863a0409a80310c16357c73280051c8200ec07d8e1501de042417f8349290e084c74c8e511d7609dc14683c31b42488c45140059a9e20046af8e6506e23ad41a986570096050c740813500620c0ca8281091c2a001400680fb0fb600dc4138da104f208026afc1431d02040c42e8e412a0a06c470a435382863a0406980c71cca370c1a98d5e9a9f0dc44128d4e9abf0a9c7284d4f80620dc475a865702863a0409a87e1008e3acc29f8e428caf10cc2138e3b1d6d0dc60a18e81026a040c396871706e23854077865705fe0ca4084885d0ff639943f88d4f27de370a6a7c14302061cb438b8657065221747328e8107b60f5471381ab1d4d195e0a18e811abe389c6a78d5f1c4e050c7408df70cae370a6fbc3d705523a9a32bcd5f1c4e0dc470a80ef02863a0409a865702121fec3f88de3818653e26afc1431d02357c1a98e512626442a6afcd5f1c820dc470a80ef02863a0409a8657021220043f68e651cda368413c88a29abf0dc470a80ef02863a0409a8657021220043f681030c1621741098e6504ee228c6d0828d1d31228e03f80cb0131195e1b88e1502863a0432b8135020600c438f872b0e5a1c94303860b0c121c5c1818e411d3200ec42e8211290e4a241098349051a399403b8ebb04ee39446d080cb008a532c3f587df06363974759949525550dc674c837102863a041eb83db1d4e399415283531ca1195e3038233048e090c75d8e650de6112432b41439146050c29594dd1d6d3546122831a91473af40a185eb1c85157e03e809886e30604713434b8ba6157c451414380620d2c7288045104a050c73282371cf2389c0998eb51ce20dc43ef87f5109609dc6a88e991b421a1c33b848b030e4e0470a94f91b853546305827704f24e2472041439aa2050c6fb8e268287050c6e18d511b4201f46f1834b1ca2209402283711d6a488c01881331abe3904ab382350fbe206c3fa80b1099e075a6a8c1431b860d2c7288825008a0dc4018860b269a390411a8e99030e3854041818d1c4e04ccab64bc58d0e19dc1448e1282870d2c72888251aa20dc473c8e270266390411a82a91d4e2f14197833b1bfa050cb404d518092095c6f192230c1600ec6a8820f269a0bfc13b8da1275e532c0958e1501f637f273cce6d1bef3a646d08de3104a488c0c08e1505365502412ceb5019a034473c434b86e23ad41a580d3018e39941538dc286e3108c751434b904a43c41a58dfd02560dc419780310fc220249da48258c16209440487f71bee39941538dc32a9202cc6d08497093e4d347598e4107a2090475d4df7847a39046fb83489bc720146f18825904a43c26f1cde31bfa201447b4ea38c0e3aba6f1cea31bc63992763c0c12a913a8e7518ea70cfe1a2416181bd05753abea9294be9d470ee433f86891bc60ae2738c6070dae1b643298eba9bc7050cb408de31ca1381e06881d69bc70cbc4188de30432079c7208d511bef0c4c74c4de3846e08ec7328df71d7520961a5832f276a37f21e1c04504761f6a1b8c045008639441a58dfc86a70dc41a98139025e389c6fe804b01e606941e1435386a620946f18239008a182c5e28ab3269a09dc6d0802f0fb61f3c911882f0432002404c4bc5808a3904a6081e7256920966f18371007208e402286870d12182c19b83311bfa3a9c02580f3239e20940de81b3012a389c6e18e15269a04e45e294f929824c226f1c2390c0e108c75e8e711bfa0cdc6f18e711bfa016402b84231d7652fc8ca842b01ce1bd42f58eb30a0e125c25a8dc301664f443fa4bc58186537a1b8ce071c4e0d7442e8371066e37f46f08e410606079c09a94b9047201141a983671d7a39c43e791d5105e09dc10d8bc51d76186c759853f0a8e3adc75c85d3114539c630384231cba378c75d4e5da32a))) (q (ReplayFast.packedGroup 6 0xacbaf84068e4b374c06c80051b82310c07f8ab32486522401e8d530e4a4994120804d1c4e3832392c0051b82310c392804101b25224aac472580661c946ac81831c19374e06c80ff15660014a448dcd1da604ec0eb88170fe2520405984391c81209636c8dbd093e399a2ffc047008a394a242c3bd2be903fe06c8485000a03fca4080751b82522462481d10bea19dc38f867f0e5a17fc37d82a72d020aa40df835a8bff19dc1c093b705e103fea4481d10cfe19dc2fe80ff0dee209476e4485800a370462184850bfd370603b948098871a1c3058609041e4b8c20345ff81b22acc6219243291200142ff8dcd1b7e36e412380332ab235ee023854b1b8917fe06c85ff188704ec09c8e868bff17fc06c8ab32486522400286870cee18246a98c4303063f5a6acc033005e36526a9ccf501b1310e0208e191c22383412380332ab117fe06c8ab32486522400286870cee182c6f094d309224b8ca40806300ee083c621804119ea354c2ff8e151ba517fe3928677000a3784baf803d239e03ac343849101b22acc0c385ff28be377a6a9d277030e525a67ad42b29f1310e6e4852b1b612ace06894ea8bff1f6c93285ff054a53ca392c0310066375a242c0d90e4a1214a4481d1189206fc2fa44858092001401e86771bc25d7c8e7872d0e2e182ca4080770d0e4b8c1078329218e1cac080818724ee2acc2428ed30a5637a2559c0d90cfe19dc37d82a90bfd1c9600280d92912074433f86870cee1824100840709224b8c0c78ab322e61c942ff82a90df6070c2fa8d528e4b386476696d11c09042e73483db1d05036600280d9021652043928189218d2ace396860b0e2e0c94a408077041d1c9601e948119ea431a242c60729861214195863f17b5042e06c810b0e4a001248ec123239d1c9648e8d59007a1c7c395872d0e4a1c5c7138dc1031a4aac09192a0923b2adc71d40d9821600143048db728b62adc718891d1c3609040198049007a181c3058e2b086a3974ae98e2d01b2387c6bb8ab301a6310c41495b11be203cc8e780891af6382c12694d09c1738749a782ff22e5310e06988992ba638b430485d72252138206cce5d2ba638b47158e31009200f4303860b0c120a9c70e8e0b019a364c044802b0bae03cc6f880d91c424ba43b483370712310c2fa92c923a5036672e80490c12182c01e8e2b1c1603346c98089005603ccae980d90e3e1cac12b91670872154a705c91d1c360a9c70e8e5d2ba638b41008e311c5610d41208033009200f430586091c16364c044802b01d603cc6f881311c49382e70e80451c1638c471584351c360904019860900fe39b43ed92232ab6101a736d5d31c5a04f40988e211be245cc18a8e229c4b5dfc19d82a91c493996395872d1b42040272ed5d31baa14ac7164ab39c4238c43b48e64923b38c472e8e21048e2adc71584350c161824ae98e2d027a1da4732934d1566364c13b84070a9603342378e29008e2472732c67f0cee35dc37d85b49cbb2adc3058253041e394634392e31bc137f618f948699eb182c3048049011200ac395872d034a067c08044858c0e5284a61439f8e3e1cac0d681a50aad042e0028cf51bfa0014a4084410c0e125c242810b073e18240318407015a001471d803d0e3e1cac39687250e2e389c0d492ab0202028c8e74e419d9a127c7624e17878202826fec607092e1214714849f1c2d33d60028cf51bfa152c7144dfd800a2adc6fe4e2782c24bba6fec0050a9637f40c68e9a99eb001467a8e17156e389c71dc1891bf9389e55b8de52ba614ac7644df78c0e37da70bcab71c5537de379911499eb132c213800519ea37dc6fe817f0312374ca408e15888614ac70b4dfd8d0e19dc3048fd69bef382c6d080c709961a1c33b86090922364c200807d08f6026c22187ef1c5a22742eb84da9abf05846af4da1830e388a67acda10b1a36842eb872b0d0e054c2bd840b0cfe02b426584c30c1637dc67a8cfd25ea495c5998ba9042607fcae98e449bef15fc6d04de18c12101a6d0c6092252109c06384db112a1fc4a8e4d01a25623da308c5e91da10e7e765849f1d85042e25184a51d7d03d69d38098800b00146f0839f1bee042c71380051bc200e46d080c901ea37f40798d01000a37840858e271b42032407a8dfd01e600e4024861081eb37dc70a810b1c4e03d42e4953c9bef00146f081851d31370e2d885f48217077407ac0051bc2042c079813f01ea24ac01c81731c75042e07a892b0e3e1a1c39586770e2e37f42a9810b1b861e4c3f4848b22c2522a6e1c0f51d6e00146f0892b02160d4c71385d9030a063c70a8da11a970324a9e492b8e3e1cac1b8c04b009e154a07ac3710c0e14dc29d8eb3291e37f46a58049009a370c7288df71c4e04b40618e411d7610ac30d823b12561f3c07a88031c2a390e07881149c83352c709c06100c6171a6fbc0051bc21a1c395817d0af60d4a6a5c0051bc2042c34386771a961fa41cf84929a9700146f083710a7637f408583531c4e384c7208df71a950d4e34386770e2e0d4a71dc0390cee473c087870d276e1fa2709c3710a7637f408580051bc2052434386770e2e384c3c98e3a9c8319dc1b8853b1bfa1c5c1978e130f26042c0028de102921a1c71dc7e929b6122a709c0051bc2062c0c2818f1c4e38546d0812d019203c403f81132a02) (q (ReplayFast.packedGroup 6 0x4c0bf8da081f70054009872b0e5a0144080817f1cc903ae02a8e2a80a300dc30586091a9d0056028801500ab1c7c39580eb0aa500560288015018203340098e2b1b8e1c7c39581ad0aa10146343805100aa03ec29b91e081f7015400a80c1019a01446e380131c5619fc34381ad097d01560288015019a032c73480c11b8e0a9c0098e2b0e3e1cb402a8077089610f48fe80fb03560d6ca9a40fb802a03340658e690182371c1538e551c0200141fb86870cee123c3038e8325d20cdc61b83fd1809015615386070c12108438f867f0e561a24a62855680a3005406580c101f601546de840f00a1015600a80c1017e015407d80ff081e27446e68447009e181c30484210a6e372c6d9816b25d236fc8858dbb066e04840298e271b6a087603f93ac8243001401d8121137105ae0a68053017e001433f82572212459c01d8db10b6e36e41a1860f05fe29fc52e83770b3243cc05040ff888e00140b5821d04ae03fc02682a722ce06462988db081ff274407f8190843b05ac4e892e922160e7c0c8cdcd1b8a186c6dd416b93a2111c0b58191073e4ba400286071b6637346dd8dbf066e26fc61b89bd0c1e487c1288db882d7001430382a70ff6373401d816a8323111c10e86f50321087633f86870d12141ca6291b4832303fc6e7416b953604863078db881ff095ca7092fe81f7111c02a80150196030400980bf1b6e387c07d84b90a0e1bd471a40fb881e1c7c395855680ab005406080cd0026015407d871f0e5617b42ef8db7081e155a07dce2b0bde3b4202ac015019a004c38f872b0aa615442d6882b0c2238aa00ac0151b46004c6c980550a6e06b46c580c71b4a03ae21d948a80ab00546d180bf0e3e19fc343872b0c0e18242a8843d084202f46c584c5018a366400283f70d0e19dc6d686f50926545a00ac0151ab2363200ac00507d2363c00a8da5018e362c1008d9101e201546d4849d02d501560638d8b002606b46c940158026364c01c800507d2363c029805700aa362c0628d9913a236ac0758da90bce05f46c880f1022a2014404880d10fa220c45284130c36365c026910b04964a84974801506ba369c32b800d0b165b92075c40b0e3e1cac81040558026364c20580518e3e1cac0d685568027015c00280c9018603fc02a94bb1b1627441538dab1b2e103c6d183e90c36004c6c780511b2203c420984c729210146002840f1b460fa41008d8d2a9a23da009c0c900aa03fca5d89d11b56030c6c582a71b2e103c6d1861b00a2012407d801280a30014303803b1536183c6ca4013802600e421c80550192030c05c8d8a8027032402a8d9101fe030c6c582a71b2e52ec4e88dab081e368c30d8049000a1c7c33f86890e5a181c0c88d851b2a183c0098a9b0552473c6cf83a101c606fc09087ad1c2e30da009c055019203fc0618d8b054e365c6ca81e7000a52ec4e88dab1b1a03bc2078da30c360fa40288057006a01ec009888908250156068805501fe001455983f7178a3a7202ac0ff018603ac02a821d009a442c15281271b920744002852d1b6247c40e2421d818603ac02a84451b8a001407f89d11b9a182c9a68db90c1e36ec30d821d04ae182c9a6867f0d121cb438b8dcf0dea23346bf8ec125ea0b041e787b8843b37246e686071b7e1da46b24055818603ac2228dc5000a03fc4e88dcd0c164d346dc860f006e02fc303844700aa36cc3fd8dbb0c362a7c88492e91b7e0cdc61b4055888e001406180eb088a37141f480ff13a23734305934d1b72183c01b8057017e012c0a2910900f236fc1258dbb0c360154443841280ab079c02b8055106a20b4459821d29fe0d8432647fb809a442c88492e882d7014c02b816a888b030c075882b0966013c00284450a7e14a46e4444583a2357c0e3440f896a20aa075c0eb009200dc0448161239d03ae02480370112473c07f82a713a2182c9a680510e5a103c05e88f9088a20ac3fd80eb000a1a1c39586071bde37cc6fa8dff2636079c1f493e501c615ec65d88309057181c30487088ff7022402480371239111607f80890552103c0248037239e03ac15389d10c164d3402980551c0a39647238eab087237a476e86f51af604243fd8801105e20acab0934f088a09dc6bf4d7b8c164d34a3a88cd1d4132ee00280350c0e079c30787c702ae34aa4e8c4491bed05ae0b58114881f02240248037239e1cac39681110202554407f82a9031e0124153860b269a01544058835081e393c305934d006e015405f833b066e38fc73f81e704ae32ec0a3821b00f23aac21d861b1d51103e41a8e4f2ac238f20b5c8091106103a07fc0cf13a203fc0b58111009200dc04491cf0e561cb46bd8e63036e04040c78e609af753d46bd818f1bb535ee088872b0e5a040cb98416b809200dc04491cf02d6356629880048c1b181c3064d53884e1f82038c42b0fc1001600295d300e1310e30594af269a499255bd12b27692096ab787da8e4b096c8fa46579b2a52d46cd44398096195a038c0050c12516c0384407846a3932038c005156e01c207fc0cf0192366206cc13b025a380a038c0d9000a52249218dc1188603fc5598dd30e4a37246dc8d7b027600cc120805b113a371c6e08e510c1252040388439080e11bc27084db0dae0b74412472581b2001401e86770c161824392813b29a604b470180f30096) (ReplayFast.packedGroup 6 0x14c47b2434386fa07fc0948a25068621a42228a6b077a57d42da927b0afe0e221bec37d144a5b644cc44458d5e00dc01e844486fb0df40b888b3240a25ba459c1290e9e019c0328039006e01a4035976f077a25ac00c879d123e446c475815303310df639b81290e9e019c032806900d622cc4b983a713b25dbc1de89ab00320bb43ce8b8d12420d74462876d0c0a0df2459c8b32db20eb44b748b38d42180412f88b302525dbc357874f0eea019c0328037007a01a4035896b077a00643ce84931246113c22e88d70d8225d2459c12911a224445c6835d11652346014976f006e00f416f82ed077a584c1c589c311a65ad4a0c8927135e1ecc04f48cd805204a4bb787370e9e22cc48882df077a584c4a489c3118a50644f448b382520ef4034806700ca01ac00c873702521d3c3ce95f9124223143b6876f0c0a18bcbb993bd24f62aea247c16b142e123cb6c898a891f2a9c09487390eea019c01c803d00d20bfc52a836d0702279c1d68e7720fe3dcc8e2852d0a4e5c2c4dc444588c2124a1bec62f277a28721a1c039007600f481585311ecd05ae1be834302d62a9c903848e82d70d0c0948037007611144e388b312ba099c93585b502d61ac414b83b10d720b0ca858998916711141a183fd00d2019c1bf803b007a22cc390899903fe408a459c039007622ca222c3fd00d2019c1a1837f0252019422288d1119a09dc16e836711f300dc01d803d20463bf413c905291a31d0c95789c2919b09a4b0d89f107562552222c3fd00d2019c1a1837f007a01ac935844512660d9c84c87b50ace5dcc849444580d2019c1a1837f007200ec22288b387660c8a222c3fd00d2019c1bf803d088a25ac1b390990f6a21aa222c03b007a07fc3449022868704a4222834311665c442c2897b14aa277a459c58514d5221e0c8895c888b21ac034806700ca01ac00c85ab088921f61aa82a506ad11162228037007a21f42988f0921ae11ec44390da90fb00e401b803d1f1a11f47734445807200f4459437d80ce019401c803d00d201ac1be801910d6111443e88b38a5214ac7c6444590d61114034806700ca01ac1be8019007a11f423d88b310fa436a459c88721ae179486748878bd61784868444580ce01ac56a81290f2a00dc22285672ee61eec788444580d2019c032806b06fa006401b803d088a3c2443ec5850b4a29c2222c06900ce0194035837d003200e401b85850a6229c42d28ee686fb2b5403380690af61fec1be844510fa04a43ca806700d6159cbb987bb214921f656a857b0b0a5274538486b8b163122434c3ad13f120c602192628ff70bbc48847d984de08bcae847b38b36155230fc61f09251eb630092308ed349ac550417182e2582a390c68913320d7c4e3468986ce0db44b5464d8d660a5a30fc45d0a0d04a6b7e864d02521a241d98adf00ca00e401e80690b22161c5188a79075e11849a589670c3e2b3c16e82c92c2d1a26326806900ce5bf456c89a307020db432bc039007a104e7c08531213104a632681292dfa104c0b889a315b2019c034838106da4222326c02702525bf4209806700d6159c3dd8ad900ce00e401e80690686268c1c0836d2d25187e033806b2206159a308c0bd2b4257422bdc9cd04d22802247c9b904d2279a1e4c2ed17190eae1d5816a825301a403381292c6a0dfc1e49319240a0eb424789cd133e2b54222874705c21f643a98067007200f403580270ace3124bb9979d1d123dec8498e8511fa149c410448f8252059499f848f0f6614562c68c48891f1e0c8ac4445939a267c1b08ad4825304a499d971102de2b7c2c38a788253274c56c81290a39104e4e98ad904d2281a07ac07d018203d4aa4412995b2274c488826905de281a07dc60111a220ec94d401981f601e409484130b2a00641e68127091e11148b582ed070111162ca8019079a049c24796b9045e10848c68381088a28c42c28a78888b00641178421231a0d0c22285910b0e283a247c76506aa0d44397822f0842155a222ca490b3a29c2209c127079a165405e81cd03ba165405e8c2f079a049c0e680fb00f200ec209412981f601e409383cd006e00f42ca81290daa02f4b5a8c2f039a00ec0c088692e1a5962209c765024e159c2a887190e5e452c1c091a68253165407d80790826103c2ac8765024e0f3400c96b9088a579432e93bd0842155c8ce872f042e469c1ae848f02522ad45678a4f15b22b1435d861e8253167451d8a3d02522912247ca5b14f2299452f8a6b0e8618c489144458b2a159c2074413881e49ec2b3440f8eca049c2a885150e5e081a1e7d6bd22d90e863b2802905da1a321cfc3fd222d0d0e1d9817085fb21acaef4191876a05aa0b8c02905da35720b5c2670d62533a090c04d00961cbc390835a81ff0134024868f0d060b0207dc04f009a012c2ca87650aae1cbcb08407580ee01d4a29810e80ab036c02a40eb82e20bf48e04055887612d42814051805e0104a4f4015802a004c0288189031e388a028c01501fe01440098d591ba90146395872d0202015400a8037017e1a1c95e857b00a2031409085ed088e03ac4e887fb000a0fdc3038d210fd21c348e7804f1ab23762075c0050a62376a028c00500a2064202ac01501f603fc07592bd00aa048639586870af600141fb8677091607743f440eb802636dc06380ea81ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f434782bd0582486416a82d7082e005c0ef811d03992616300874505c223ca190c32123252376016844711b925ee0978112904b011c4124137886604da1cec77707390a6e064829a92eb0bbc667470b8ee61c2a1a2c695068925ce35095ee8177170c05d496f8f024bca485c5b9121522ee39b88ba821304ac084496b884a54ca102c2ef0409259e11a956092c716f463c406b8f5e01aa4aec0292e0d0c960148324864f00a419347158e2a1c5c38c87132a45255601492c4929b1cecb8549498d565b1a4a1c26d2cb524ee39d957e926f00a48a446618ee61982499c7452d1924be39d970e923b1a6ca1449118e76506a47cc3af2d31234639b9402919b1d3ca0248bb8e9e57e2459c3bf2c41221ea6b8004906f08ec41b4883805a112c12c921e90d354842ea942a821303b4084482581a2354a3fdc47906f91f6609580ed001652a209bc5d1026d1da67ff83d721111d2e3e8911b05c64efc332838a88cf119cad247218ec259a2344c57f0b1a29d2333c45d2b49197602f804f0096018c38987192e99195e16e92388c9704ec09c876e8af73edc24f8fba8a4f013c024900b1e52127c803432980520ca2290d22d0019123e014917288d316c48ce4445805a323a209c02f10490f3e0618cf480171fdc441800a8617094c18594850cba54943618468861b09340a3830d06ed0f260a4972e876305342f18566817700b436a8761083e18b48da80bb0456119495281230aad0eae3a787551a6d0e8e2238bb686fb0324aa04343885a10d486542e78e8a097c1e7926f07aa156a14cd5df06da4f22108c2e106c203ea102c02907460c920f7c1ef20060f547fb41ef87b639ea0c8c033268105c63588293053207bc1084137826e003444f88f682d700b4025924a82530ccc9da40238046118cbaf9473092503ee3a2931c80d71aa436286f880d31a8407d4067805244ea032c3bf0592444cb18403da226477a01dc6b90db900e635c91d6806f1ae48eb91b92c6100b6016803b025205ac0b8873500ce019401b803d00d201ac01c801903224ae42c38915121a495487e91e90aaa081431793bd1576297c51e96b5143a0ff400291170742263a102c12902d605c43a781911226231448a9255005a1cd401d89852dad00e6016816b007604a40b8803926c62454489890d24aa231487e85911356081464f89c2840b00dc01e96b5135e161c3d989b3040a027a01cc17106ce05c4016816b02524a0c48988c50eea1d3c01d860105ce1cd43c186050ede00e447a82df06862e343a5898f262a161c4bd434380ce01a41bf403980ce00e401e80690a42147c1bf8f7685cf447c1b082e12e5506460b5803b0d4a543c0b8402d807604a40b581710e6a019c032806900d64b8448690fd005a00648d493370aaa0ee41de89e715361f6451d402d825205ac0b8803b0e6a4b8448c87d71226231442d86a50e9e00b40c889b906ce0efcae69317242246641ef843702760914163864b05ce22ec021805a832301a4033837f025205ac0b8803b0e6a4b8448690fd04ee1e0c3ca80650dae1ae416496310f720b74a86905b134e1fec344403b8076253401d812902d605c4033806500d201ac0c8801919d2161c49b8a95128506460b5869d0c0200ec09481710e6a1d3c3ba893304d20d9c49b87fb125e0b84b959190807705ac935834300761acc2c88a20807749ac1a1812902d6099c0b8806700ca00dc01d806900d60a5c16181910cba4a0c486891921fa1f5c90889c300324ef48d48aba8687099c094816b02e21cd43a7806700ca00dc01d806900d61ae434b8343052e0b0c8c9923b2ae6245400c88d50dba18fc1df89b8868704a40b581710e6a1acc8a0816b0b22285a0c8c769129905c60b5873f0252019c032806900d605c44ae92e1121a43f48a28343003206441378f8313f10d0e094816b0e7e05c44ae92e112321f5c48988510d4a1dd40338069138e0dfc3ab95ed077e27e4b9e87fb0cce266439082e1060e0f7447a82c30a4e23e20c8c1910b6a1b24094816b0e7e05c44ae92e1121a43f48d48abf0c0e0d0c2c88a248687455c2c38a6a832304a40b5873f02e22574970890d21fa019c032806900d61ae4a2596310c5e271c9de801923522afa0b8c16b0e7e49ac2da8697232205ac93585b50d2e04a435c826700ce0194034806b122a243446a90fd2c62271c00c91a90c4a2afc1dc920e82d70d0c1be888702d60d0c1be8171076201a4033838106da06441d5894d079224ec1a1895506fa11144a1857f0cae1ed462443c986da1cec094874f00ce0194034806b060257e400c927e83230df40b5834302e20ec41e48191126d0f2652a8128876304a401b803b131624bc4b9826724d61acc14b83ab13260b0c209896e82e30df41a1816b025205c41d383b1126e24ec4a6976f119a24cc1ae83c886fb0d0c0b58129006e00ec56a8a2b12c6099c93594570d660a5c56482c306fa267c1d18aad1402104e1de93f686fb0df4094434382520d0c56a806700ca00e401b806900d6104c500857b14aa0ef400c899f266e0bb448f8927171a446c3eb835d11d60f7c0a981d10325104e1a18413133e0e940b8441382520d0c1bec16b14562b543ca8067007200f403482ff06da0e0420987bb24f61ee21a1c16b091e0d0c034806706fa0bfc1c081ff007200ec01e836d2046) (ReplayFast.packedGroup 6 0xf648464d67a876593c6b34d979b2e36f26dfd0df084a434a6dbcdbf1b6d36b66d98dac9b7f04b409c8fa30db23eaa6cbc0cf1b2d36f66cb80d301963bca6ddc4470c3d36e6a4d83888cfb19f48bd4db7825a04e47d448258202105a1a1c0d103ae206c40e87df104a0d0a6d4c0431b5136d6252909a9aff033c6bf4d4f9afe034c6a74db3848a08f41218db1204936b66d68db186922eda6d6c23f048e406a5bcc61b16f136a602380451f3d368e23a8cc8849701341258078954f54dc9b78eec94e329c45534b578dae2d5c658ccb10711362e0688d8a8ff73f2c77d87fb20d9368602680789b3f367c876842b21c1367e21a842721cd367679a93a31df5366612882570645365e6cb80c901a23be26cbcef1019a3fb26bdcd7b1e4603047784d959b2a365c06680c71dbd365e77980c11e4d365606480d101863b8a6c9d05507ae419a6c8c12d12cd363e1e981cc9b1b012406a80789b17030c7a64d7fa6e64db47984cb18c6a53b25abcb570c7e32c26bdc0c901863b826b2c5db20e9246e34b87351235357e82d8fef07ae41a230fc61f0a113576941873d2499356659684d11671354e85183db2019353e0628f269a7b176c8764cf58c7e18c45af4ce9818a032c76f4ccf8bb23e52038c04700e132ee35597aa994303c44039490993f200c47b4c8f8b32166c63cd0fb19f525ae6e880f51b5d1fe624f951d0ff225aa5e2c2872d392ede5db8bc5048a08dc8224bc5976e40f411d9058976f08e41238243207d2e361ac80aa96b7091cb704b5990ee112c9694b578b6a136426a8cb696ab109c24e87d896a72d4c23d84751e152d4e86a847d1e1d2d2e79a849f20e12d0661884a3093a3d22593cee5093e3c3258acf19093e3e42589c5311f6909e613c906496070d9c0324aef8eae26164c2891e8297052c072844487e30fc44c94adf84be151256cc5812acd27c602489f08ac303c421997730ac1130e343867f0985000602182bf016200043e74ad581c21104aa24acf885a415c26d4ac991121fba562c0e70de611242814abf81da524255dc1ff253649a499e4ab58d725db2559c04b009a0d42278c04d049e01e2275c4f109d601e2556c67b0cea012402784c8954f4f648754aa18e86184a463c0fb118e445a54dc8e900752a567e58fe10db23f9253fd0051dea54e47954a799e9a3b1c7874a718baa174c87449d58cfa19d4b2849bd806a00cc0178ef693672e1c1708bf0874f00a417783a72af1147e4d98b15078e147a4d9ca7116b62d5c28f976f079a2c0a4a7c74122d124263a78c848a3f147c5ac89bd0a3e2d6448485912bca2c9a484c51f16b216345a5451f8a3e0eb41d98b1515de29c45ad8a5516ad147e5388b5b12122c9c5ab96d915de147c52a894e92132424bd1494fae222c52484c51f129e242458a91b716ae29c45ad8a5507422bba28fc51f16b229c45ad8b0314f22bbc4ea9169162a0d7c1df837921221eec4d989bd8b0e2d024d9c94f1365147e5818a7116b626f428f8b55160629e4577835f14e22d6c1df894f12122d042bf837916961ed48484a79a63229c45ad89bd962a5dbc5ab451f96ae147c5818a7116b61ce41df975716b1147e5388b5b16061d5c1df91b312422314bb78b150e725734317931706ce29e45a9885b123e1dd44a78761137a2bbc1bc8a4105c239f410b88f30c56147c2a5908a94f329c45ad91b31242231439c8ffa94e3171453891bf162929c62e296b9160609a45ab4a6b8daa44fa2dec2e3071509d62de8274870b55dc1c242e785c60b9a4f4c73913d1299639b88bd118a184c3b681f906ba0c921b0c3610ea61dba0efc63f03bd297e3c787910e364d0a239c6b904be0b241de950d0ec64e54472847294b7119411495d08f5b0b8c3d64a4f8e861d1c5ea43ef87de1012524c6a90d8a1ebc37b4a458086575c2149252913f04c4214800c8ac304c42b0889f28f528f61df90ff22ed28ee078815a94630bb41924a2b8666045a512c4a30165259e060942b1d8d10ee21d84b52b2d1d8e12f86b905924be4b24454daa8e5424b82854c845b045c8959536844f089c3288b1282f34cb469e824f045a107c3b186cd2cd205e42a69771024a051423289f109911f3602287cd12cd21863a281ff10c2439493a83d9072a2132510c7772e3d0fd622f83f487370ee41cd4a1da07640cc30d901489fb110428141e389fa078a50bc74327f1283e1df917e940f4ec4ad24a01a2e259aa381c25f05c600bc0198031115a0ef443388651082214413f83090e064e424fcc309250209fa21cc0f102b100b6016843893e300b465049e7805a36724efc02d25bd05ce016817293b300b4ae34877805a21da4cbc02d132d05ee016817a82f300b40bc4091805a02421f6c02d07d9223e016888e93a700b4aff4909805a24224e6c02d2ea509d60168274938f00b47b649c3805a5602139c02d04e515f6016857c937b00b4b924519805a14624dcc02d2ccd26ce0169638935f00b48f749ab805a586227dc02d09f5269e016921a82d300b40b449a3805a562a179c02d05e5267e0169108933300b4a334993805a4d7a4c7c02d2549262e01692a0922300b490f48ed805a23b2232c02d08c9105e01691ce857b00b48ad402b805a00aa03cc02d00f109e678182792059077eaee891111f9005e01686c709de16c405d809123c2)) (q (ReplayFast.packedGroup 6 0xeccb3f40e99bda15bc704408f81d2063c074818d011e4a6407b80f901d239f49f58231061e0b246af423181d2063404780e901f203dc36b8231253239f494c8d4f06860e5a118c44727a6159c0a68230861f06f41874343878e4fac3f48d7f05fe0b247269074861f4fac3f483c71afe0bfc1648e8881ef03a40c680f901d21b5c1a180f70d5e1e2c38987190a721b5cb4f830f0ab636ec3aec5cf1891156e18781c31abe31246de8d3c8a73111c9e984b50ace170cb80434381f2023c11886d72d3e34941878c490bb63832118c5c30ab6071a07cce850dae36c207bc3b5270103a66fb808f25321fa4074818b1c960d0c4618df701d2052404783b322e603dc3b085392b7e36ec5a98cd51cc903de72583431186023c074877d07665724b358025042626f407c80f722e6365c0a4806d0ace56fc03b843d152a0c3c2ab8e271b6e070c3f591a7176e2d64118434381d2062c3c380e9029256fc3be8e4b0dae365c3ae898b2ba60ecc6d691731aee1cac30386091b6e0d0c2ab843d017a10821a1c005006a14dc0e1948f1b260d0a4c5c77b14011df6074818b13162b1c72580e9011e1df40e3853711860524adf8a951c460c3c7018db71c4a354a4c5c0e9031603a40478e770096262a73bc08f0dae5c5c3df4df79c9603a40a4972f0919262e079898b0efb150494c86d722e600a41d9877d1bed399680985cf1ced392e0a180e89bef45cc29a8029063e0ebc18887311c964faa3bec7bd0efa5c5c02580f322e614d44c58df68cf319e434584929c073a9c83a847b1df5245e2e184c10a7e071a074c917011e4a6407487e9091a064c14bc443053903a648b80e9052d245e48b8d13829a536a074c91701d206b474240e9922e1b5c68981a90a8203a43df4d139a261b5c04781cf1b6317143df4d9d8d125cd2689c917035e3a1253fd2e52a8e155a4e9c0e50a0d245e0478192872f071429d81ca811f061c0b38185011d07be389972c811f07bc05e81ef1b621b5c689808f052f230c36b969f1c3614c4701408f8dae07bc3f48d1327be4f3424681b7011e06c40dc804905720e5c1d786b306920a5a1cbc165076e58f419487230e5e4e9417941ef9b625c840b3818700da0e5c2e181ef029a159c031807713a507be1cb81ef0ab7170c08e853f2b52159a0f7c3970b8636c40f784970dae5a7c03689170ab6230c1878b531cfd156e2238509227a1abc38987190c3e152c2ab439783de06046d886d71a4a230c1cb81b50a7e3aaa1cbc6d71a4a36c4461848d030a2d4c6ce81cd1d4629fc1cb8d530db2176c98195c90ab507be0c08e65030a36c40f74e6583021b5c6928db11cca06d408e853f0ace110c7554e65830a36c436b8d250fd211bc2468d9d1cca152c5a04d9d8a6e06ec75441ef8b86125c73281b30fd2125c23781ef1b393996732846f0fd139967518e7f1cc93aae53f8b53168239fc7534ea983de3a9e83a8b4b1b393a8e83c8fa51df63dc47f78abf24560a6a750c1bb1d313a768348fa50666416a74dc1b31d3307bc6af4e899f4a15bc7b84d1381b6344a6d8cdb103723a1697e90ac9b6306046d8453389823a0c299475d8eba1efa741c6870cfe1312740c43d084136c674086d707a61efa6d6cdb11b593a0674085390a820732740c6d72dee1efa729c1870c3d380e86e8e5320d928ee0418a3a99d34f347014917a0b63fbc09c8ce91df63cd483c8fef0b9e245a6cfcd9f1cc9364e2ed8d929cff518c1ed93a31dfd39f6ae480a90fd1399679593a31de9381e2ed8e069b7743ac9e290789187110c72797048c27230c3094b0b963e09a45854cd599aa399201dd1b3237200ea168c2d1059e01e2664c0e5031a36ea592c0d101863d2a2adcc57164a334c6648b9b077a156a73dd3f30dbd39e634a869b0a3d39de809907b1f863f94067953c9ce3063c94f4e65a9b23362643ccad0b0e32e2618c4471cc92d065a08c87186139b60c3929e9cd3031c0698f3499eb33d428f4e678196033483a4e6581b6140a6dfcdbf209935ee34b9585232533a66748d7a94ff403453f90109cc704cc0968f569cc3111c2464d9f9dea11ec8064bb79b3e2eda72ec0c301923b926dfc3371f710d0e1a195591b5236fa72acfcb079e3cd2729c6d921a93946917951c9c9f1234357849108be1012723ce4720f539367b88fef1f96176c8ae4ce9819e33a26bfcd7f0329391e820861b20e138fe05381db032d35fe0c980a9076d353e6bf8d4e9c7b0cec19b90909c772854516858114e9285650a8a910b122962713ce2316a60df2712cb530bb64c3a711cefb1e2a1b647874e1b9ee23e6436c8f9294030ecc5004e199ee214c48364e17a32e41ea70ac4470a113846886815a9c1b354c83a430fa29e3fba0f8c30f03e1382e36b87c09c07123422e8443080a0fac25f4dff8d5e12426fbc3110e61022e04580aa9be7176cb71409588c602526f7c6770d0e122a6e3c3d51fd536ce33b868709252096396872b104936a61a18dc72ab12ede5db8da90fbd36b66d68db3202e090482c4de18a6e130a6edd1472775335631f863519a937661af8c169b7b1b646de4dd78d6612426eac6010c0635a26e9c2c915ea0d9c5724dcf9866135460c4dcb9f4e41f419d904297a31b5c994863f17a1372609383789b8f10c421590c89b8304cc09c8f789b2740046c98dbd87b6) (q (ReplayFast.packedGroup 6 0xefc5f74e2799f609a46074e25965a5dbc57e4d6d8d521ed43c54d679f2e14c486d491b8b3a246a20dc6030835226e44d8ffa9a0f505c36f8097089e4d1a48dc4570e1d0aee13682ba909f48a491b47d585da0ca23e6cd671ad91dce39a876a8c3b0efc5f846118d6e18d4b02861d042e102c308470f8faa1c3c70146db96fe5dbc5f34511a3da346226bcd1b04d2306a24cc6030ee61a5c39a86350ea2464c48d891512261e7c46a88c52c0a187436d8ffb0ed608dc20684d7093204f43ee88d7106a098413482188a1f18d43a886030ef21cec1b682e3190a279cb2588ff0a1e144488d884f07220c1413182610f99279e39d941e911f279c1e38d0701fe223a711c63f22d9296e1e6826714b65d6270dd28323221a9428f4e0d8c6a246a550c1f91541382e33d848a9c131b2416996289c070ef4a3791de8ed31da48554df79bee3ff21a8c1b106a11a06459835f278d19ee33d86830ded1316340868b098912be257979a9bef42141ed90608e0f03043834abfa01e430c1eb90a4947739740608f2a899f020c06389b31476133ca8946ed8dda2afa538c319070117466fb8a710ba137de538900e9bdb19141fd88c29bc311049724dd1888254a26e3c07f01063b9204ac271012936f635487909b77139ca3e432785da0c9a3ded3cb0f79174680885d1201936de7fc8dc71fe122be45790649b5b1bd43de49b3818228eca28936e920b0ccc4bd4317910a0c5a1a8c2a706a1028605089b28e5318fc4aa4725a45e4dba15fc9050a5214ac7c240038a623e52000c2bf00021f3c3fa800326d51c7638e872906a90a8e65d872505453696014940e857708ac15d4d9f84d231126cbcc6119da5dbc6054d958e9e4fd43b64d938e6e1db26c2ced50bb238d23d6c7790f5916fe34b86b90b7d35de35e8d618d4a16fa27cc4f909e601e26aed0c30bb2400a4fac9f5201e175c8064d539aa635726afc165032d357680885d921dd354e2e585cf201d34f6061942b26dd34ae06d97089a4b0f1c1394d058cf61a0c37e4d01800a0fdc7248e5b24ce3584a7f4ce9985209a46404c4d8b6a32941348c4c99933154bb78c0099635cfc63a4c119822167460e4c67800a11f423a8da4976f15fc2c58cc2975700141fb80a91b652d5e1e68350966b1d3c1de82e32f124402549d5df223a4cda53cc0e1171928f609680f106fa483408a49d19f723f0c30d8fa08da71a9436949cd8d8255ca369c25f0da524b636384c88aef350c2bb8d46922f110c73047c1800a10c42128ec48d4f0d9c1b68b708c3f3c1c6c445c18d7a40a228cc049009e1302144c28921890b5e22986a685ab0b5416b807885b30b6416d807888371dd43aa92c72351105e66083fd1a550a8e3559326852f1b24ad941cf8836146206fc35f1479028617282e316e5023e06f808f25ea073a047c0df0d0e19dc047800507ee122c30386d701421f04b76914d16ae3b42050c6070dae1ef476882a32dd9023e36b808f01be028497a82968143023c073844701be1c7c39586d7125a02842e08925133e4f5400283f71b0a1cb433b861f1992061c0c78329238635fa050c08f01be361405086d7088e4f54073800507ee19dc3de92f52ca6187c3868061030e063c20b81231049028636b8447125a4f542db89d1099600141fb86070e2e0b0c8a6913d01421ae476e8d611962359c6bd87350b0634ba0f8c25103e11ea634a942c81bf037c04786d7076a0a5a1cbc7a909210ab6ab393a71d8d073e04786d7052d037e06f80bd039d0a8e65884d919a9073e156818702ce073c06f85c305450ab606f81cf122e063406f81cf0b864484151cce90fd10a5e32a806d220a159a06fc0df22661fa206fc1cf011e1b5c1cb82a3055a0a9cb7e8297298a06e406f848d0792064a14bc1cf052e1b5c3de8bb6872f073c7058397052f063414b848c8f53117c8594397811e073c23782c318ce49241cb8187030a05946ca87a90a7629e45498e63139a55523d4c7a9039a2d6459a8b41024e0ebc6828c1117561ae4a854c67839e319c2468bb7088606eca63819298cf023c36b80df8152037c32a9564976f073c5ac8c48966b07345a08b59024e341459a8c672ed230425accb59201a173c8754b598b9a176c8084a93a01a40246cf41cf8dae023c223892d27aa11740e78a930acd210e3b285570e5e210c0e34abf85420aac3484a93aeb21952144d01107ae429a0e7c6d7011e111c49682891316170c05e8a93039d0a2636b808f088e24b424b93d508de382ca6d865505520a249f48daf2746374253ccf9314f234047de4a95810621a2515c42d2ce528969158abe940317540eb49cd902e20644019223139a559c4d78f1c939b3ba447b8eea937b1194a884349a2ca0ebc1a449af902e20644019223275604524d1d22306f915f6078949082db05b42be48e1958e23824c5c14529b523860b987e890d3034443443218d720c82011c0a30045230e34e8d5c8eff031c512477d8276390a2adc12d145511ce34c84728a7337847414533846a56b228cc6c711c10e8e2f583a2844744f41114413917a5a3a1a1c3cd135d0c3e064841284631dfc28c41698ec2273207cc68f02d103de2608533098a013c4d1408f81ee023c18a967e81ef03dc047814f2b7e159cb3f8077088e110c17f95351c360cbc09393e1162503de04786d70f82) (ReplayFast.packedGroup 6 0x184002959d1b56310c000832f066e0dfc7464041802600141fb8041021637bc22394c7021600141fb870d008237bc2238db30026159c0a28825030e377a0bac5311bd1042e00980d30082004c036930726a238c40858ecd088e5c242b385b7029e1fa456383a328d5042e2ed8c488083004c00283f70cee1c5c0208c49021636cc2c6857f1bce47c446d8175031e1e4a0bac6071a8634843198d308217004c02080d39892162c00286070afe034c0b9810a81a705cc5db40418082004c00283f701a637bc3068d851891034e00980d30c1a2382069c01328f23122009c71f0e56004c069892b0bbe2492069c0131c261c7c33f872b0cee034c37b892b0bc2249206cc6071452287c3198a1a81a7004c00283f71bde012c00a8e13009e013401f85c9006a00b40ba8c6708ea310c7158e01025a36a2016c049009e130c00283f71bde384c7668dcd08ea39045054013800a0fdc33b86070e2e004c3c98ac71ada194c01685eb0082379c0698ec102e9034e6f380050a5211f40c78da68083221c002402d80262b1c38b8d6d0cee1e4c97a85c9005a1784020800507ee37bc0ba847518ce14c40c78de48083181c329800507ee37bc33f86871c623b340208497097e14fc10040418ab2181c3048e81000a11d430386531dae3b1424e852f196e32d46599097164100b600280130c0e1c5c6b68653110e00141fb8def02ea14a42034013802601042f58e3501b20104009802d09de20ac3e085eb0cee19fc37c8ebd133e172406984fb04663a4409c8dc481a71c7c3968149028a217443e910b078500b600283f70d0e19dc303860901a647dc75c80d30bd6177c38f800507ee1cac2988deb0aae1c3401640d38bd6177c343872b0aea034a06cc0410c0e194c00985eb19ca2f7a020c0130b9200141fb867f0cee181c3048def0082036421e853f1c7210842b283d1069e38c21e8c00507ee37bc24b867f0cee08041a7c7cd05aa1bea100c00507ee52fc7668e0508ea501a0bac60719aa335c1958cde8217105c3198cbe81b300141fb8def0082036408586770cfe1a1c39585750f9a1bec00985650ac60b52085c6870cfe12fc3958575000a0fdc6f78ecd1d8a3b5c23a849d190d0366020867f0cee004c2f086f7000a0fdc6f7817301a71f34b764041800a004c2e480350cfe19dc3038ce50ca6112c37e80d30dae54942e385e10466093c0208e2b1c5e38742168dfd008a226443d87df1bf214fcab88e288083004c3038ce50896171c127825504665494069800507ee37bc2e48035008214fc1e88df91bea125c29c8f5113be4e0463385311aea08040ba953d14563802020c0130896171c12782330cfe181c329867719ca1bf42f095250dae17242ff8ebf0e56034c002871f0aae3d442988d75031e00b4633807b0216001401a84e11132225c3ef92230272550c6cd4013904e34046ee8d010dae172400285f50082151c2a980151cee00142948ec9002611d41484013802603640eb4041800a0fdc2e488271a0217d46f38041089a19dc33f86fb069e04fc16a4dfd88ea1382020c0050c0e535402085538a5238b2020c0d31cee154c09d834f0382387c0df8dfd0081154e73583db1d3e38dc743440788ea3b221a7c71f0e56154a020c005006a01041a784072ab137762f284ef2a95340641380050d0e1cac30386531bba17942ba8e5b105613946804e5b904e37742f294b69c731a1c8814ddd800a0fdc6f786070ca605cc680c7cd110f14a476947cd8c0e1f3444385910b0e32fa413cec300090f0e00280351c6a3b7472d8d010026377421888270785267e0738447133d38de12d9370880f38dc2038e389b8b004c6e24e3b84ae4dc250aca151c7648fc2c78a129d9709dc07a4ddf800a14c46ef4ec38a523b526f3cde700093afe0028425085a3afa760c18f1b65377609981391bb93af602082a70bfd3a5e2ec8ed29c3f53d474b40d3802638ac0698e1e9be30c54ba840d981b237c26e2c005006a5562020c0470082371273bc005085a10bc7644df19c5a04c46f84df5808a010c6fa4e37847a08dc71b4a078daa281a710c06300ba1422540c389150218cc5414df99bf238840978df09bf304b409c8df896172c2c5b44e3d893e39da4e9d04b1c7a3eca25bc4b713a5365e6cb8cf09d771d941ab4eb9a2c2108275bc74f28421dba623cce72b2907b6397898f03da45aa3a9c753188d3ad601880351f1d3acebb9900e9b97070474c46a79b7259b42cc859b1c92448435341f383e6372c7d78337208d3abe72e8a3b1de93aae2cd859919f51fe63fc90749d5331ec2ce8c6c8ff341c479a906d0ff23f2a199cd450b2e346a0f9cdcb06660cc47ce41ed83e607b2744cf551ed60cec7ba4c478ea2311a148d25109c10a0e14182910d21264e2a7804f1325376606384a326dd1a9e74486a71bb139fe73f8bbe89af135c6394ea38eca3a8a753c3bf0eae48cc4f64c11982230d2751c12726b2469a2b0c5dd0ac13a263538bb09d0b07fc350827e9d071d3c1b682e3077a50c49e34ab380c2017c1c08ab29cff2e1c1348b7286c31cec1b04e7d8b2a47a273bc4272399184e34a861286b70d6c1aa94a5057939267248b7306ce2efa2d4c6bb0c6a16a2732c379212239261b68e489cc33f1c114828522860ada726c63f0a3d392e09c96729c932efc1af8c249c87)))) (q (q (ReplayFast.packedGroup 6 0x3bec11980c9053611f4aac881908621094911907b20e24c7c543827886b30d642048a251ee1102614d8efb090e5c121acc2b31e6a04b40a4818313e23bec119802f01920a6c40e854b20e201c44d7840920f50ace09680c30af6205c40c87f124460acc2ad8efa856704b42bd88171006060c47b8f7080133f2c0788fef0bbe41e42b680091df60a6c03f8e1080f707240e382b1056a0d62004cfef1f96177c83c856d01c2177c83c812d0b9239d42b2953d0afa4e149d08a45101620144068f3500f6002441a881110da05742cf85a1092e0ef483482b105660ad482083590c163144618942320b5227e733807f08f61ff69cd809a8ee315b403f88c8813302640c39064813341dc2ec813b03a23bec06481d7102e20643f89223156e026483c85f7113e3cd42adc07d2a6e559ca9684a508de41b4aa3907081333bec83b813b0bb203240eb8817100606d40dd8fa520d202642ad905a81333bec83b813b0bb203240eb88190ffa488c3b882ff114206d40dc8fa51e6a042403e8f710132061418c827891432adc83b813b0bb203240eb81d10bee227c4b38f34913f206c45081b11f4a227c83889af08de10ea55bd0770bb203240e890750bfa10cc0694771a0ee07443b88185151b14ac7b8477182c21dc40cd4a89825a3dc451d90790b9e2a0651281d694f3327c40b4a4581a2030c83a89f11e6928ee22385df0acd277e2a089de94570acc8204a1f9ee2060c77d4a1ba0ee14dc83849df8a6a13824dec5850b2234c24cbc487088254a473a80e1090e11042ba95bc8af7173c9e1440984b2096c0e8840920da11f477d8e711c311026237807708110bee17d8f3d2142127c84e42fb85f63ce424e8f3a85f7128c6da426b8af63c6a131c2630752059417d426381520ea4135938a83a737ec5c040df877a1e542e489bd132e037c48f8c0922362edc1d08ba3115a1d2c5968ced0d620ed458040dfa2ee247c5db8569223649b4596892110b61d5c1de87950b92277c5d185bd26664ac406f826303a64e824efc3af27721eec2dc90b8937b16642cd8cc30b6e32da4cbc3bd22fe45dc8ed8ce11812477465b46fd8d9213ec16a86fc92df13bcbc2492b81a25b8a492c47b261d015e02b81d6822703c419d8112923b0cec55b80ae91c33cbc19b8f1c8c6318d43188c92881b103431d935c91b7236c3a783bd11c20db4171873b28623e1c426886f168e509c1ee86b30152099cb7348e197820ef439a874f10562ef457580a92d622ea4360923b0d3a2ee246dc3bd0d5e236c05483b514aa2ee4470971d17792386997940909964f7a46dca5515d5226e3a788ad25e2321213dc6a525c24b5413d489980964a5211fc473047d01a63bc825f059201a204fc5b1013d224e06180d109551e8635b8e0c89871ec4b12428385920a0c57484c3161a295459642838592130c58683bd05060bb41e68127040e45ac5948217165a18d43d0428385920a0c261d20705921b5c59796a915d24f0448690fd2c6a130a443c36d1ba508fe35c869b04be1d8c16488eb123a0f7436f83e1047e10d409c830e90fb18bc31a93bd173d21763178635078520ae39a874f1519209e35c82c90d360ef412f950d27322394b6085db0dbd2096300863f11251f361de8cc68f831d049a2911e8ea72e3c1348b7a8e932f4c59a8c908e6318bc1e18bf68e5b2e742398bd88e570db475b400b818e127c005471fa7c23e5a38bc44b0cf62a22386cc271a8609a463f46ed80525822348c1652db51a361de8e428577145c11582ba8c3b0ef430e4687ac622fc233fcd4b1df50a0e7128b0c80030004141467780021bb2329c00119b5183e0008da48c1b000453c460b80022e32304c00112dd0c2e000830a874300041d046078002265a2ffc0010d19179e00091e48b8f00049f445a980025a222bac0012bd1154e00095188a730004a83452f8002548a1acc00106b11486000869089c3000439844c3965658c457e44b78ea216a2203c4070b6912be068967289271ae435e8d7889031b0490a444d99d23512216c6c92f4910863a485b4882f301cbb78c5c880f3504611976f18f50fc644d83d18ea20f421f6c0ad26450f4635b972687874ef407143a398de134462f43538e9e1db21a8c74f19110d3e25784c0868f0aa41a8430d9b761bfa0b6c72f02d90aee28c89bc802b17ac00a42238bce12da107c7b52ec5080604b8a3a83e31d3c3a941758d9e0aea0b9c347061904c62408dd082170a140f840d9924a0fc2069c13b0a4101060988a44802b111c1114013875e0fb2002c6a515bd0006000806300be004c2b3892b0003000400283f70d0e19dc38b8013008200543c992bd0316124c0698174802b000400a814d0026536c0b98013000a0fdc6f787e88083000400a814d002656fa00acde702e6004c000800507ee0d4a009c1dd000300141fb86070c16004c0208061009a013c709800123a638c45418a9f25ce083c97a8ac30b1e2eac50f40018082017c03080630026181c30580011502176400a8bab041e159c709804f009a00143038e451cae00b63078a9e802b0104303801300022a042c580d880030104709804f0f82012c00a805f00ba013401f80630026001401a83f70d0e3814016812d0002125ca7e8c432ab2159c74b40019c26012c70280491b9a04b40268e59009e1f0400a805f007e) (q (ReplayFast.packedGroup 6 0x67c0d081a31df63cd474e9079094a08b2436c07d06ba3a62314c07d06ba0ce474d430da0e201f41ae830d067218a474d8fca8c530ce47f7807d027211bc1ae82330c5221b445ac5cf1103372c83c486d86723fbc98781d71df6205c40e87f1110a2054836830f20ea5474a978f35037e41e240ac047006a1094aac462986723fbc06185259e6a12d60de8e98861b11bc03e8e751f4a04bc1868fef06763f2c25a90790b9e4c3ca9e8efb01a201ec83a44b580fa0d742378fa5025e3fbc19d8fcb08123cd4258c1c31d3110267d280c310b215fca9e433b9f4a01f41ae833b1d4241e219dcfef00fa04bc1ae833b1e6a06dc74c433b818615ec53c89af143d0c3603e8fa5025e41c41ae830d1e6a0cec7e581a103463a7483c84a5022e20243fb953708110cee1868f351f4a11bc03e80f1067606bc8348905100a488cab384158c163bea19dcf35010601f47d2812f10290c3603e8fa5025e0d740d681ab033e41e474e8fcb01e2045c402880d102221b414b9075057a3bec187906d0a6206247b842bd9f9601fc2924297aac6044e8388b4b093a06b483c407d846601cc037807720b60af4129825b02263fbc03e830d052e0cec20a8e4720ea034480e8033208201140008d652ab204ec09990771ee20f2470b96870c52352220ad07501a2096c1868253203a00cc037807700e60af48208045046600046b29559027604cc83b8f71079241b470b8da28677416c12d807d061a094c80e803300de01dc03982bd208201140898fef052e41d40688233067655642ea85dd20f214dc83b433b825a04ec19d4297a0b6096c03e807700021054a32829727a5105682d825304b601f41878e1720da0c340898fef20f601bc03b8073057a41040008497082a142423784b120e20fa4440951a8963416c12d807d061e094c03b806f0002044c7f784150a12385c186901d006601cc15e9041008a08cc8aa84b520f23cd42e780c32ab2146c0998d1f1ee215b4218c1831f95105624b825304b641b4186901d006601bc03b8073057a4104022907b046649cc3639423011628949c08fcb1e6a4dbc3fa887b0fbe546c096813b20e20cee2588fa4861f00044cb9470861b41ec0008435086210ac83a906d20e22b54a3883eb061901f682d81131fde094c80e803300de01dc03982bd2082011412d907b1df601f419d841520f207040dd81c31f4a3f2c79a830f086e10ac50d430f819208cc037807700021f3caa7830f0fe241d423795371037125c2804415a0b6044c7f78efb0192094c80e803300de01dc03982bd2082011412d907b0466086483b834b80024c1a19dcfef00020164096813b02663e9483b8f71038206cc0de83c920f23f2c29f8f3520da41c472388b5094a2b2420a4219827610dc1a5407da0d2044c7f78efb0192094c80e803300de01dc03982bd2082079c022825b20f608cc000807d1f4a04b419d8219105e20d43e7880b086e10c49da907720da086e1e48f7080fb08cc037807700e60af412d8253203a41040f3803302263fbc77d906900fa3cd400081b11f96206c09d813320ee3dc41e4906d116a1fac419821b0a7e391a45acefb00fe0324a96481b846601bc03b8073057a096c129901d2082079c01981131fde41a403e8f3503623f2c0df9079019241ec00088b510361fac0eb837d0ba61754237907720ea02f4b8448b5808a1f7c18d843720e212c629f907680fb0324820804520f601f405787f51066086410d833b1c8e3e9429f907702765df2089c2530226067c0bf81811e6a3bec13c80f482271fb419c8fa500de01dc03982bd20823f2c832818b031a3dc477d812b00fe22d483c84b10ada3cd40ad81ab102641a44038112916b0ce47d281ad035e3cd483480c1123920569d690788fdb0ce47d280f101da156c7e545a3888e1104b0b45259f9641e425dc56d02b50ce60d28f3506723dc40ce81a920f24194258cfcb010603bc00081db031a3bec06089030ada41d40ad88150fee1fb42958aa72ace41dc24b846f2e110ce60c590648013187422640018002002483b813b150d002600080091f4a39d40ee8fef027204cc82d8f71024703cc2a085350a5d00060048fa500023f2c0d981dd1fde2a5483b81b520f217240d88f352786205c3f880c3249241c425280b2800307747f780091f4a2a5483b85c9156e177c83c856d024634f479a81bd20d20ce400081d7102e203c41c815d077a168a19cc5c9152a41dc55b85df20f2048c2b6815300123e94a1f81270b3e22d4713881102b900067f780c91df600247d281bd1cea139425884bb144a00044574123952a41dc55b85df20f215b4223815303ba00247d28145009639d47398e6f158e06f406d90690a7e150429a943f0246049c3d58e9906ba111415e852f1c8e18ac8208f71184234dc0f883390e721dbc2929378958f2a5483b8ab70bbe41e40048fa51e6a129429f9070956f07747f780091f4a41d42fc80d11c0e205c3f881bf29f23cd254ac1dd1fde17240048fa50ab217dc0da81bf1ca92a1e0ee8fee944b03240618efb27023cd24b3c133152900260ee800891432a047b8460b831a41922d0d54720d9156e0be8f70881305fc77d435982fa3f2a004c5b100110ace0c788ae80133fbc09680430b9241e42fb85f900120acc79a80db06b241b401a85311ee205240c1818513e2) (ReplayFast.packedGroup 6 0x6c47e58051037a03747b880bf1fde04fc02089f120ea17542b68a4520d2000477d892508f6227c02c837d001e1fac3f387ef079221fc407889d116241b40ae84db0b260ffc1c384a109361c2a05fd077030241d421980bf01ae3cd40df907900a23fbc2e981a18002034a0c0c0bf01ae3cd40df907900a23fbc2e980dd1ee204fc02480410002036c03c842301a502fe06b8f3500a23fbc06e8f71027e012402080bf01a201e483a84410a5241b206ec0dd0a5641da06ec0d71e6a01447f781bf20f20104000814513e241d42ea8c4881af035c7e580511fde000406e81bb0eba41e206ec0d71f9601447f780dd02bf061445740dd9ee2037440b87f101ae3f2c0288fef115e061c7638efa81bb01447f7813301ae3f2c0af8fa5036a03720afc18101ae3f2c0288fef015a044409681cd1d3222bc0a7818714763bec83a956902be381a0c0c0d71f9605ce028821c829b0c44270413d80a232847f740d780a23fbc6f187f5100e035c2be8fa4826f0c7c124811384ee0a34a668efa81af035c0288fef1bc61fc440b8e75022604dc0e09079029a416c0b9818120ee04ec09e418181e61c544ef414d8fe2205c0288fef027215ea09ec5d3278504de08980d700a2054c05681cb1d32152473a81730a86123c270411381ae01447f78de30fea1ffc7b8813324020bfc08993e31d31044e0288fef1ee204cc1e78001038241e44b385d320ea262c83b40d780a23fbc6f187f310221fd43ff8083015a010482082b707a60f340898f71026603bc90083cf02b60bfc06b8fa503820cb483c905b0b3259b206bc0511fde3dc409987f50ffe48043f9881101de1d1c0ad850d100e39cc73793b5067e035c9804113815a0adc1e680410226416c0a3837e8227410405682b700a23fbc6f187f1102e1fd44038139026e044c7d24137866e0302089c1c101bb15ec83c40d78fe620443fa87ff00a23fbc7398e6f1ee204cc07792012a0a05640ad850d13d60eecb5b40c1825a4dd203ec04d056d014619c8fa5018241e40d18fcb01e201f483b947b10121fdc0d68f351d8e014477d407d818241e40d181af035a01040a6813d01ae039403e40d7818241e40d181ad027a010406b804f13b1035e0609079035a41d473483391f4a068c79a800120e21fe408984270fb2086a060c041018241dc0a680dd1f9604dc79a804901ae27c443b807920ea41c4221906d2ae221ec45b8296826f02b406e80c120ee04dc09ec447088610f43fc4137808227640279071094a0ce4027859503de03747e58001253215b451b8a59155a1e2c34440dd8ab6067c79a813720ea128c73480c120ee0ce47d28041025603b45aa9071009e10f406e8efb270654da09bc1a1033e030483b814d00820394223807c818303047e5817d03b204da060c3391f4a1654078947b100a204402880c11df504de0d0819f06723e9402080011ee204dc83a80e50b4601f66d082b68083060443681ab1ee201f41a59077027a01047e581a1036606ec0db8fef1f4a41e479a85d301862a020d5c34b00823f2c0d5821d81323fba0d5c04106b106060208fcb03024192020c34b008211bc03e835d20ee04f40d58fa5067208b419c8fef261e174c44041ab80fa41dc020846f06ba06ac7f7821d24460df4116cefb0a5639c47b8421d80fa010423781ab1fde20143be41ab81e204f490492231022014477d95671e6a06b4060405183122a32020c04100fa01bc03b800100a23fbc09c81ab1df6087483c822d087641d42ea930f08f21682116cfef00fe000479a886920ea140424b85cf1a7908760d58efb00fa01447f78139008201bc03b8001043a140483a8d65124906ae0d5807d00a23fbc09c804106ba08cc03b8001043a519483a80d11c0e207425881f52abe168210ecfef092e12cc25e90751e6a353c3928e06835701f40288fef0272054c83c85cf0ada44bc0d584971a7a02f479a41ab8002294c52b8cbd046601dca328cf320ea134c266955880a301f419c87ed1f4a014479a81ad035641a4482880510221054060c7ed02a60af2028c07d06723e9409787ed06ba08cc03780770002182c77d80c120f206bc8348e9d120a1c1c4028809092e488c02885012ace133483a40c186723e9403780770002240c2b69075103626ca020c33b1fde105403e833b1fde08b47e583391f4a04bc020821d20f10106017807d20e20cec7f7822d1f960ce47d280f1081220243fb830d06ba08cc0d681af1e6a3a74060936f2a3a010424b90752a5641da204c3391f4a04bc08a433b86763bec064802f045a01f409c8fcb061a41c4119806f00ee00042048f350c5241d4280849726de56743fa906d0636507483d440986763bec1168fcb00fe01f409c84091f4a4eb41eb9079038641a2204c07d03a20d7425a433b83a201f41ae833b1f4a149419d8fa500fa04e41168fcb20e2030c3149075061e102483646299ca2381a204c07d027207441ae8233116a205219dc07d027208b47e5830d0c52102419d462980fa04e41168fcb061a41c4023823300ee00042b4912128ca41d46b2842701a2381caac8817101e567a204c1112b924e042048f34867700043f4422da0e201f41ae86291f4a04bc116833b1cda3bea19dc07d06ba41c43148fa5025e08b47f78099067601cc00080c908fa11ec836907507922a22116cfa502fe))) (q (ReplayFast.packedGroup 6 0x249c46287d7190a18bcbcf82858586326a135c57f12fd025600d802102420252124c173047636c2121c24315ad091e3618720848708ec1c4857f226229b211fcebb0e5e025211dc5b102e508e61b6836712d908aeaf9809284035434472803883df18ec31b85b482e75bf40b981ef0b0e0804571850d03661724024804f009616741358457113217bc56b85270aaa2c94a9e88a683df05cc1158a75043a07bc548422d809e012c289949d15ae155c50282690eca273a115c1ef18921cfc0b98201009e0134024804b043a29f436081dd2caa071c1dc816513c2226453685591d6e5dbc1ae884313690876024804b03ba12b210dc04f00962264a4e85132bca0e342ab8a292ede1d944d642018092013c2608a4d03de28e42c38e5f146d07be2e481b283cb16648988a3682e705cc0d9c04f0096017c03185670a9d05ce024804f0982017403087b5167a15642f7865b25ee0b7401381e50d8206cc293817307b20f6c10082c903de2582100c5b503df1ce475b4173809e01240b9906e83cb013c0268a47148624fc3a7873905921a6c84b8a3f0c56595431783b9007506ce3da805d00c2017c031859d2caa397c1dc8a6d14d21a7c52e41ab809e013436195c283431b046b041918d765e620c0c1972ece066a0bac74f28860d3205bc0b709c64cb4adf851722be1d84366966902ea12fc115846482eb145c393932d22be1d84366966903021ba43798191125a05d42324191855e154a0c0d6ab265902de996844b22be093c3b086cd2cd2159427580b700f105ce799849f20e5057e1b3835f012504fe1d98092827b0f748ec9106826f5b6404940dd80520bcc27040db8092013c28c8bf31c41035e308919b11d202f406b964504ba0a7a06bc6030d6e18d430888cf23360dec474844f2315024e049838901ae15fc5df40d781b644c45f340938b62024c5c880d701b62f9cae48af504be2f543508601248e2efc0ee87790b0a2e8c10792ad0b6a2ec435d845711ae505c4338be924da23ec5be40db8b0e2efc72f918881af036c5df918301ba2f9c06d8bbf0afe035c1c4412990ce248c85440dda3e6036e06d8e5f0711036e2e491312599035e06e8af508061ed43d885b517d2044c5c883ad08062bd40898b910d7256d438987190e36143406b80db176203e622e860881af2f542018af502262e4435c869b05922674b598bb108ae167406b88d528721b7c5ee84cb128603e424841138d721a6c164825f2a1a1d8c4728d0681bb46141da87e526fe2ec422b826317221e1c3d88be90a1a0ef42ce91db123e1f4c336857281b71dec5ea8775012e100c4ce80a915ea1d8c5c88e95177e143422b859d01ae23543af943904ba2f744a186cf01f2148206bc8ab124615cc31281530735032e0cb85e90f21030600091251fd101a635d8068817f31f41b68b868133090c12386dc812b1d941b8860680eb1ae41de823f23ad01662b888f480af028c04a40519e8601447a080571be23c6202bc04b1e3a01447a0805f00c2015c19793e105fe0e0202bc0511e82017c030837e80a301340258f1d11c2015c02893e11e31014602c8ee5005e013c7a4802100ea0804028842b084a3d4ca2d8f4680a301340258f2f1e3a04bc02880f11e4206147a1407583163d0a02cc18f1e85015e00f806105fe015c796820d00b20a347a1405980c20bfc00f80571e5a0834026804b11c23cbc11c8f1d025e013c7a48ee5005e016478c93b510123d0c1428001019601c4a428f5280b30bfcba8405780963c7409783031e323d0c0c5818f030a3cac7728e5d1e42371ca9e857d274220142c089a280a308e419b8830808701149594041922e159a007d3e726dd00364068803114a205c02b800c800301447f78041000202647e5400181ae3cd405f907501b601447f780751df6032401780592446010483b800f1f4a04b4021800101e20df4237843b20e210a4a3d8d4b1012174c3f09079038612e4acc88af2e82110483d906d0a5a064411d8f71203a04dc82040bf808241dc21980511fde177403a8efb0192068203ac075101a2294020907700a23fbc0078fa5025a000405f8fcb0ac241d4187906d085e176400640bf808205ca03ac00f1f4a014403a8fee80b3003c7d280511fde201402c807591ee15f42188f7080b301447f78efb0192201440c804120ee003c7d2812d01ae3cd40eb85d320f206e40e18fcb20d2030403f83bb087204f4409404180a23fbc02c8d6500a2035c79a804113e205240a7905b1d323dc406b8f35036e3f2c0078fa500a23fbc02088f70ade202c40282ff060620d49119065203a044c124820d208207946284059801e3e9406b8f350082016483a89f10292053c7b8905b00ea04a49da9069066e28aa03ac0511fde200c40b807501923bec1878e1880eb003c7d280512bb63fba02cc0511fde003c7d2812d01a222840288fef01a2003c7d2812d01ae3cd4000805920f206e40e183c903ae206491182b30ff5016606b8f3500a23fbc02c8fcb036e057a02cc14900a23fbc0078fa50cfe003c7d280d71e6a01447f7804101aa363443b844320e241b4ab884c70af9003e06b8f3500a23fbc02081bf20f203747b8813f017e29144f890750baa003c06a8d8d10ee108c221844b20e241b424e83e908ea2b3c40f8e170272416c18c8074801f035c79a81bf20f2) (q (ReplayFast.packedGroup 6 0x2ac09785b9168104be0278049025e119c505412fa5f60832055c109012a00b407f804f009211bc00d808508ce006634c86b900be0174027804d00c2018c51c84d9209e438405582c30dbe239487e96311362006487a91a9147d02ae35c804d0092454c15b8a3f077245fc30d93ec810b11bc00d8277012a00b407f8699009201440278b410486114426885951d9e02140558392810b1ae43ba88e711ca0dec87e808503d258c431291a904420ef4419826481570254016804f00922d042ca80ff09a2090c15e846f003609dc34c8051009a0b0c16582b7077206bc31292cf124603d409688d5036642d4b6f828d23f640d200dc095005a03fc024805100ba013c026801b00c20b7405580010592281c49f80f50365042604a803f005a04bc1248049009e0abc2c38a130212282c2d58b40855f0254016803f025e164412442838b0e29f2124c28301fe0124028804f009a0924ae48a2d0d320abc1619153140e0adc5618a4d077245fc268892321c2235415996de855f1ae40278049055e29345a083930b2a239487e89ed2352273c87a8ac2855f042411f428381fe017400d802100c2018c16e80ab046a0004141840116a504be016802100c61014097429f949a0a1e15681b2849308d4ae48ae2846b017403082dd12d20b24000420d80ba013c024806105ba00041648667127d06ce0278049164e3c3a097c05d00c2123433e96870152195a084c5a70a3103fe07f8acb00ba013c026801f0092018402893032b92265416e8959041a2a8c0ff9033206a127c5038a4281ff013c00e801b003e008402480ff150a05cc4878b410b0616e453440ff81fe290c2d6851881ff013c02485b11681016e32e878c807f0254b90402d812a04bc016803f2b22013c024829f14a203fc4ea85e7077a277201fc02d025e1b5c04a804f004201240318051218242fc213803f1f1606cc2378475080242f201fc03f05fe04bc04a90c1009e42fc213804900a2031c0258fb300b600b436b81091002221426f858f09b900fe09780952182013c85f842700920144063804d2096012c7d9805b005a1b5c01f801f00c25d447c580310256164426e8e3d112e08dc11a9223000240bcab3820d050e3c120d9c0c709ba225444b87f124464dbcab38fdb03063c1202dc02d025e1b5c04a805f009e013401f801d00420124025806300a2092435495eb0366043c94484051ed20abc7d990c1209642fc7c5902f217a031c21380ed0256079c11a83e900b61f6c71e87c7111211c41fe8477010a10445c48ab8855f09240d986a9009e012407f85e72f3627741de8a5084930124027829f1499091e55989ca84770ef4502402d825e275407f85e7012a0124028804f04920abc24b802d140a08ec1de8246857b0124028804f00960af2157c12f012a0aba15ecc991f710abe024804f168216c4ac8804900a2013c1248b410b7203fc4ea85e7055e2a641de89e4855f0abc2c18a7c855f160c1de89e08493430424f90be8367018403186cb0cb22922097c095025e16546858595036507960f28a3884772b5c92d823b139d091e571802d14a1090e0248051009e0134826849f209d04be0278095009204bc0b983d314a22d04028804b035e06ec9678d8b0b62090c24f8fbd1fc25e0c2be424380be013c02580631f7243847ef85610ace438a11dc04900a2017c0278061065e0dfc1b3823a82e7170c28c412f812a05cc097423f8b0a29d20b9c049009e0d3c026806100c6457c32c412f812a04bc35495eb005a291c4bb8dbd075a29544ee402d812a1aa4af580630042101400e805f021e0124028804f005a127c58a8531219900b6123802100c6101494490d5206a013c870804900a2013403080630cb243b4159802c825f0254024805107720134025806100c605cc8ed8923123e1e7c121823f025e2ac4124849f1f7a413c19b89cf035619641578ac28493013c026804b1b7e23c44e781ab158504be3e883b900c2018c0978249048e1962124c7d1009e0134bb29283153d04be39a879f012a0124028804f009a00fc025806100c6185c206929d0cb2274409782af1252092415990e1018e2d6c3ee87f5105a386c04a804900a2013c026904d0dfe007c13b8533143a4d347638f0c8567127c30d904e849309249ae42af8c6623c4124c49f21d908fe11f8ad684870ee48ed8921118a1b04024805100be013c030823b04862b5c1248ac103560dfa124caab0e7a1a7402f806100c6185c3aa86590dfe5a0481483c513f9090e1dc874f04861cd46ca862f0dfe0b0c01e4243809e01345588d930c0a18bcbb28ac2847f0ee48ed891f0fa20254704936312c108ee851849f213d05ce1dc8a47149a4cdc48f87d117c2382449f4095847602543c187bb0b8a05ca04ac23b02e6090c04a85c50f75025611d8173049208fc04a429f81fe5e6a11cc04d00921b2416040958ef6017c03185670cba02543d7829f189216542dc82af076608e414b857f0c390abe32e87af15d90a7e1d6865d15d908fe0b9823b04921ebc2ca83b9047e5c64b888239852e1d3c3ce8921118a08e44f442978a3a275a11fc2492e3209240b9823b047e007402f810f035e06ec0ca423f8f5e1dec1d9878700c2017c1c080630ace1654026801b0042012c2dc823f07723124364872103e209ac14b9337141209a44eb42979242) (ReplayFast.packedGroup 6 0x26aa028c01509f5013e00a82f2809b00544cc404b802a263a024c015122100fe00a88ec805700540154021802a01e200fc015074a25d200ecf950ade3efa00dc6bb0931006635c8e7a802b006c2d880490032006c00a804f0096153c2f681c68037014401f805f003a0084031807d021e007c00d89a9075a10142b382be803701f44b6801b14aa272a00fc01b007e0054028805d0f2a0134bb78061003e2582030c01b009e01249369747012a234c35a86c10586249c91c85bb0d1e16540bb81e4809b013401f807d00c20f1c4b8406180a2018402f803f00fa0ddc00e810f0042018c1af8405203d013600a803f00a20174030805f00fa0ddc00e810f009a012c89680ab01b625c41c6835f211e14ac74440db8156006c01f801500a2018402f807d06ee5dbc06d83b52be2024a06dc01b2ede258400d926d11a6249c2dd85950f8902ae01f8015225a01f4028801b12da26a452a8246810b1abc089405d80360ee41df83bd225a26a2028c03f0032017c02e804f00c6036cb6c8567286a140201fc01900ba018c01f8a9101560144561808501fe14041e6812118b61a2207fc01b0032139c516804f009a012492f8963025e281411d8a7505ae2592042c0ab003201740318507079a1b54042405180ba013c02680632b8606ac02840ab807e006c3ca89cf077e2b5c055976f078e2812028c6cd0a0d00fe01f805101b7018402f8381009a012c5ab4051803600fc02883bd01b603d64a7976f0125036e4b689cb0e820b8c02dc74f1f0d014600a801b00320124025805b07720efc0e287c5135209bc028405b80361e543dd806100be00fc1c0805b13ca36e4905405b807e016c00d87950f76160c89989e1078e399202dc58d130d00fe02d83cd007d016e01f82ed0eca4a1a028c04d0092018c1608239044500fe02d803f00320174026804900c60ee4160823900a100fe01f86c90032017403180518daa141a01fc05b002a006c3ca801900ba013c026806124720b0c6d6805105ba1bccbb2803f01b604244e740db812a252c4b285830b1e251c329893c812b1d5c024804b24da188c46981d1124e587c0e340518092014400c805d00c609dc16980f50a12141c0548daf0b8d00fe01f809480b7099c02d40ab80be013402580610f760dfc4e9405b807e006c02d80ab1409016e01f801b01b603fc02d89a9021324d46bb89be81ff27944a58d771505016e347825d007e005400d80ff123e446c02d879b127103fe1df875722fe1e742c196a314c1036e342872080b7006c88d959b012900fe9768015802a00fc02d80db00fb042400c405b807e005402d898712e205bc135405b807e005402d80ff02ca279403e858b13b501f600a801b0f2a2f1c03e40ff807e00540b2801b13ba27944fe874f0f660db449088c513d1036e04a816f1b3902565b18a04807f00540a9801b00320174027804d0092018c1de8095007e036c0b992b111a6249c8bf80ff025e1424283845d0d9a18b4264874d2c3d05ce4c389a10b06059c4bf412f84ce0b4c364923881ff2b0c541858301fd036e01f801500361e5400fc019003e018497b95c9076a1ac4a7b87bd0dea1b949dd9320807f006c00a879501b604bc01f807d8f7e1abc00c805d0042018c8dd84051ca500fe06d812f0d5e054c04a801b077a00fc4698927002a01f2097c153012a006c1de803f11a6249c06d801500323884354807d80fa19743c5407d80360ef48bf8795003201f44c88ac112a257dca714095802a006404a80db02134c0cb6c93b70dd6388206dc01b077a00540a980db0212480c4a541098036054c00a858d01b503fe0b38a6081b70ef4548896511d6209c4698acb124e45fc56181ab01572b5cbb789ce80b7005402d4095802a4ee402dc1671b39005600c804f009616c402d854f0bd6005202dc5b102a6006c02d8095149a1b041168a7502ca167422b870f140902562c3801b00b6006444c85910e7e086c04a8a3714da13d4360874f02ca29a41c686972051016e00c84e500b6161c2c880958036086c509405b945a16dc11f403fa56223ac498402da0be161c724401580ba016c3c58aad0029006e0168027007e006a03ec04f009a1bbcbb2403f805a0064024804b007e17942f88d8e807f00fc00c805d00c6141c06d86d10f46021201fc0190dea0f4c024807c805b00b4b12803e810b01340248061056e0b04133965280b7177c32d403f805a017c00e802100c600fc98195c9134a043c2028ab9251225a40ff805b12d201740308ad305ba0b2480c85311ec5016e02f804d009601846b68adb07021c6c75d8296807f00b42d88ae3005a0874141402d8036006402e8063229a1e94283401ba26629f42bf8a988033013c0248095007e00640b98a51168216e404a802d007e012400c817314a2042454c80ff09aa08d413b805114fa03d478780a90b0228d200cc109009e012405580190cce006c02d8a370b0628e202dc019012a00b407f81090156006c02d80a9009211bc143805080b7017403082dd00020b244a58583128d006e00c8109012a00b407f805d00c2006c05482dd00020b244b2865d2279006e024804f0032199c237809500a2018c727829e8033042404a802d01fe006c09781730032021451686b1145a0ed402d412f815604243c18a148033006450540ab812a00b4027804901fe))))) (q (q (q (ReplayFast.packedGroup 6 0x16145d3407b804e1aa437b4025876601cc03d936104720094109823517ca2fa40e981dd059217dc2fc80010ab2111cadc90972d5d08d61d68235195224bc652423583fe0ecc0ee88610bf24ab47f384cb0ada15ac123407b87660eb472f8bc3190234cc0348cc7047235144978d4080d3097c17183fd073e2aec46388c107aa0e52012c3b31cbe08e40128d41178634cc4978d44804b08e489e871b0e260ecc0399361046a00940ee85f7255a1564b35827500d2115c68d8bb5125e345a034c23907660eb40ee85f909964ab43bd824702a6064c03d8127189a135c03481d284eb35cc6b79097128635a2123c25f0ef21a8411d8be517d22ed435d88248477097c17189330722219c92a8531222d08d61d983ad1cbe01cc58f8c81172a325c654892f194a08d411cd763031a252211ac58518c5066e3a787750c7e104c54d417980e62d120b8c73528924b82052c6a922ea1ed4930825912de08749ee40738d624edc45f96fd014a05c40bc807282e3009cae440cb8b32167465740a582e2032c0528c7d048e31240cd859d18de4dfc0d9419b819602940b88c7d033606ce2c28c5e83370ed406580a502e231f41238c490fca1c6c0398c930a1a4dfc6378457033646a40718c8d2c622fe20cdc0730d721dd4491891f0ebe1f4c12e82390ae5029605280730f2a05e636b9136814b032c04982e302e201cc35c83b50b921f9438987190e360ef40bc81dd20d6029461283791c92542c1c28ea72c563fc2052c1dd1202049c0c080a5079a0d6a0bcc09305c6066c2ce8595077a0ed43f287330e321434388875702f202a49bf8c17120207740c0417985c60ed43f28733077a143438887550eae1c642c28cb719c205e4604419b877a024c1da87e50e66172417180730d721ac43128e030252248448f892702a62354428911b0fae16f412e8665046a066c081967c83370c1c184836906d607e4019829505861b7436f83e1086a0344aac8585144d066662c8a551739032e0658171a5ee1c6403987950dae5a0c89b40cb80e61ae41da86b10e7205c40b087e5033606cc52a836d019623346ca83bf0b3a2fd40488c68819706cc52a86b1076a01cc0b087e5033618bc31a80e301960efc9de8bf4819706cc52a80730c6a038c31786b1076a05843f2819b0e321c4c28687390e9e1ae48d8872b123e15643e9932d18d2167422b85850ae631640a980a90332032c8b9855083671ac41da807302c21f940cd871917165dbc5bb81b30c5e4ef45e841b397160ef4bb78b770e724b6c0ba419b833606cc1de8267265d06ce38d8267265e0ee41df8b6d22d6469c8359694833718fc34a87390e9e1ae40d941718e721d3c35c827702e21a5431f819b170e06ce1b6826711a24fc4a16419b877a295466688db173105c663b8a55177105862bf8c4880e708ec13983b504ea16d49dc95c9004e55ec3f287192d0605c4039823b04f6058413983b504ea16d49dc95c9004e55ec3f287192d0616740cd81b3175e4dfc2c28ba0836729540d98ea8833716d428685950e325a0c3ba871306f21d4c52a836d17ee3244754860126fe41ac2a6894d021e1564b494073847609cc1da82750b6a4ee4ae480272af61f9438c96830e9e1dd43d88073080e1d4c2868a5517ee32441df898511bd01ce093827b04ea572401383b50fca4ee411d827300e6029438d8713033641ac1ad419b8b6a1c643a787330e361c4c0ee83b903764cdc49088c525b61dbc1ae8357054a37da0b8cbbd14aa31ea039c27b02c20ed413a87e50e361c6438993b903ba1dec0cd852f021e0d541ab8073054a05c213dc23b04e60ed413a93b92b92009cabd87e503ba06548b9827b03ba16c40e483cd226a0de46fb427b8e325a0c2da81dd0b2a071c0e480bd1d5209a41e68c39138227140fe875284eb08ec6244273876a5e8462442498096090a11dc23b2262091c1244265985214746a2420b86e6082c5184249876a5c742bf95cb0b16331a123c23b049208ec8988247076a1ac4132827304ea024c3a3857f1c92309413382d30eae0a540fc822284eb5b645db427394aa1ac44c093b704e5099611d9131048e09941da86b104ea29549db971d04e509d61de83b50252224413a971d01bd09d62c28cfb0d824a4c36482d3079a0fb2139c57f04d7162c5cc42658d6216642cd82491d562954bd44249876a08fc363826726420b4c05d8ddb2ef1091e11d91310afe22fc4c0858b18a9090e3b2860e847f099c16983cd017a266a11dd6fd227108e60a9823581520ed49c58197033200940f0810e84031ae41004231876629920fec7370e9e0ef4171836d1d062cd4afb9431044604ec43788fd03fa0f7464280cf0c8a212a116c25f04f5088e17183bd0f0a49d2110c22f079a0bb48b5421d8b5a02da10dc12d248a045a05bc41f016d04260a28108841b132c87e8e7d0be503763d788fa802b005406e41ed802a1bf20f4c015133d052e00a814a83cb00540f641b3802a296a0d7c0151a4906ae00a82a282f7005427c4177802a0b520b9c01505b105be00a82d082db00540b6412f802a09d2090c01509d5005e00a80168213005446e40bb802a02ea07fc0151105036e00a8444815700544ec4095802a05ea048c0150121004e00a801280fb00544e34079802a270a031c01504e5018600a823080bf00541a1405d802a) (ReplayFast.packedGroup 6 0xa6c06489af01a611bc23e843703be42bcaea90ba8023034401890b48017039c85c800b1ffe004485b85d3007d00460a2801100163ffc07390b9007e1754023d4db216900fe62480118022039c00585f88023002c07385f700163ffc01885c90022002c7ff8ea5027204cc84481231f110046008800b1ffe039c85c81d7102e1fc441c859f0ada3f640d880b31e85004607390b9002200fc29f90b1094a3d0c0d88046807f002c01f80e70bed011e0058194807f002c7ff80e70eba42e2018cea5019e032406190651e063d0c0f680548023004400580e7006217dc62440318016039c85c8ea50a7e42c42528f43037a048c3b4401180163ffc07385cf2171002e0ce8fd901ce42e42b6800b216e172c89781dd024e069c60e90ab0f5634a41e0957d18e9003e0c48f028017002c22389a701ca049c0ce8fd90a8214fc0a080e7217206940d38f43215603cc0078f89225e15b401f90ab2162422406a80ff0496516485d90490662186c610400f9e86020c07284472162040c0088001018a02bc00787f508561ffc85d814b04aa4224a82902c802342c412b80ff1b32092c0249459211242ec824927d06622de2007c0311e86020c11980470162003c3fa80110fbe04d4844825b049a42ec41b9048801706747ec853f2162039c85c90b5084e12740d28f43001622e4ab140f381ce42e4252853f2161039e0d481e701e614ec85b8547216210a47ff821f038216c485580d307b24a8c83280e72e7503ce2a485431d4a03cc29781e6843f030c0df8f4283cf07043b440d587aa000201fc253007d015610f80bd27021ab402a90b103ce0004044828f205a08f406a84fd186213fc11d90ae843f4e0413381e70002035475282950aa6087c8578235217648741228055186213fc858823ba16e17240ee8fff019e04ec40a423583ce00042248255015636347ff83db2112053c0a3973a843f110427e95290ae9079e9c08277011203547528bc505020a2c8168553158a0b4c15390bb09fa015482490af2162079cad793a927c907b624184890a7101160d68f42807f40b4126904903ce011412d90bb00ee00fc000803302fa06247ec8f0304f201fc45187eb0fce20a447195af05fe42bc8b98fb101e21f0c1f3840483d7067c7a141df885210bc85883eb215d05ae2c285911a710126128804881cf095c22080e702d5074e0688a00801f129400741698d721aec68e41558f161ac428f41098d9e08bc87a8c8d0582107405c807c820f1b54290410181a237ca046d53d1d4d01ee39d83bd06da2332015c3bd04be348a012cc852586441a011c10702ae05840128109011a009c27a86ab09165a1c0118d050cf60964015807b08da062415f407b8d565a142b281ec80570edc0c3888e8047117c355802309ea1ed4a0c91bb00f6341438c871b031a063c0c38259042a17f4b4293dd02ee5afc0a28101005502360b0802502ae041c08480a707ee152c04681550f6a13d48dd818d0bfa5a143559723012e05a40ef81d282d31ed435581691616077e36490f5289a45f4a3641698ef6445c46588451d0a0974364852082ab1aac9b0846f0b0e2fac56e8ae116d6362402685e7195504260ab8161004a009c4a4410782ae00940b0807321061e9a082c2d304ce5652026c1ff0d420414af14025820e00940ab86af075a5ca401393ca804b041c0268025194a01cc58f892f1951041e01281070b0e32aa083c58704de01346c3963b0a1a18043bb8d8903be314a026c025172a09bcb1d81d2804b013428681570eee161c083802505922dac357802302120b242bf8b50824b0e0c585410995f20e0c30090f916d22c2c389871b0c7e279c3a88b610d9e08bcb16894320c604940b44025809a161c0848beb15f200942bf8bce804b055c01391bb0b620092084c157009a041c08483830a1a18043bb8b69161618fc4f3857f0ea22d445b08027277a43d4000843f2b7104261718157009a041c9b081ff12e620fc45e8851250a445a083d36108de2f945b28d5715a22b3435081052bc616d2082c2e704be0b8c28686010eee0b141638109118e03ec1fd83f910a621340828841228a20840838e8524da0e4413d823b02aa1fac41981eb0f91042616382c505ce1a841ea836b2bbe041443383fb2ae901362c38073009a16c4084404d80e6055c10f804d021315fc6b1404d81521acc0ee80270bee17e427b844704ce0f340268e99059e017c08483470399087e03983830c3d084e0b2888e82af055c2b4858500e64d9a0f5c21f0fc5055e11a82130e8a18043bb82470a1a16145198a2f1662318c35081ff05c6097c13a815725360c7413f8245020a08ec04d81070fd60c24499883310a621340aa9255228a208430a95df07f21f243f1833d043d055e17181ff0a1a1d1441f88510f5a0c143b38cee820b097c17181ff0d4214343a287df0f9e1fac417827b020a0a0c13f883f107622f442887ad228a0c141c895df02ae0cd410f861503d60fe43e1421f8c32087a141c23b013509ee12f82e303fe1a843a2893313f2055c04d42758c8a33ba11dc07f0475091e2c2858719e20eb4677851d238a303211ac585046a084c677824700e624bc59842738b5a0874a234239875257ea11ac2350b0a084c11c82478b0e33c211cc5c919d61aa401382732e462cc41738c62846b16142bf8cd28427)) (q (ReplayFast.packedGroup 6 0x5040488d0f00565b6466f4141877a45fc48f911b02a223aa061d711010a1ed406183cd03ba05045c783bd22fe247c88d966111d505060619711010a0db49fe814103f70ef417e41418f6a3242061d711010a1ed42e480c3015e2f6a061c36d0e76050407193bd23ba18bc63680c30d8236520a0c73b06da1d3c1de8e83166a226c38182232826033c09d84370c5e07ecaac93bd1579034e05780e2810b1a6c3a7808505da034c31f8039046223a2069c0d3010a1a6c16486b90e9e1dd40a08279069a00ec491891f124e210446a911b0fae46b426581eb0ec6097c7588075012e113c6ff8a1884f30ef4b6c8c58828311cc0a083b9044207ac071803911d2466c1e8960504eb102c10b8468828311cc34d82c90e9e07ac01d40d396ea0216b8882c90d721d3cb7e873904e202149fb814101a60ee41ae82df234d02165c580850e5909c639c869b05921ae43a7836d14aa07aca16426f8e9e1ae431f8e23060222f492a859511d23312136c0730a3d0966889879c84af2d0c7268b4484ab096ca9a4251adfa1ee207ec25f08ae1dd4aef8eb111a6247c33940798e5e0bdc07e80788497461c6c34249877e0d9c75b42478d82246a122c7650bfd08ee1b68bc0846b36dc83e83d920a1022604482b5056218320a6c029029908ce31793bd2e25087e05d86d501ae038a10ac1911aa22a5a107c215224a1be2106c63f0d721cec71181ff1182083430941ed8a3e008c5a441eb8c5e18c41e141e784ba1dec0f38b2d01ca2ce20f3c25d0ef6097c62f8c6f01cb1abc07241df9992330a0decc810b2e31ca0ccc3891d560cca0c4cc11191e30a42cb8c1a82ff05fc61e9131183e06242bf8c2a831305fc61e9131183e062461c85b103ba083c2c28c0282ff05fc2c38c1e82ff144c0bf9683185506260c496fd187d06260cd80730a3e06240cc8bf508e6021460141898312066e61e819b121a08220c4d6d90312300a0ccc7950dae0664615817f187a0eb40d2c7bf000d06660cc89270fae247c3e88921118a248c46a8b770d7226dc4dd93c1187a01cc61d851f06da0b248d691d70e9e1cec1f286490c9604020cccb77034a30f40cc83b911b2147c88f819b121906962e486b9136e26ec0398c3b0a3e39e40cd836d0e9e1cec164886f11ca23f43b7876d0dbe0f9421986490c965b520cdd0fd03320ee41de8bf50336018c60f419ba1fa06641de8bf504de0ee4b26858718790666312917f186e066460f88a90176304a0ccc5b71826166c72f8c2a831301cc28f8473240e2fd20bfd1330b06307a0bec15310c5055e192825b0dd9052e38f8fc0828318fc3d440af815e323487a826d04e20be44dc41358afe2162091cd41004635ba08ac6b3072d042635584430896382a083ce0f23f24b4467840a58d525c8c5c180a5173903fe0398ae91742001c1d68b832d862dbc47d8ba710fa0802052c7b51ada4c0c38c83bd014a5a0c5cc40a58f6a4c0c0398ae9014a1a8412f8b9708ae509207bc19919b103ce0ab8cdc81db14ac92e40e78b6217ea072c45d020d02de20f80b72b5503660ee85b10bed03561db800681a71a540cd40cd8eae4252062c3c10709030e1e58ea881670e0c42740b18122103a057c3cd021101b639b875a80ab077434840538e72293a024c02901ed011e17b8e60808b012c06c403f9f8e0922018d2290c3d00462cc91a0801f167430e400d889613c2005c04f0651001e00590b7000e14ac7c4400b801a003c7ff80110b92002c7d880071f1204ac540400f83ba00360038f89001a110c022400d853a003485a800b1f62001c7c4812b1ffe29e4703400d801a001c6898194801b00c40bf8f03001a002c7d880071f1203b4095800f08de045440292232ace07aa007c00f2a5500c60038f891ffe00c401f8f03090e011629890ae807f11bc0058fb1000e3e24076812b022a200c40b88052446559c01f403180163ec40038f8901da04ac08a8803102e20243fb8fff001a111c0188f031d8e00fe7a181b9053642e2018d465001f16dc3f4400da37601b46de8e14800f003400790af000e05f47ec8031087a111c85890b5007e42e4ab8849d10f622dcab1403f8062111c85a8563000e05f47ec800b1f6206246248f030afe133c0224031800e05f47ec800f215e002c7d881891e0611f401883b1217100c603f80f10ada5452007c00700163ec4006817d1fb203c400785c90bda178c85a90b9006214f4858849d2ac622dc45c887b100e2214a9f811507ce014cb4b846f2a5d00c6003800d02fa3f64221800f0bc642e42b6800b1f6217b485a80f114fe06242378f0300fe03343fe400f87920036003800f0016003485c90b7000e3ec40be87711fb100360068f03216e001c018800b1f6203c4a3d88090fee001c0d68ec71e8500c60be8fd8801b0624003c00b1f623ffc0038fd9001a1724008953c801b3ffc0068d83216d001e00690b71ffe360c7ff85c9000e002c7d881b91e86060c6c88f02801b3ffc00680110b92002c7d8953d1fb2060c003800d0bbe42d47ff80110b923c0c0cb800b1f6204b40eb8819244655a40dc8f42801b31240a48fff0bb6011a003cfff2172173c0058fb11ffe04b400881d71032488c40b8803001a54f4a488fd9000e060c781952d135e42bc2379704801b17dc85b8fff2172002c7d8812d001a15f47ec81831e06) (q (ReplayFast.packedGroup 6 0x18cc660405780ae021e00783ad02ca297a030c71b03ba0f349de92a7040e3c048c780e703c6046c06d4057801e491c01c80570d821ae4043806102322ef46968a6714c607f2043c00f03ba5e1c67d8c6514aa2ea202bc00f2606035c1de808702321d3c8d88921123e231488d805700e604a45dc8bbd15d618fc10041298e9e321445682568233003c92383bd00e6024c2da8d2f2bea2d12043c0d7001e021c02b8073168a024c69782e700d218bcb528cc2810f003c92383bd0e9e46c448f911b001e29540398bb915d625f44bc81dd04be1a84475978707164e545d482e905d6021c3e540d7801e00e402b8b8718ee01cc58880610d5235b463e87130e9e0db4a0093fd0c5e038c36486f90c4e0f0c152861d1cc9018602b806100f32e1c63b8c7b125e01cc588406198fa015e007924680734c0c007c027026e04a43da800f0b6a035c03080570f0e0ecc04995f317f201e449188d503d600e203cc079015e31f408c80e2827f0b2435c8923124e23543eb91ad2da600e209bc3ad00ad04a602b83ad001e0184637800f00c227ec4fb80d70f6a16d42e4812901c604dc1df809117f104de3aa869b05921ae48bf88790076248c49381ef0c7223543eb91ad2d9a0f72094d66f01ae015c3da800f0b6a477409b95f3027d035e030805700e6003c1d68b1a81931d5c3aa8b072c662d7a042c3e107ba1b7436f8139013224aa030c3bd00ae1e243da800f0b6a1ae406b806104be1d8c100950d08e65d1c0899399005e20ec5138cd907c20f7494d86410c8604e4064885e80c3035c04280730f6a003c2da8e79077a015c3c486b9168a04a45838757288222cc062803b04ba23940a98cf50b521b7c3678d5908c20182094c073001e02145a280d70f6a16d473c83bd00ae1e1c094803b0c5e4ef467a4079a87e169403c824482531d545af9315287e169403c40d780e6003c04287b50b6a0b2404ace5f168902161de80570f2e01cc3da800f0b6a02541648085160e58c43ab82e512420ecc1ce8092810b1ed400780730b6a0b240424095801e1ed42da805700e639e43c485c9012a035c583808582a2091c04240d78d72542c09f403d8a3e257c4ad8e79077a0e0c35c80d704ba079c2ce8129007a0ecc46a815f0dba2c1cb798cf481af0ef435c9399242e505c1f083dd11ca115c04c81390dba1b7c32084ae812b0ef435c825f0ec60804a86847302264e64a0b802f11ca289c66c83e107ba115c8d686410c860324725405780e61ed400785b50d72172473c80570592025406b83bd04be05d6100950d08e64e64a0b88e507c20f7422b83412359035e06b87b5001e16d402b9205192605d4049966301c6084462f91e32b6908462c2809482eb1ed400785b500ae481464980d705921ae4b6c8c5f03d6142a06bc7b5001e16d402b92050d72035c04993b72db204dcb188923123e235488d91ad24da132c1d185b3017a2d3209bcbf908e6302206bd5f302fe12145fc409580ae003c3da85b501ae02548e28165184a0e9c11540d780ae003c3da85b5226631f469783bd08e657d409b8cc280af003c039805722622d1202bc00f00e6015c2c28b2c810b024459c405780e61ed428f800f0b6a1dd4b6c95e501262d142868057160e2bbcb184057801e01ccaf28b450a1a56d438d87192db2014c049971116360ef417187110eaa24049538b5e801f01cc02b87b5010a003c06b8b190a3e1d3c8e28b0506ce0efc9a98b5d02ea2bcc108862f190a23f487e885723622904360821722be2cda108c3bf06ce4d4c5ae874f042224848d886c1265a2cda108c3bf06ce4d4c5ae885b2f1629020bad16f1631035e3da800f00ae255c4a980850a3e1d3c13483bd03fa2c1457982ed00521e4c3498233044225541cc91b080af003c02b8073077a147cb07834c80af01cc042800f0e9e1dd428f8e790c7e015c01495b50f2619d40ba82ed16ea1ca45328b0d23d223a411083cd0b2a0d1407180d7161d05d60ba916f15f505d61b383bf1175015e042800f0a3e05d402b83bf240a08620bac085238a087a042c3b300e608441de8269001e1ed41118a5515ca1ce41e68085119a05d41ae8559024e469c2d8935a844729545794211801e1ed410883ad0185084610883ad00e6087e0078ae706da1cec42e88cd0772034c1f882752c9508461d6800f043208441df836d117609b210cc07315f508460398ae6818701cc58c40858c5e18d49de8af080af4fdc44388ba801f003c1d69205001f003c04280570e9e1dd43da8bf706ce030c300873704222e3c98287010a46231a108c211010a1ed402b800f005256d420b8e5f0b0a31ea108c0850f6a015c0078bf701861e249db8141877e0d9c4f989ef171e49c41088647109a214442a90fd10e6241c8bb921107be0d841638218818702143da8c91001f2c0c06183b92e66030c02b80850d36050449191e90b2a0ee43a787751cbe003c10f8bee82831a6c16486b900ae235436e863f02fd030e16480570185021602b8269077a021416480c3a7ee05fa042c3bd0f2e097c134838300ae1d3c3da80852362248c48f911b115a2dec9db96d90d26105c0158a21182a16dc61140858f6a09a402b86bd0d82310405d8c1480af030cb8880850f6a05043bd83cd05da090c1d0916b18f608a42c2804b18ba058c05c80568283030c11080850f6a) (ReplayFast.packedGroup 6 0x2e60078b2e814b003c5a340a1801e2cea04dc00f169d02660078b1c810f003c6984081801e325203cc09301025bf403c4081801e021c0408b92810f003c36d8081a266161c73f407b816e08748af932d023a17d4127812080f32e541348b8080ef13bc139915f083e16b415d407380e644cc57f4073801e161c5844031801e00c201fc21319761aac01f80a91c12487416981050cf253ec279846308be01f43b283cd015e1b840f28709061500fe036898300da1aac1ba837302f6122cbaf868b007e0c4c003406d801e0352035c00f1afa367c0714061801e187c2c3844c809b1d041719030806b003c3f48e8b27d5003e0078c490afe00d40399131001e2cfc0268aeb2db2162c591403986d65b2201ac039001e312403586af22625b64b7e8035009a5dcc39c8bc3177201b45c380770492018203bc6c101f22ea2036d131009a003cbb983831cfe01b45dd80770d8247745d44077a26201345dd874f2a1a23f4b3a910e80db01b435e950d11f900d68988035012501ae0078c49007201acb7e800f071d01ae898826b226200d2034d6fd1a89012e1e6916b0452012c0b180b9185d019609f917e80c35c445b9405789aa12ac25382152ad5010e6db823507ae0f6c82e403798be037c677402f84be1de435d84d5059246b434d88e711de446c41e8eb10fae23ac1c5964908a2115422c83e105d60ba4b74837c803300bc00c86d704a2001a017c00f00321e54014c6d70349006635c8029006e00640bf95f32e8e2f5c1d68b8a8033018400c82c90d361ae402b8763040254342399399282e00bc31788e507ba0f8404093bd235a02640688139013610d43f5922316b60c6c0218819153a074c310405780ae09dc01b806480c300dc13b83bf02fe0184032d635076d01861de8057806e0eb40268b8a806f0ecc02b8029006e0d346b8405780520ef41d28c94806f249c3eb891f2236248c46a884100520ecc1d28aaf00ea3252014c78304ee00a41db8165006e4cec0bf40378d7257ccb1883bf131226344918927027e23543eb96c10bb646b2014c78305921ae4014819b006e2c0c0329631077e0d8c1b28923124e23543eb8aa9154a46b408083e080530bb401485bf2c6a09142c38c768033006412f86b900ae325439f93632896243487e89ed03d605fa02bc3a500320974b1d819b160608aa00cc00f04be0974164869b0d720eb403091ad11ca43f402b89ed003205fc029808f2821015e3ab805702fd01860078c830ef6135426c8c6901ca316202bc75501a5014e04880111961013689882ff006a00e60078160806b00d49038c7d18ee00e4640800f06da01dc03986a90f5e1b14588820f03fe409cbb9967f206d00e60078c7506da1d3c0398b1127fa5004071862f277a18740508bf101f62134428885521fa21cc483917707be174c8804035806a00e4173862f009a015c9de80531a6e07ec6a2405785c6392461280fb293249b2029c62f01ba4ef41958d36809b00d401c82e70c5e21840ff86a1070657dc49795e30c663a0c1dd82c3007a01ac61193bd1a6900f6b6e8ce8807300d40078d1f1a5e00e414c96fd1a662cd42e98a9280730ef4b7e8d32806b09b40bc96fd00e62d244a2894103fa18fc03d400f8986003a011d0a70ada3f52007c023001e0774015c5b10bf1008e90380730072008c27a8057010e008c27a8057005600d42c28c58806b015c01a802309ea00ac0d9874f00721ccc3bb800f0c0216140528b0d0a1a0db4a00870127fa18bc1e18bec8057008c27784f50072015c1de803d012600ac2c28b2d196e1a8436080fc8057336428f802b1a1100f601184f50072015c52a858500d1008e01c800f00ae013427285690046048c2da874f00a62e3c64880c306da50040a093fd0e61008e02b850d0072003c01a804d09ca132c73c8023007a01843a780790a3e31a4164859d003101e63a7863f2f2a23a445e88c513c501860498b1b1926598caf980e300c22fe201ece79001e46ec27286af08de015c01c80350e66132c2e483bd0226147ca04809316720b8c22b803d0e22505c161825d0191008e73c85690eee008c0f68c971ae654c468682c904be018422b86bb0dbe3754b174053877a295455a8baf17a62bcc22b86a104be4e52026c585099603cc07b80531cf2013406b85ed18be2e0c1068b0c80a716d462e8a55174100d6265803900ae003c2e4913d1ada1e2c3c786930d625c6c03c9173030a036c0c5818f01da00d42c2804d80a603cc07b80d7018100d601a80530f161ac42b481230b6a03fc1fe804c81ff5dd452a8c9081db3ed478590051fba16141f940db801e493a03cc00f0f1e0eb402b8039001e44f403c80878b0a03ca03cc0570072003c89e8d6d0f161ac4b8d8eb500f2156402980870b6a1d242c2804d9656288c62e804d1741021e02b80390996003c89e878b0d6201e42f6855900a6021c2c280d7877a03dca0480932bea2cb2043c00f0f161ac4349913d0072015c043858501832e0c586826f18bd021e35c8c9317160554124827102fd01e600780d8800703b400190d880ef01e463e406f80ee01bc2814069801e029407f4057801e491c02b8087190234cc0078073260607745a48bc303fe21840348d4105920302034c057010e3204699800f26062f0c0398b4905ce18bc6b686c904ca3514030944d00d2)))) (q (q (ReplayFast.packedGroup 6 0x51e37d805e82272f840a640398e8e00e2033c3a900cd0426223810882035be415940f7828e094a072c25b029d01262628048816f0efc3404047879a011a037c5b92822059c0b692a71215017e05b858d18925bf4072805f1cbe02dc048806f01ee2d0c67c81a12c6a31ea037c0b70b0e4cc413b82af000e2d0c63d83af177a29542da405fadfa017c05b85b70409017eb7e80e5004e017cb7e8205016d017e0ee85ab02ce57942fb85f9088e01bc02f40e59cbe039207bc587016d039605b8587016e1cfc6a08c2322d231ec07288bf1685039605b916918f6033402a8cf8816f02dc0fd91330afe039205bc23501ee02dc07dc5b103ba012e1e6804a81ef03640bd85b5016e156458b963501f62cd407b40b78b62040407d85b50496044c05b83bf078e4312080d643056102de89980e5016e04042ce96fd01f502de2ca91332dfa03ec13c82350122044c2da8213016e0a6406c85590e720922109c3670222077403d85f7053215647538705049104f609e82352b1d075e166884903ad072e06d828d03cd043e0a083bd02bd012e1768983024e1d948b5804b049a0dd40e685570aa202d443b40eb878e0aec0b291c10e4622fc3c0872f042603ac0ee85b1056a072c9c0810e857706bc109827081a7136426a80d2856f1b1c27687170ba10ad608e81c884a7094c538413b8276075c18b881c850b04a40d78d6a84cb04a472f8d6a84c716742aa426197c2025211ed635184a283c4f68d370d8202ec67d42058b0e00f204ac095004e08f204ac2050b0e0252102ce5f0b0e08143a7873504c2247c3e88e1a84c3084cb378b1109022cca11ec5b10b0e0774bb18e5f040b164459141bd85b63272033d2bb040a23e40334011802206f20b7c5650ac605ba11cc74b123e42a49099118829b447c049410f8326065c0a6810e8407096c97f413d8e46059499c410591aa210416486710cd2115c22d9649235a48948eb40c18e9e244c49092dd2a1d00fe06085870b1a315c72f8c54807b09ec09e8c81007a30a4172800901da04145e18007075e5cdc5a4403d827a3514101803d1a6618cc01f42038c5e34cc01fc0ed0406230c1fb803f0b22331a101c105178603b409e8c810546001c1d7873f16925aec6148203044234ea101c0ed020a2f0c6a082a3000e0ebc5a482c90f42351209ed6c5020b09945a48105075204f41518006827b04f4076826516920bfc0828263198e1a8c3a091911226246442887d704064cc4614420386be4e1c1ee81f9058608e209ec26516925994082c0ed0e820a1412e86650cd604146a093c1122a244c46a88c51a8a11341b68ffb2de634ea082c6d719020a14130866505c609945a480ed0e8229dc53d8d4506da543c489891910a21f5ca13830703f204140548cc7056a04f41ef80cf047a04cc166884b108e20a46f68202856b320414282651692351407686652a1e244c1b682e3089a19bc12b83b92ef65bc43a8942e850b32041328b4901da0a144298915278235046a29427220e07e415b8cc6850b3204076828503f20aec6a093c1056a244a15dc1f90f3e09945a480ed0576471c2de8c2907721b24169977b2072085cb7880bd0c0633fc35f8661198e351413f87512b6d0aee43282b590a2509c6a24285990209945a480ed0e820ad42de88d3228a246443793c11a82464414286a30d1e331c97184f50a290a16076826516921d048c886a3198e02a46a282850c990ad646a826516920ee400482670576350415a8d3b0c060af215ac0ed0d2e483c8ee82b4857b03b49e0890d0d2e09945a482670e82095c35b9583089e024467f8661198e02a432682c31af6132c6eb42bb81da0414bbd823f01525bc467f8cc70c061afc330426585fe09dc13280df0476009c0364265ac6a0bfc13242b78152041215ac6bb19fd08ee1218006829f112c0a78020801f003c11d424b801e092a016c00f00590ace007923c82d3003c0b4416b801e05aa158c00f08410abe00782f08547003c6a6429f801e26f214ec00f0a210a6e007870c8533003c2494297801e365a147c00f0aed02ce00780b2851b003c36d428b801e187a143c00f1a05041e00781068507003c6bf4281801e373a13fc00f0ab909ee007908284f3003cbd34275801e4caa139c00f20bd09c600787e884df003c9f5426d801e4a3a135c00f2519095e007929684a3003c91a424f801e48a2122c00f1495090e00787ba846b003c1284233801e2b82118c00f14e508ae0078a6e8447003c56e421f801e311210ec00f17f508660078c26842b003c6384211801e2eca107c00f1ae108360078b66840f003c6764201801e34620fec00f194d07ee0078d5a83df003c69341ed801e2a3a0f5c00f1515079e0078b9283cb003c50141e3801e27fa0d9c00f1a8506960078c7e8337003c69c417b801e2f8a0bcc00f1865058e0078bcc82c3003c6aa415f801e358a0aac00f183105460078c528283003c6454139801e35f209bc00f189d04a60078d888247003c6684121801e344208dc00f195504660078d808227003c6254101801e345207fc00f1a3903f60078cf081f7003c6c340f9801e2daa07bc00f194503ce0078cfc81db003c6a340e5801e34fa06fc00f076d03760078b7e81b7003c5f540d7801e2f0206ac00f15ed034e0078cb88193003c60540c3801e2e92060c00f18c1) (q (ReplayFast.packedGroup 6 0x1aec34b83bd2052151412e96f30755015639f91332dfa161c01e9193121a43f4b18808b00aa016c1de808f23ba58d4029c0531795023eb7e8055005242b48998587007a187445f96a9003201ca02dc0910176016a045d1332dfa161c01e86b90d2e022a02ad1332dfa161c01e86b90d2e0154045c73f2326245448688d521fa58c46079635079a31941de8545233209749078cf680ab161c02a91332dfa00f404880bb00121cfc02dc6972eae46646104045ac020112023c0a912d6171a022c005263100fe97d960d08820fbc62d4037807e5bf401b9411051500deb7e80370b92041a01fc0370b925bf40478028806f5bf414596fd02be03ecb7e815f0236036c01b8153065e397c0768223015e04642878128806f0f34254815e8067114422980f28037006c01996fd01f900ce0198e5f0a2900ceb7e96f90037006c075801b2c6a00dc01980d31cbe0efc2c38c00806700cc2ca80370e7e006c0659179003600dcbab9635180100ce01b873f0641006e05c81dd00b60f3407a85952ec2049c02580af012259040e680b5003600fc06f808b030200cc751403f8eca0b141148225132601148c0871d057500360ee83cd024e073405a964100961d94bb0800700da011c16a82c5001a264a00dc05b006e02bc2c380b91cbe016c01f8037142228346618cc10036024465640f5819602e472f803f006e1e5407a8cad0f9a476c48f87d1250632fa07ac05b079a02e40ee803f006e05f4b1b40cb8b0e00da05cc03f077a03d401b803f017208e40658b9a81eb016c1d0827081a7032c62440b98172032e2c68036817300fc01b80cb199645fc48f874b01722e6a065c0af00b502e602d83a1197a0244065405b817200fc01b80f5017200fc5b7803700b6302205cc795017208ec01b8e5f0b0e077a05cc03f006e0ebc05c80730e7e45a205cc03f01720f042828036817300dc01f8d770342301405d8bfe806f1e5401b80b9052d030eaab80d3218100de0b381230f2a58d4061803681930f3416240c38192030c52a803e81930e840b38270817302e4b1a80c882cf02e40649635007e16c40ee820714aa012c06140b98f2a0cbc14b80eb0f2a0cbc14b88bf017257ccb5480c282171614061410184921242069c0d3050d03762c88585053500861578299004102c612190c481433fcc6e093c2812b17647a740638b1600fa02ec7350e76079a02cc45308fd00cea5280b0801b1594006401984ee01b4b1a805d04ee01b404a8019077e1474142401984ee0b240008213256e00b4036805d02ca47040859027014200b41dc8033026e037449d801880671ae4019827700da05948e082df005a0b240008213256e3f547478e930d36044c39f944b12260904031810101262dcc3a780592ae5040635c9587059224643eb83e501a2243487e944b086a244c3e081330202272411e85832ab104063a7942e814302545c081ff02fd017613b82c90002084c95b806d078e00b4848403b8b92046c04c81e303ca087435c824f027e27b2002c03b000a0f4c1dc83c7079a017439f882b2eae2fe202ecb1f17fa1cfca0683671951012605e86d5098214f4024403b800a0f4c11a83c700ba02641dc83cd043a1a6c1648757007618bc00082ab054a4c34071863503f901761e3811a800b0f4c1dc800500ba42b41e681010002084c15481f502ce132c05080f90446057c0a8802f09b2188c07f80fd03a2199ca5589f48143132c0fa80a102ea3d7c0b48270835f11cc156876282eb1ae4ba3828082d31ae43db859523be248c48f89271082235488d87d700e90286265809b09aa136405080b90b861eda0b3c16902ce04920b4c3830515059e35c869b0dbe54344724101800a0f34164812480bb0174164805d000a0f4c1dc8167079a0544936886711aa05a407e8c6b01fe16dc08041698b925794b37803d010b088c119816901fe097c34d877908ae3ac443888e70109059e02e85c9000a0ee40b381af0d72097c34d8174835f1ae412f9441079a08620b3c6b904be1a6c2d581670af2113c9ca405d835e001402e412580e60176134820c800b0f4c1dc805d024a1ae40024125879a0b24092405d87060f4c104805d079a2c2a02ec3d304120ee4151800105420a941e6873f2e6e16342c3822d05be0b9461a803d03f207dc02e42098d720ee4002c005035e515448f87d1041106be1e68072827b0ef4415405b85c61d041de805a805b04f41b68079035e00b209ec02d04e6397c2c68388812b1b5c09e405f812a017a15bc2b700bd01de03b805e84c3098402f40eb81d6017a0dec1bd00bd0ba6216805e8213042402f42a38dae0a8a11fc23f00bd0b9e704805e85bb311c02f42db9792017a16cc67700bd06ae0d5805e850f1b5c14341cf839e017a0bbc17700bd05ce0b9805e844f089c02f4017802e017a16bcce700bd0b5690e805e85a747ac02f40138026017a13fc27f00bd0b46236805e859f5e1c02f42cdab46017a163d6a100bd0b16bbd805e85835d8c02f42bfad62017a15ec66300bd0aee2ba805e856b513402f405180a2017a159d28b00bd0ac681c805e846b1b5c11a42af8ca2017a14cc64f00bd09e6378805e84b71bbc02f42538dce017a126c6e300bd092e364805e84931aac02f42138dae19520fdc2d300bd05ee27a805e82db139c02f414f89de017a0a6c4f300bd) (ReplayFast.packedGroup 6 0x3124019809503860162029c005062a38dc1bc8e3b00a60b5cb1d40598bb22afa029c005062a38dc07b8e3b05ba01b2019d6fd04860f240a494db0065007eb7e80450002044402b8243189202b40e2801f07060f14b548379005a3f5477f80f100a6554a00fc5b92dfa090c0008045003e04b462481351ddd007eb7e8243003e043462485d904e201042378a3d1fc50116b7e81850475007e765806c80035bf402b82430002007c0da8f9b008a3d5a00fd6fd0002090c00f8f5700ae3e6c022cc490bb617647de81431f7d00deb7e823a803f015c0df81c100ca5bf40e08243189216e40938549006a357400f80368003016c02c96fd048606fc02b8f2b03820114093811d07b20f5c00096811e810166b7e824300ae3e6c02c96fd0486016c0818057032606d40dc8f1c80b75bf402b824300b606ec0da8f9b1f660f6400096fd0486015c7cd8c490bb617647de8fbf03d20f5c7d6405badfa02b408180570486312402d806300ca27d456a800280cb14ec0e240638206015c0c9405badfa040c02b824303823e6c0c980599892176c7de8ad51625015eb7e81ad03b2090c002913300ae016c78c852b00b23d3a02dd6fd048607640d4805b1eae14ac7df823b031a010202dd6fd000a090c0ec81a300b6020c62480f1047606340318065119251ec40292230a562b6477440659f2a04ac09a406383b20106020827080b73d742958fe300b3159c084827080af5bf402ac18b0475014e911881115b20572023c267075e0a52022d6fd04863d1201fc0df210900ce24680328077001416d403983ba0b3a01bc57f001100d601683791fee1764852403396a6006a017c00501d50066025824e800b00bc00c8005046a00040b780d8805f00bc6244029843a295409b401980325bf40148005117e01541454019adfa00d472f82570052001445f826700320b0c02a8033043a06940f396310eae0b8428687471242247c479875910b6038c52086cf042e5dac15c97790386085411a859d1db100ce00c805500520a3402a802914aa00cc05b81368067295402a802900320944165802f07b604dc35c8032806b00a400288bf00320b2c01796fd00aa057c0a0817902c61ae4128835f016e00ce04680c48053001445f826700320b0c01796fd00aa0f345358495005242b40af8141021e05840b18ead01861d548bf82e3007e24841ce81ee8053077472f800504ce0b0c1e68a6b117e015401483d900660ef40d282150b3a16c411a9010806700a41ea83d92dfa397c12b81dd000a099c16183cd092a22fc00c80550546046c01b80db023200f471984190e8e0b8c28681f924ea21344108751025100a60ee83cd065e0b2c0178127046a3ecc10d90028033015400282c3008a0ebc0198019124258c40178029049e05e48bf8e5f043e086405d88a902a900a6b7e8005075e03ec01440339d1600da00cc005075e5bf401480fb117a011402a8019010205fc134820e8033011402a8005075e0b0c7458037049e006c0178ccd07fa43dc99e8a170db207e41498097003207746244019808a015400283af1d1600dc1278275003600bc6248e5f003216cc09b96311246223402c807b03350066019847f111643f4b18862501160862002c235005e001406c8c48800b015401a801907060ef40368039000a58c41a68136800b0ef40178055000a07ac0f6813f013500164918005077a3ab435c802f00aa397c01d812508e60414bc64039877a088407d803880770ef40178055045608c409f80a4807300bc02a81eb03da026c03281608033015401796fd003201b40a080fb007500660229635078e46bc90280b505be00643a3809b00e6397cb188757077e13a4052403580aa5bf407c80350236011402d4035adfa00bc02a815f1cbe00f407c82c90ab20e0c03680372cde021405982ed02524a9c39c9097023100be02a96fd0b9242b40298383005e00d403680f9051604a4bb98739212e088408c403580aa014c1c1802f006e5bf401f857f007900be02a91330afe00bc34a8086805f014c1de85c922660154023826b0c4a247c491802f00c615fc13b911b1242214446a88910d720644161803503220b2c11583af0196035c171803900ae4ac2031c57f01e500be1de85c904d6189449387d7123e446c49188d51082018c03a802f0489018e2bf80a4808f44cc02983bd2dfa17248568047000a02f47a281af04dd011e02391330b9209c2029c0d500a603d401f806281eb015406a857f0349014eb7e805501aa046c2e490ad013201b407a88e521fa58c410e83a1015e014a07ac69b05921ae48d697970322132c00d846b04290356b7e85c9215a01540b2804526760f1c8d79205117e1cbc00c80f900e60efc2bf80a518b604bc061402f8afe08ac118802f0149034e13394690831032e33884570b7a035a023c277017a5bf4b3790ad008d02e6145828f08ae0a7205ac1e7117e481400c80d4811716740aa405b8032481202ac587046a1cfc8c9890d21fa023cb18808b008a01548998007075e016c34385bf00e5023eb7e91330409022e89996fd040a44cc02a873f0116464c48690fd2c62161c0478687027a3092047c0550e7e464c48690fd2c6244cc04588bf240a01cc11a80188117161c02dd6352326243487e891511aa1e7c34b805b015e038c8d484b718f9016e8c9891511aa))) (q (ReplayFast.packedGroup 6 0x51c1e19101058618f41f288931eb100a6005803301ae007c0ee800f01220f3401482108067003c52a801f0366003c0ee8091079a0804014d661048d007e002800f00161724016802f053600c402d801f00521d5c8bb8921123e216c88d9333148200cc0fe926d016e096409680cf046e075a019c005001e00c402d802922ee248442d8a41042e231417095dd0c5e208c163806a805300a4007401f801e00a400282e1001e1d5c2ce829d006201dc0358603259645fa009c00501a204ea005c01f0066012c00980a500165bd400f80330096004c052800b02ca0122027cce3010d002e007829b034a0ef4475886711a64954493800b22fe066a005d3bd010e18bc3508aa10015012e019801f02a603ec024d2ed053500ce002801f001e00cc038804b009202140bd802f01f60a7403080750b3a22a44908927118a1f5c02781fd043a1ce41b3930b2b9a1564317824b00820b0c1f181d11b85013e00788a9123e446c360926d04be3ac4350817e80970ee400f931901f600c200fc0fb0b0e1cfc01e802f0c3a01c406e8047003e006c3a7966f2e7a1b0487d4049800a07740a785b3009217d2023c00500bd008601e8c7d168a068467d40158e6a0d44883400b8016008c02385e10bde012a005c005002a09e412d80230e86002c0ab82ef0536013c01082031b850086002850d02ae0bbc16f800f064604340ee85f5008616542c2841b0376006c0358e3f0041013e0028023001e09e412d85e10bde09546fb859d00920a72005c00504f2005402783a5053601d402382550015011e002802304b607746e1400b800a0e940188023049a17840298085000a096c129848b2ebe011c22f818f0015014e3a1800f0c5e0fdc2a5941d2dae4904460829d21fa22a2027c0670b5e0116042829a802b005401a401f98fa2d146168c24802b161c00280450c5e164400d80150e7a096c12980232ebe230c1fb91f7003e0e9463c805f034203345f84047800a011a022c0050b22006c39e869d04b6161c022804790ea0402022c00500460bb413c825b014e24dc022837501ca00842fa83ab0b2a513c0d586c10d7a33da022ca31031e1f5200fc00504b6094c0ab848b08be013a00ac00504f2094c023400f801e014c00a801f2d520112007c06f002a003c03f8081010b161400d4081806a0014624817b013e342a03fc5c90122000203dc0af024101d6092809880e716342bf829a80e3001403882bd003501c64359133002722fc1d7801301ba25748998005002622fc06e807102d60ebc105805105d2099c0de802080e301c489988bf00261644013829f0b0a06cc0d283bd19c5004e0028013003501c60029133117e0ebc038801b01ba2574105805105cd01c6002801280cb170c000406383ba02f40004061adfa02e202dd6fd03950166b7e8264807b5bf401e4057adfa0182018d6fd00610026b7e800880ab5bf40f84053adfa0a2a022d6fd0a390106b7e827e806b5bf413d4033adfa095a011d6fd0485007eb7e8150802b5bf4094400fadfa03b2001c32705da1f541a4835680035bf412180010006003c00a801b04e211f423d93cf21b637848754015adfa000428d8243001e3b6c0018097000a00540a6801f260e010496080ab0292429c948901107ae02c46b3813105b1007eb7e8001001e090c62490ef1aa65bf40078001048614ac02a8f96802b31245ac90eb03b2175c02090ee80230de4019400fadfa003c6249133007a165c2c180fe801f44cc624858d04d9000eb7e800104863124001800f002a404477a8b591aa63e6c07097090a36066400f82ff2d5215bc0088f6104d2060c9cf8188803f5bf462480010486354c5ac80e12e1202a4022806d02ca007a00ad6fd0002090c62481d9006a3c4c2e585cd002a3c42007d6fd0002090c624800f03b6069c0ce80232632014c01a8f051dde172c2e6856d1e223c3cb84851b024e002201ad6fd0069014eb7e824300a5008eb7e800f0002090c01180539e2600d60c6823a8047003c0ce92992dfa06740d380010486049c35383791dfe008c848818d007a481430e400fadfa00041218c4916b2262c6a94003801e000a00ad4db1e1d000eb7e81d10002090c6248b591aa6111c0018ad528ca028c3ae8edb1f8214fc29a83f5024e150400a8dc9006700b4853400fadfa31241218001001e08ec0c38002801f5bf408881d10002090c624823b001e007eb7e8001038e07241218c4916b2354c0c98d2b01520f1c141808905fe03a2007c18f0007173c7894001adfa16e400185370ab20004088801f0486003c7318595189216340ea96fd0afe00f411580f303661d3c2aa873912424c2c462811722021dbc3b5880927c20dbc0388f9080075bf4007801f0002015c1218c4913ea333c2b788f700060bfc4028ad5006a488c0c99635037201b4757809504ee157c2ec8f10801f5bf400f805704863d842dc96fd0002015c1218c490ade14ac17f858d0afe403cb3f81b3001e3fda00fd6fd006631242bf96fd00ae000400f8053021a090c62485b90b1a010475981b280a75bf41218c49008a3bd402c818500a63f247fb80f100fe00b4197897b100a488c408815902b60e0c2c0806d04ee027202cd6fd048600140cb8d5f037606e4158806c808b5bf4019401fadfa007c019c18f0475007eb7e8243008a015c0cb8053003e) (q (ReplayFast.packedGroup 6 0x42c06b400780020014005800f005200bc0ee85b10032003400380510582006c008829b044e0022008c0050002002c01481dd0b620b04042400d8002077400580290055002e0028001001600d42d881dd05820052005c003000200142d881dd0b22006c0bd82c10bea002c2b180930092017c05481148013003c0d9804f0335001e0008565000e002400280012c6a16c40064009800a000c000800900221cfc04980070026006c72f86a3220e243487e8017029e096c0138003000a00043a7804900be22fc9de801f003a155200fc003170a17045d6401d800616743609029170d005e0008003000a002404980110026006c883890d228a43f472f800703c217d42ca8035009215547c1805f005e08fc5c240138006000400280090126004439f81e102f617d42ca913304925d7c00380350e9e030402488c500be4b8c22f807d1ede0b32008c0010022397c01440118002000c002800903c20b4400d8e5f0b0a035a004c001000e078408f40078002397c002800100220784003800900165aa416880448023000400281e1000e0024008807100be1a94899800b2d5217dc07382d1003616540a785890042273463c4011a2665aa402b4009800600bc03c40078aca0002001c0050002001c004800302f60ba2004c0011cbe00540148005000e000c16a40078012000472f800705fe0042003c007238a004c00085870051004e0008029008e004c00ac5910035004e0028001007a001c00193bd0756092c88f89190fae243487e8913118a0bfc0bd80410586004c1e180bf18fa46a488083e50b2a580a009c001223e245442086a50e820b8c369825f02a609f40ee82f4802300bc06f400985fe00bc0364007800a03ac00380050002005c00a801105fe00b41bc800304960ba406f907d210200c40ee8e5f1fe200242c4801b00265a2c15a4017802a070c00282ff06f200b400a81bb002e03ac01140178002001c7e68f3703ba070400e8ff0802b005c00f81b700220bfc0168379004a00548b9802f0046001c7e68ff11f4e5b4484040258002077400b8195078e008e002801100060bfc17480de803f000472f801105fe00b41bc8003004a07740e385f9005245cc00f90a11fa23cf47fa8f7d010604cc0778e070b0e384200fc001000a001c0ee80231e3e3f3c7e28f5b1fa6031c2518133086a007a011c007000a00cc01b8f791efe031c25180231bb100de0008007010607740778037014215b4708403781de020c6ec87f3102212ea019c00103ba3cec79f8f251e2e547c21a8007000a04cc0e9859105210096002800700220bfc01683790006059417480df007e3cdc84390810946031c3bf8023886a444200bc0050002005c0ee80eb000a004417f837900060ba406f8042802f0014003801700220bfc01683790006008c012819f0362059417482a701be3fc484081f31f4e034410d4025800a000400881dd039217d40a2856302ed008e0128001000a00b41bc81dd02ca07342fa85f90a7e05142b182fb02e600d406f868d004500969bd8000804700b41bc907c803f4b640e94017800a005c000401d879e04b47d3401583ba0002008c005000205ec00d8e5f005e0372001c0010006016400180110eae1d5400a8137015e04e200ac02f0002001400887570006397c00e858700420eac612822f0191004600080031cbe0044017804d0b0e31f2008c0010006397c00e82ff005206cc100859d2c2a248400a80010b6258d400840158002397c0d981fd05c60ef43cb839c8007000472f801d0c5e1cec00a800f121223f487e802f000600c41de80328007003c3a791b10d82000c14e4015800200141b6862f05fe023c3a78909002a23fc47e801b0fa243f40bd82612a1e4b8c32f8683236207ec1dc80d2803b024400e8005000216dc00f8038803b0004002801d003609248fb85ad039e516a00ec001000a1a8c04885b70c5e007403b91a5121a43f401785890012449c034401d80020014012807700a9001e2e480008007003c36086bd00f5000601180010b6e00dc017801d0006312400080730b06001c01d83af168a31f48ee8d771a6d00ee002823f00d900de0018037189100766248003003a012c01bc58300790076624801d0b2a0004001803b00a5007600280370e9e00040018c49003a197c351879900362484169816d118a18bc3b9855913ea063415f401d800a00dc0008003189200740c682bf00a5007600e800300021cd48c8890d21fa4cdc1dc85c305110076624800306ba00743178001000a0b4c029c58f0035007639a83531b2a23fc32f943c8007000404880650006012c624800f00221664017829a80070004029804b0b86016c0028c490b860adc001810d0ace354a001c1270eca0cbc2e182ff0096003c624814b0b3206ccbb9801d2582000a02dc0052d520a6c16d808480a7312402580010b86024400296a900c60a6c15985810035012e2db800080930014014800b022624348a290fd01d60124131804b170a566c6bb8b71015e2eb2025c0050052002c3a781dd029e16cc048802d0bea15640b84049800a03ac014800b022624348a28b872b3606845b98091175100a600280eb003e002c01481e703fa0174019c1a5010a00141b6800f0e9e07940f181a5049205ec1258091042a1b042ce84570aaa36544918921124e18bc44888c50fae) (ReplayFast.packedGroup 0 0x8e5f0006001400081dd0b62002c01482c1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39328 : (runProg 6 (evenMask 217) (s39328,get4 s39328 0) p39328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h46 h64 h78 h79 h87 h96 h106 h107 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39328 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z7455,(R u1 Z4 1)⟩,⟨Z885,Z4414,Z885,Z885⟩,⟨(R Z1760 u106 106),Z5446,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6210,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z182 1),Z3644,(R Z7691 u30 30),(R u1 Z182 1)⟩,⟨Z1105,(R Z4652 u114 114),Z1105,Z1105⟩,⟨Z1951,Z5565,Z1951,Z1951⟩,⟨(R u117 Z2743 117),Z6502,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z436,Z3860,Z436,Z436⟩,⟨Z1290,Z5095,Z1290,Z1290⟩,⟨Z2078,(R Z5735 u124 124),Z2078,Z2078⟩,⟨Z2911,(R Z6846 u30 30),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z681 78),Z4285,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5326,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u46 Z2350 46),Z5868,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7127 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3477,Z7513,(R u65 Z27 65)⟩,⟨(R Z943 u23 23),Z4498,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1814,Z5483,Z1814,Z1814⟩,⟨Z2639,Z6306,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z262 78),Z3727,Z7720,(R u78 Z262 78)⟩,⟨(R u87 Z1157 87),(R Z4678 u114 114),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1985,(R Z5581 u124 124),Z1985,Z1985⟩,⟨(R u53 Z2760 53),(R Z6562 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3883,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1334,Z5127,Z1334,Z1334⟩,⟨(R u42 Z2140 42),Z5818,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2937 121),(R Z6931 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4308,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1499,Z5359,Z1499,Z1499⟩,⟨(R (R Z2424 u15 15) u43 43),Z5998,(R (R Z2424 u15 15) u43 43),(R (R Z2424 u15 15) u43 43)⟩,⟨Z3237,(R Z7226 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3531,(R Z7577 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z4538,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z5499,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2678,Z6370,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z335 4),Z3775,(R Z7786 u64 64),(R u4 Z335 4)⟩,⟨(R u87 Z1181 87),(R Z4700 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2025,Z5682,Z2025,Z2025⟩,⟨(R u53 Z2820 53),Z6634,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4157,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1363,(R Z5166 u114 114),Z1363,Z1363⟩,⟨(R u107 Z2225 107),Z5834,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u57 Z2953 57),(R Z6991 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z750 79),Z4353,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1566,Z5395,Z1566,Z1566⟩,⟨(R u107 Z2444 107),(R Z6062 u30 30),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7291 u64 64),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3589,(R Z7649 u30 30),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),Z4632,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1905 117),Z5530,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2722 53),(R Z6454 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3809,(R Z7822 u64 64),(R u68 Z373 68)⟩,⟨(R u57 Z1239 57),Z4731,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2056,(R Z5699 u124 124),Z2056,Z2056⟩,⟨(R Z2885 u64 64),Z6719,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4180 u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1398,Z5186,Z1398,Z1398⟩,⟨(R Z2267 u43 43),(R Z5851 u124 124),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u121 (R u107 Z3039 107) 121),(R Z7081 u64 64),(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4392,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5412 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2486,Z6138,Z2486,Z2486⟩,⟨Z3355,(R Z7387 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3427,(R Z7473 u64 64),(R u1 Z13 1)⟩,⟨Z895,Z4420,Z895,Z895⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5451 u124 124),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6232 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3651,(R (R Z7696 u30 30) u64 64),(R u65 Z202 65)⟩,⟨Z1116,(R Z4664 u124 124),Z1116,Z1116⟩,⟨Z1966,(R Z5569 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6515,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3866,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1313 u30 30),Z5100,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2082,(R (R Z5740 u114 114) u124 124),Z2082,Z2082⟩,⟨(R u57 Z2920 57),Z6860,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4289 u114 114),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1464,Z5333,Z1464,Z1464⟩,⟨(R u46 Z2356 46),(R Z5872 u124 124),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3199,(R (R Z7136 u30 30) u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R Z7522 u30 30),(R u65 Z33 65)⟩,⟨(R u87 Z954 87),(R Z4504 u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1827 4),Z5487,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,Z6322,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z274 78),Z3737,(R Z7736 u30 30),(R u78 Z274 78)⟩,⟨(R u87 Z1163 87),(R (R Z4683 u114 114) u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2000,(R Z5585 u124 124),Z2000,Z2000⟩,⟨(R u117 Z2781 117),Z6574,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z546,(R Z3950 u114 114),Z546,Z546⟩,⟨Z1338,Z5133,Z1338,Z1338⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5822,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u121 Z2941 121),Z6943,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4316,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u78 Z1534 78),Z5365,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2430,Z6018,Z2430,Z2430⟩,⟨Z3260,Z7242,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3548,(R (R Z7596 u30 30) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),Z4546,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R Z5503 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2684,(R Z6398 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z345 4),Z3782,Z7797,(R u4 Z345 4)⟩,⟨(R u32 Z1197 32),Z4714,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2029,(R Z5687 u114 114),Z2029,Z2029⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6654,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4162,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1373,Z5171,Z1373,Z1373⟩,⟨(R u107 Z2234 107),(R Z5838 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z2979 121),(R Z7021 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4359 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u87 Z1594 87),Z5399,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2454,Z6082,Z2454,Z2454⟩,⟨Z3321,(R Z7306 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3595,(R Z7659 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),Z4636,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),(R Z5536 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2728 53),Z6470,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z384,Z3828,(R Z7836 u64 64),Z384⟩,⟨(R u57 Z1253 57),Z5076,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2060,Z5703,Z2060,Z2060⟩,⟨Z2897,(R Z6747 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z631 78),Z4188,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1405 32),(R Z5191 u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2295,(R Z5856 u114 114),Z2295,Z2295⟩,⟨Z3072,Z7087,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z823 1),(R Z4400 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5416 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2490,Z6162,Z2490,Z2490⟩,⟨Z3373,(R Z7410 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R Z7487 u64 64),(R u1 Z17 1)⟩,⟨(R Z914 u114 114),Z4483,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1788,Z5457,Z1788,Z1788⟩,⟨Z2581,Z6250,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z218 65),Z3684,(R Z7704 u64 64),(R u65 Z218 65)⟩,⟨Z1122,Z4668,Z1122,Z1122⟩,⟨(R Z1974 u110 110),(R Z5573 u114 114),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2752 117),(R Z6530 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,⟨Z1320,Z5107,Z1320,Z1320⟩,⟨(R u57 Z2102 57),Z5745,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),(R Z6877 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4296,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1472 u30 30),(R Z5337 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u46 (R u42 Z2365 42) 46),Z5966,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R Z3208 u110 110),(R Z7157 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3500,Z7541,(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,Z4510,Z967,Z967⟩,⟨(R u4 Z1834 4),(R Z5491 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2667,Z6342,Z2667,Z2667⟩⟩,⟨⟨(R Z303 u15 15),Z3749,(R (R Z7753 u30 30) u64 64),(R Z303 u15 15)⟩,⟨(R u87 Z1169 87),(R Z4688 u114 114),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2007,(R Z5657 u114 114),Z2007,Z2007⟩,⟨(R u117 Z2788 117),(R Z6600 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4128,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1346,Z5137,Z1346,Z1346⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5826 u114 114),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u121 Z2945 121),Z6976,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4328,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1544,(R Z5370 u124 124),Z1544,Z1544⟩,⟨(R u107 (R u79 Z2434 79) 107),Z6030,(R u107 (R u79 Z2434 79) 107),(R u107 (R u79 Z2434 79) 107)⟩,⟨Z3293,(R (R Z7256 u30 30) u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3566,(R Z7633 u30 30),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),Z4552,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R Z5507 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2699,Z6418,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z352 4),Z3787,Z7805,(R u4 Z352 4)⟩,⟨(R u87 Z1211 87),Z4719,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2033,Z5691,Z2033,Z2033⟩,⟨(R u117 Z2846 117),(R Z6670 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z595,Z4172,Z595,Z595⟩,⟨Z1388,Z5177,Z1388,Z1388⟩,⟨(R u107 Z2238 107),Z5843,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u57 Z3001 57),(R Z7035 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z758,Z4365,Z758,Z758⟩,⟨(R u79 Z1598 79),(R Z5403 u114 114),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2459,(R Z6100 u64 64),Z2459,Z2459⟩,⟨Z3331,Z7350,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3615,(R Z7672 u64 64),(R u68 Z170 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4642,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1925,Z5540,Z1925,Z1925⟩,⟨(R u53 Z2735 53),(R Z6490 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3833,(R Z7852 u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5083,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2065,Z5707,Z2065,Z2065⟩,⟨Z2903,Z6781,Z2903,Z2903⟩⟩,⟨⟨(R u79 Z637 79),Z4260,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1418,Z5316,Z1418,Z1418⟩,⟨Z2308,(R (R Z5860 u114 114) u124 124),Z2308,Z2308⟩,⟨(R Z3078 u64 64),(R Z7117 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4406,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5423,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2500,Z6174,Z2500,Z2500⟩,⟨Z3382,(R Z7434 u30 30),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,Z7504,(R u65 Z23 65)⟩,⟨(R Z938 u23 23),(R Z4491 u114 114),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u107 Z1799 107),Z5462,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2622,Z6286,Z2622,Z2622⟩⟩,⟨⟨(R Z249 u14 14),Z3691,(R Z7711 u64 64),(R Z249 u14 14)⟩,⟨Z1126,Z4672,Z1126,Z1126⟩,⟨Z1978,Z5577,Z1978,Z1978⟩,⟨(R u53 Z2756 53),(R Z6538 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z3879,(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1328,Z5111,Z1328,Z1328⟩,⟨(R u121 Z2126 121),(R Z5750 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),(R Z6900 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4302 u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1495,Z5355,Z1495,Z1495⟩,⟨Z2404,Z5982,Z2404,Z2404⟩,⟨(R Z3232 u64 64),(R Z7172 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3521,(R Z7565 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z4528,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R Z5495 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2673,Z6354,Z2673,Z2673⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3754,(R (R Z7767 u30 30) u64 64),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1177 87),(R Z4692 u114 114),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2012,Z5661,Z2012,Z2012⟩,⟨(R u53 Z2808 53),Z6618,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4136,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1352,(R Z5145 u124 124),Z1352,Z1352⟩,⟨(R u107 Z2221 107),Z5830,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z6985,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4346 u114 114),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1553,(R Z5391 u114 114),Z1553,Z1553⟩,⟨(R u107 (R u79 Z2440 79) 107),Z6046,(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7277 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3574,Z7641,(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),Z4624,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1887 53),(R Z5526 u114 114),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6442,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3801,(R Z7811 u64 64),(R u68 Z366 68)⟩,⟨Z1221,(R Z4726 u124 124),Z1221,Z1221⟩,⟨Z2044,(R (R Z5695 u114 114) u124 124),Z2044,Z2044⟩,⟨Z2878,(R Z6705 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4176,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1392,(R Z5181 u114 114),Z1392,Z1392⟩,⟨Z2242,(R Z5847 u124 124),Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z7053,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4374,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u32 Z1614 32),(R Z5407 u114 114),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u46 Z2467 46),Z6118,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3341,(R (R Z7361 u30 30) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3619,(R Z7686 u64 64),(R u68 Z174 68)⟩,⟨Z1088,Z4646,Z1088,Z1088⟩,⟨Z1937,Z5561,Z1937,Z1937⟩,⟨(R u117 Z2739 117),(R Z6494 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3841,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5087,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2072,Z5728,Z2072,Z2072⟩,⟨Z2907,Z6823,Z2907,Z2907⟩⟩,⟨⟨(R u79 Z641 79),Z4281,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5322,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2345 u110 110),Z5864,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7122,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z864,(R Z4410 u124 124),Z864,Z864⟩,⟨(R u42 Z1720 42),(R Z5428 u124 124),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2504 u110 110),Z6190,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3390,(R Z7444 u30 30),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R Z7460 u64 64),(R u1 Z5 1)⟩,⟨Z887,Z4415,Z887,Z887⟩,⟨(R Z1761 u114 114),(R Z5448 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6214,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3645,(R Z7692 u30 30),(R u1 Z186 1)⟩,⟨Z1110,Z4656,Z1110,Z1110⟩,⟨Z1954,(R Z5566 u114 114),Z1954,Z1954⟩,⟨(R u117 Z2744 117),Z6510,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,Z3861,Z440,Z440⟩,⟨Z1302,(R Z5096 u114 114),Z1302,Z1302⟩,⟨Z2079,Z5736,Z2079,Z2079⟩,⟨(R u57 Z2914 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4286,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,Z5328,Z1447,Z1447⟩,⟨(R u46 Z2351 46),(R Z5869 u124 124),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3158,(R Z7128 u30 30),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3481,Z7514,(R u65 Z30 65)⟩,⟨(R u87 Z944 87),Z4499,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1818,Z5484,Z1818,Z1818⟩,⟨Z2649,(R Z6310 u30 30),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z263 78),Z3729,(R Z7722 u64 64),(R u78 Z263 78)⟩,⟨(R u87 Z1158 87),(R Z4680 u114 114),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1986,Z5582,Z1986,Z1986⟩,⟨(R u53 Z2761 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),Z3884,(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1335,Z5130,Z1335,Z1335⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5819,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u121 Z2938 121),Z6934,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4310,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1531,(R Z5360 u124 124),Z1531,Z1531⟩,⟨(R Z2425 u15 15),Z6002,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3247,Z7227,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3533,(R Z7578 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),Z4540,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z5500 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2679,Z6378,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z339 4),Z3776,(R Z7790 u64 64),(R u4 Z339 4)⟩,⟨Z1182,Z4704,Z1182,Z1182⟩,⟨Z2026,(R Z5684 u124 124),Z2026,Z2026⟩,⟨(R u117 Z2833 117),Z6642,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4158,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1364,Z5168,Z1364,Z1364⟩,⟨(R u107 Z2228 107),(R Z5835 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7000 u30 30) u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u79 Z751 79),Z4354,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u87 Z1590 87),Z5396,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u107 (R u79 Z2445 79) 107),Z6070,(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,⟨Z3317,(R Z7292 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3591,(R Z7650 u30 30),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),Z4633,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),Z5531,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2723 53),Z6458,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3823,(R Z7826 u64 64),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z4732,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2057,Z5700,Z2057,Z2057⟩,⟨Z2890,Z6725,Z2890,Z2890⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4182,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1399 32),(R Z5187 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u107 Z2273 107),Z5852,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u121 Z3040 121),Z7083,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4394,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5413,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2487,Z6142,Z2487,Z2487⟩,⟨Z3357,(R Z7391 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3428,Z7476,(R u1 Z14 1)⟩,⟨Z901,Z4472,Z901,Z901⟩,⟨Z1765,Z5452,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6234,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3671,Z7697,(R u65 Z206 65)⟩,⟨Z1118,Z4665,Z1118,Z1118⟩,⟨(R Z1971 u110 110),Z5570,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2749 117),Z6525,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3868,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1316,Z5101,Z1316,Z1316⟩,⟨Z2083,(R Z5741 u114 114),Z2083,Z2083⟩,⟨(R u57 Z2922 57),(R Z6862 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4290 u114 114),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1469 u30 30),(R Z5334 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u46 (R u42 Z2359 42) 46),Z5954,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R Z3205 u110 110),(R Z7144 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z7523 u30 30),(R u65 Z34 65)⟩,⟨(R u87 Z956 87),Z4506,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1828 4),(R Z5488 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2663,Z6326,Z2663,Z2663⟩⟩,⟨⟨Z277,Z3738,(R (R Z7740 u30 30) u64 64),Z277⟩,⟨(R u87 Z1164 87),(R (R Z4684 u114 114) u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2001,Z5586,Z2001,Z2001⟩,⟨(R u117 Z2782 117),Z6594,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3954,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1339,Z5134,Z1339,Z1339⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5823 u114 114),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u121 Z2942 121),(R Z6945 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4322,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1535,Z5366,Z1535,Z1535⟩,⟨(R u79 Z2431 79),Z6022,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3261,Z7246,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3550,(R Z7604 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),Z4547,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z5504,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2689,(R Z6400 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z346 4),Z3783,Z7801,(R u4 Z346 4)⟩,⟨(R u32 Z1202 32),Z4716,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2030,Z5688,Z2030,Z2030⟩,⟨(R u117 Z2843 117),Z6662,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4164,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1375,(R Z5172 u114 114),Z1375,Z1375⟩,⟨(R u107 Z2235 107),(R Z5839 u114 114),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),Z7024,(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4360 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u79 Z1595 79),(R Z5400 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u46 Z2455 46),Z6090,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3323,(R Z7342 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3596,Z7662,(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),(R Z4638 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z5537,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),Z6474,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z387,Z3829,(R Z7841 u64 64),Z387⟩,⟨(R u57 Z1254 57),Z5080,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2061,Z5704,Z2061,Z2061⟩,⟨Z2899,(R Z6763 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z633 78),Z4254,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1406 32),Z5192,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u46 Z2297 46),(R (R Z5857 u114 114) u124 124),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R Z3073 u64 64),Z7096,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z833,Z4402,Z833,Z833⟩,⟨(R u65 Z1689 65),Z5417,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2497,(R Z6166 u64 64),Z2497,Z2497⟩,⟨Z3375,(R Z7424 u30 30),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3445,(R Z7488 u64 64),(R u1 Z18 1)⟩,⟨(R Z915 u114 114),Z4484,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1789 u43 43),(R Z5458 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2582,(R Z6254 u30 30),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z219 65),Z3686,Z7707,(R u65 Z219 65)⟩,⟨Z1123,Z4669,Z1123,Z1123⟩,⟨(R Z1975 u110 110),(R (R Z5574 u114 114) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2753,(R Z6531 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z514 u15 15),Z3876,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1325,Z5108,Z1325,Z1325⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5747 u124 124),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2930 121),(R Z6882 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4298,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1473,Z5338,Z1473,Z1473⟩,⟨(R u46 (R Z2372 u14 14) 46),Z5970,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R Z3209 u110 110),(R Z7162 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3501,(R Z7551 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z4511,Z970,Z970⟩,⟨(R u4 Z1836 4),Z5492,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2668,(R Z6345 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3750,(R Z7757 u30 30),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1172 87),(R Z4689 u114 114),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2008,Z5658,Z2008,Z2008⟩,⟨(R u117 Z2789 117),Z6602,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4130,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1347,Z5140,Z1347,Z1347⟩,⟨(R u107 Z2217 107),(R Z5827 u114 114),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2946,Z6979,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z743 79),Z4338,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u78 Z1545 78),Z5371,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u79 Z2436 79),Z6034,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3298,(R Z7264 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3568,Z7635,(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),Z4621,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z5508,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6422,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3789,Z7806,(R u4 Z353 4)⟩,⟨(R u87 Z1212 87),Z4720,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2034,Z5692,Z2034,Z2034⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6682,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z599,Z4173,Z599,Z599⟩,⟨Z1389,(R Z5178 u114 114),Z1389,Z1389⟩,⟨(R u107 Z2239 107),(R Z5844 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u57 Z3003 57),(R Z7036 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4366,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5404 u114 114),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2461,Z6106,Z2461,Z2461⟩,⟨Z3333,Z7351,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3616,Z7675,(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),Z4643,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1928,Z5541,Z1928,Z1928⟩,⟨(R u53 Z2736 53),(R Z6491 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3835,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5084,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2068,Z5725,Z2068,Z2068⟩,⟨Z2904,Z6787,Z2904,Z2904⟩⟩,⟨⟨(R u79 Z638 79),Z4266,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1422,Z5319,Z1422,Z1422⟩,⟨Z2321,(R (R Z5861 u114 114) u124 124),Z2321,Z2321⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7118 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4407,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5424,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u110 110),Z6178,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3384,Z7438,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,Z7510,(R u65 Z24 65)⟩,⟨(R Z940 u23 23),(R Z4492 u114 114),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u107 Z1802 107),Z5463,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2623,Z6294,Z2623,Z2623⟩⟩,⟨⟨(R Z250 u14 14),Z3692,Z7712,(R Z250 u14 14)⟩,⟨Z1127,(R Z4674 u114 114),Z1127,Z1127⟩,⟨Z1979,(R Z5578 u124 124),Z1979,Z1979⟩,⟨(R u53 Z2757 53),(R Z6542 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3880,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1329,(R Z5112 u124 124),Z1329,Z1329⟩,⟨(R u121 Z2128 121),(R Z5751 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z6914,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4303 u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1496,Z5356,Z1496,Z1496⟩,⟨Z2409,Z5986,Z2409,Z2409⟩,⟨(R Z3233 u64 64),(R Z7201 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3527,(R Z7566 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z4530 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R (R Z5496 u114 114) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2674,Z6358,Z2674,Z2674⟩⟩,⟨⟨(R u79 Z322 79),Z3756,(R (R Z7768 u30 30) u64 64),(R u79 Z322 79)⟩,⟨(R u87 Z1178 87),Z4694,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2013,Z5662,Z2013,Z2013⟩,⟨(R u53 Z2809 53),Z6622,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4142,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1358,Z5146,Z1358,Z1358⟩,⟨(R u107 Z2222 107),Z5831,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z2950 57),Z6986,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4347 u114 114),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1554 32),Z5392,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2441,Z6050,Z2441,Z2441⟩,⟨(R (R Z3313 u96 96) u124 124),Z7280,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3575,(R Z7642 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R Z4626 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),Z5527,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2717 u124 124),(R Z6446 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3803,(R Z7816 u64 64),(R u68 Z367 68)⟩,⟨Z1224,(R Z4728 u124 124),Z1224,Z1224⟩,⟨Z2052,(R Z5696 u114 114),Z2052,Z2052⟩,⟨(R Z2880 u64 64),(R Z6708 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4177 u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1393,(R Z5182 u114 114),Z1393,Z1393⟩,⟨(R u42 Z2254 42),Z5848,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z3036 121),Z7057,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4376,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u32 Z1623 32),Z5408,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u46 Z2469 46),Z6122,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3351,(R Z7369 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z175,Z3620,(R Z7687 u64 64),Z175⟩,⟨(R Z1098 u30 30),Z4647,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u46 Z1939 46),Z5562,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2740 117),(R Z6495 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5088,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2073,(R Z5729 u124 124),Z2073,Z2073⟩,⟨Z2908,(R Z6828 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z644,Z4282,Z644,Z644⟩,⟨(R (R Z1443 u96 96) u124 124),Z5323,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2346 u110 110),Z5865,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7123,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z875,(R Z4411 u124 124),Z875,Z875⟩,⟨(R u42 Z1726 42),Z5429,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2505,(R Z6194 u30 30),Z2505,Z2505⟩,⟨Z3412,(R Z7448 u30 30),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R Z7467 u64 64),(R u1 Z9 1)⟩,⟨Z888,Z4416,Z888,Z888⟩,⟨(R (R Z1762 u106 106) u114 114),Z5449,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6226,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z187 1),Z3647,(R Z7694 u30 30),(R u1 Z187 1)⟩,⟨Z1113,Z4660,Z1113,Z1113⟩,⟨Z1957,Z5567,Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z6513,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u42 Z450 42),Z3862,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1310 u30 30),Z5098,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2080,Z5737,Z2080,Z2080⟩,⟨(R u57 Z2918 57),(R Z6855 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4287,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1458,Z5329,Z1458,Z1458⟩,⟨(R u46 (R u42 Z2353 42) 46),(R Z5870 u124 124),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7129 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7520,(R u65 Z31 65)⟩,⟨(R u87 Z948 87),(R Z4502 u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1822 4),(R Z5485 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,Z6314,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z268 78),Z3732,(R Z7726 u64 64),(R u78 Z268 78)⟩,⟨(R u87 Z1160 87),(R (R Z4681 u114 114) u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1995,Z5583,Z1995,Z1995⟩,⟨(R u53 Z2762 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u107 Z535 107),Z3885,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1336,Z5131,Z1336,Z1336⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5820 u124 124),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u121 Z2939 121),Z6935,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4312,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u78 Z1532 78),Z5361,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u107 Z2428 107),Z6006,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3258,(R Z7237 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3534,Z7586,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4542 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z5501,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2680,Z6382,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z340 4),Z3778,(R Z7795 u64 64),(R u4 Z340 4)⟩,⟨(R u32 Z1193 32),Z4706,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2027,Z5685,Z2027,Z2027⟩,⟨(R u117 Z2834 117),Z6646,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4159,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1366,(R Z5169 u124 124),Z1366,Z1366⟩,⟨(R u107 Z2230 107),(R Z5836 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z2955 57),(R Z7008 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z752 79),Z4355,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u79 Z1591 79),(R Z5397 u114 114),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u107 (R u79 Z2446 79) 107),Z6074,(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,⟨Z3318,Z7296,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3593,(R (R Z7651 u30 30) u64 64),(R u68 Z164 68)⟩,⟨(R Z1044 u23 23),Z4634,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u117 Z1909 117),Z5534,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),Z6462,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3826,(R Z7831 u64 64),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),Z5073,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,Z5701,Z2058,Z2058⟩,⟨Z2893,(R Z6730 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4184,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1400 32),Z5189,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u107 Z2275 107),(R (R Z5854 u114 114) u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u121 (R u107 Z3041 107) 121),Z7084,(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨Z811,Z4396,Z811,Z811⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5414,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2488,Z6146,Z2488,Z2488⟩,⟨Z3359,(R Z7397 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,(R Z7478 u64 64),(R u1 Z15 1)⟩,⟨Z911,Z4481,Z911,Z911⟩,⟨Z1771,Z5453,Z1771,Z1771⟩,⟨Z2575,Z6238,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z208 65),Z3675,Z7699,(R u65 Z208 65)⟩,⟨Z1119,Z4666,Z1119,Z1119⟩,⟨(R Z1972 u110 110),Z5571,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2750 117),Z6526,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3873,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1317,Z5103,Z1317,Z1317⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5742 u114 114),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2927 57),(R Z6868 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4291 u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1470 u30 30),Z5335,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u46 (R u42 Z2360 42) 46),Z5958,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨Z3206,Z7149,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R (R Z7530 u30 30) u64 64),Z35⟩,⟨Z958,Z4508,Z958,Z958⟩,⟨(R u4 Z1831 4),Z5489,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,Z6330,Z2665,Z2665⟩⟩,⟨⟨Z281,Z3739,(R Z7743 u30 30),Z281⟩,⟨(R u87 Z1165 87),(R Z4686 u114 114),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2004,Z5655,Z2004,Z2004⟩,⟨(R u117 Z2783 117),(R Z6597 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3963 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1340,(R Z5135 u124 124),Z1340,Z1340⟩,⟨(R u42 Z2151 42),(R Z5824 u114 114),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2943 121),(R Z6958 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4324,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u78 Z1536 78),Z5368,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u107 Z2432 107),(R Z6026 u64 64),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3263,(R Z7247 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3563,(R Z7617 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),Z4548,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1865,Z5505,Z1865,Z1865⟩,⟨Z2690,Z6402,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z347 4),Z3784,(R Z7802 u64 64),(R u4 Z347 4)⟩,⟨(R Z1205 u23 23),Z4717,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2031,Z5689,Z2031,Z2031⟩,⟨(R u117 Z2844 117),Z6666,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4166 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1381,(R Z5175 u124 124),Z1381,Z1381⟩,⟨(R u107 Z2236 107),(R (R Z5840 u114 114) u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,(R Z7026 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z756 79),Z4362,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5401,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u46 Z2456 46),Z6094,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3325,(R Z7343 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3613,(R Z7666 u64 64),(R u68 Z168 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4640 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1917 117),Z5538,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),Z6486,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3830,(R Z7842 u64 64),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5081,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2062,(R Z5705 u124 124),Z2062,Z2062⟩,⟨Z2901,Z6767,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z634 78),Z4256,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1407 32),Z5313,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u46 Z2299 46),(R Z5858 u114 114),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3074 u64 64),Z7107,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4404,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z5419,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,(R Z6168 u64 64),Z2498,Z2498⟩,⟨Z3376,Z7428,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R Z7500 u64 64),(R u65 Z21 65)⟩,⟨(R Z916 u114 114),Z4488,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1790 u43 43),Z5460,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2585,Z6262,Z2585,Z2585⟩⟩,⟨⟨Z225,Z3689,Z7709,Z225⟩,⟨Z1124,Z4670,Z1124,Z1124⟩,⟨(R Z1976 u110 110),(R Z5575 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2754 53),(R Z6532 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z3877,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1326,(R Z5109 u114 114),Z1326,Z1326⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5748,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2931 121),(R Z6883 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4300,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1475,Z5339,Z1475,Z1475⟩,⟨Z2401,Z5974,Z2401,Z2401⟩,⟨Z3211,(R Z7166 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3505,(R Z7556 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z4512,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z5493,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2671,(R Z6346 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3752,(R (R Z7758 u30 30) u64 64),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 Z1175 87),(R Z4690 u114 114),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2010,Z5659,Z2010,Z2010⟩,⟨Z2806,Z6606,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z560 4),Z4132,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1348,Z5141,Z1348,Z1348⟩,⟨(R u107 Z2219 107),Z5828,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z2947 57),(R Z6981 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4340,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u78 Z1546 78),Z5372,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u79 Z2437 79),Z6038,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3304,(R Z7271 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3570,Z7637,(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),Z4622,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1883 53),Z5524,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6426,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3799,(R Z7807 u64 64),(R u68 Z361 68)⟩,⟨(R u87 Z1215 87),(R Z4722 u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2038,(R Z5693 u114 114),Z2038,Z2038⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6686 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z618,Z4174,Z618,Z618⟩,⟨Z1390,(R Z5179 u114 114),Z1390,Z1390⟩,⟨(R u107 Z2240 107),Z5845,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u57 Z3010 57),Z7042,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4367,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1611 32),(R (R Z5405 u114 114) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2463,Z6110,Z2463,Z2463⟩,⟨Z3337,(R Z7352 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3617,(R Z7677 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),Z4644,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1935 46),Z5559,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2737 117),(R Z6492 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3837,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R Z5085 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2070,(R Z5726 u114 114),Z2070,Z2070⟩,⟨Z2905,(R Z6792 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u79 Z639 79),Z4270,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1423,Z5320,Z1423,Z1423⟩,⟨(R Z2342 u110 110),(R Z5862 u114 114),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7119,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4408,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R Z5425 u114 114),Z1706,Z1706⟩,⟨(R Z2502 u110 110),Z6182,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3385,Z7441,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R Z7511 u64 64),(R u65 Z25 65)⟩,⟨Z941,Z4494,Z941,Z941⟩,⟨(R u107 Z1805 107),Z5481,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2634,Z6298,Z2634,Z2634⟩⟩,⟨⟨(R Z253 u14 14),Z3696,Z7715,(R Z253 u14 14)⟩,⟨Z1128,(R Z4675 u114 114),Z1128,Z1128⟩,⟨Z1982,Z5579,Z1982,Z1982⟩,⟨(R u53 Z2758 53),(R Z6546 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),Z3881,(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1330,Z5113,Z1330,Z1330⟩,⟨(R u46 (R u42 Z2137 42) 46),Z5752,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u121 Z2935 121),(R Z6916 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4304 u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1497,(R Z5357 u114 114),Z1497,Z1497⟩,⟨Z2415,(R Z5990 u30 30),Z2415,Z2415⟩,⟨(R Z3234 u64 64),(R Z7217 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3528,Z7567,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4534,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R Z5497 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2675,(R Z6362 u30 30),Z2675,Z2675⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3757,(R Z7775 u64 64),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u87 Z1179 87),Z4695,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2021,Z5680,Z2021,Z2021⟩,⟨(R u53 Z2817 53),(R Z6626 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4144,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1359,Z5147,Z1359,Z1359⟩,⟨(R u107 Z2223 107),(R Z5832 u124 124),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z2951 57),Z6989,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4350,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1557 32),Z5393,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u79 Z2442 79),Z6054,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R Z3314 u96 96),(R Z7282 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3581,(R Z7643 u30 30),(R u68 Z160 68)⟩,⟨Z1023,(R Z4628 u114 114),Z1023,Z1023⟩,⟨(R u117 Z1900 117),Z5528,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6450,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3806,(R Z7817 u64 64),(R u68 Z371 68)⟩,⟨(R Z1234 u96 96),Z4729,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2053,(R Z5697 u114 114),Z2053,Z2053⟩,⟨(R Z2881 u64 64),(R Z6710 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4178 u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1394,Z5183,Z1394,Z1394⟩,⟨(R u42 Z2256 42),Z5849,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R Z7067 u64 64),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4380,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5409 u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2472,Z6126,Z2472,Z2472⟩,⟨Z3352,(R Z7376 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3633,(R Z7688 u30 30),(R u1 Z176 1)⟩,⟨(R Z1100 u30 30),Z4648,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u46 Z1942 46),(R Z5563 u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2741 117),Z6497,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3858,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5090,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2076,Z5730,Z2076,Z2076⟩,⟨Z2909,Z6831,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z679 78),Z4283,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1444 u124 124),(R Z5324 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2347,(R Z5866 u124 124),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7125,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z879,(R Z4412 u124 124),Z879,Z879⟩,⟨(R u42 Z1729 42),Z5430,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2506 u110 110),Z6202,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3413,(R Z7450 u30 30),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3425,Z7471,(R u1 Z12 1)⟩,⟨Z892,Z4418,Z892,Z892⟩,⟨(R (R Z1763 u106 106) u114 114),Z5450,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6230 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z193 1),Z3649,(R Z7695 u30 30),(R u1 Z193 1)⟩,⟨Z1114,(R Z4662 u124 124),Z1114,Z1114⟩,⟨Z1963,Z5568,Z1963,Z1963⟩,⟨(R u117 Z2747 117),Z6514,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u42 Z456 42),Z3864,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1311 u30 30),(R Z5099 u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2081,(R Z5738 u114 114),Z2081,Z2081⟩,⟨(R u57 Z2919 57),Z6858,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4288,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1461,Z5332,Z1461,Z1461⟩,⟨(R u46 (R u42 Z2354 42) 46),Z5871,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨Z3197,(R Z7132 u30 30),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R Z7521 u64 64),(R u65 Z32 65)⟩,⟨Z952,(R Z4503 u124 124),Z952,Z952⟩,⟨(R u4 Z1825 4),Z5486,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,Z6318,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z269 78),Z3735,(R Z7731 u64 64),(R u78 Z269 78)⟩,⟨(R u87 Z1161 87),(R (R Z4682 u114 114) u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1998,(R Z5584 u124 124),Z1998,Z1998⟩,⟨(R u53 Z2763 53),Z6570,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u107 (R u79 Z538 79) 107),Z3886,(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1337,(R Z5132 u114 114),Z1337,Z1337⟩,⟨(R u42 Z2145 42),Z5821,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2940 121),Z6940,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4314,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1533,Z5362,Z1533,Z1533⟩,⟨Z2429,Z6010,Z2429,Z2429⟩,⟨Z3259,(R Z7238 u30 30),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3547,(R Z7588 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4544 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z5502,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2681,Z6394,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z341 4),Z3780,(R Z7796 u64 64),(R u4 Z341 4)⟩,⟨(R u32 Z1196 32),Z4708,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2028,Z5686,Z2028,Z2028⟩,⟨(R u117 Z2835 117),(R Z6650 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4160,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1369,Z5170,Z1369,Z1369⟩,⟨(R u107 Z2233 107),Z5837,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7015 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4358 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5398,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u79 Z2447 79),Z6078,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3319,(R Z7297 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3594,Z7654,(R u68 Z165 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4635,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1911 117),Z5535,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2726 53),Z6466,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3827,(R Z7832 u64 64),(R u68 Z379 68)⟩,⟨(R u57 Z1250 57),Z5074,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2059,(R Z5702 u124 124),Z2059,Z2059⟩,⟨Z2896,Z6745,Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4186,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1401 32),(R Z5190 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5855 u114 114),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3061,(R Z7085 u30 30),Z3061,Z3061⟩⟩,⟨⟨(R u1 Z814 1),(R Z4398 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5415 u124 124),Z1659,Z1659⟩,⟨Z2489,Z6150,Z2489,Z2489⟩,⟨Z3372,Z7408,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R Z7482 u64 64),(R u1 Z16 1)⟩,⟨(R Z913 u114 114),Z4482,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1787 u43 43),Z5456,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2576,Z6246,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z212 65),Z3682,Z7700,(R u65 Z212 65)⟩,⟨Z1121,Z4667,Z1121,Z1121⟩,⟨Z1973,(R Z5572 u114 114),Z1973,Z1973⟩,⟨(R u117 Z2751 117),(R Z6529 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3874,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1319,Z5104,Z1319,Z1319⟩,⟨(R u57 Z2100 57),Z5743,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2928 57),(R Z6873 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4294,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1471 u30 30),Z5336,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u46 Z2362 46),Z5962,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3207 u110 110),(R Z7151 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3498,(R Z7538 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z961 87),Z4509,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1833 4),Z5490,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,Z6338,Z2666,Z2666⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3741,(R (R Z7747 u30 30) u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1167 87),(R Z4687 u114 114),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2005,Z5656,Z2005,Z2005⟩,⟨(R u117 Z2787 117),(R Z6598 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4126,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1341,Z5136,Z1341,Z1341⟩,⟨(R u46 (R u42 Z2153 42) 46),(R (R Z5825 u114 114) u124 124),(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,⟨(R u121 Z2944 121),(R Z6970 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z741 79),Z4326,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u78 Z1543 78),Z5369,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u107 Z2433 107),(R Z6028 u64 64),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3292,(R Z7248 u30 30),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3564,(R Z7622 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z4550,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R Z5506 u124 124),Z1871,Z1871⟩,⟨Z2698,(R Z6410 u30 30),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z351 4),Z3786,Z7803,(R u4 Z351 4)⟩,⟨(R u87 Z1209 87),Z4718,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2032,(R Z5690 u124 124),Z2032,Z2032⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6669 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4168 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1384,Z5176,Z1384,Z1384⟩,⟨(R u107 Z2237 107),(R Z5842 u114 114),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u57 Z3000 57),(R Z7030 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z757 79),Z4364,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u87 Z1597 87),Z5402,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u46 Z2458 46),(R Z6098 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3327,Z7347,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3614,Z7670,(R u68 Z169 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4641,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1924,(R Z5539 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2732 53),(R Z6489 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3832,(R Z7847 u64 64),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5082 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2064,(R Z5706 u124 124),Z2064,Z2064⟩,⟨Z2902,(R Z6778 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z635 78),Z4258,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1412 32),Z5315,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u46 Z2304 46),(R Z5859 u114 114),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3075 u64 64),(R Z7108 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4405,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z5420,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2499,Z6170,Z2499,Z2499⟩,⟨Z3380,(R Z7433 u64 64),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,Z7501,(R u65 Z22 65)⟩,⟨Z917,(R Z4490 u114 114),Z917,Z917⟩,⟨(R u107 Z1796 107),(R Z5461 u124 124),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2613,Z6274,Z2613,Z2613⟩⟩,⟨⟨Z228,Z3690,Z7710,Z228⟩,⟨Z1125,Z4671,Z1125,Z1125⟩,⟨Z1977,(R Z5576 u114 114),Z1977,Z1977⟩,⟨(R u53 Z2755 53),(R Z6534 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z3878,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1327,Z5110,Z1327,Z1327⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5749,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2932 121),Z6890,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4301 u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1476,Z5352,Z1476,Z1476⟩,⟨Z2403,Z5978,Z2403,Z2403⟩,⟨Z3230,(R Z7171 u64 64),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3506,(R Z7560 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z4524,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R Z5494 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2672,Z6350,Z2672,Z2672⟩⟩,⟨⟨(R u79 Z316 79),Z3753,(R (R Z7762 u30 30) u64 64),(R u79 Z316 79)⟩,⟨(R u87 Z1176 87),(R Z4691 u114 114),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2011,(R Z5660 u124 124),Z2011,Z2011⟩,⟨(R u53 Z2807 53),Z6610,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4134,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1349,Z5144,Z1349,Z1349⟩,⟨(R u107 Z2220 107),(R Z5829 u124 124),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z2948 57),(R Z6982 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4345 u114 114),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1548 u96 96),Z5390,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u107 Z2438 107),Z6042,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R Z3311 u124 124),Z7275,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3572,Z7638,(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),Z4623,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),Z5525,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2715 u114 114),Z6430,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u68 Z365 68),Z3800,Z7809,(R u68 Z365 68)⟩,⟨(R u87 Z1218 87),(R Z4724 u124 124),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2040,(R Z5694 u114 114),Z2040,Z2040⟩,⟨Z2859,Z6702,Z2859,Z2859⟩⟩,⟨⟨Z619,Z4175,Z619,Z619⟩,⟨Z1391,(R (R Z5180 u114 114) u124 124),Z1391,Z1391⟩,⟨(R u107 Z2241 107),Z5846,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u57 Z3012 57),(R Z7052 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4368,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1612 32),(R Z5406 u114 114),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u46 Z2465 46),Z6114,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3339,(R Z7353 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3618,(R Z7681 u64 64),(R u68 Z173 68)⟩,⟨Z1076,Z4645,Z1076,Z1076⟩,⟨Z1936,(R Z5560 u114 114),Z1936,Z1936⟩,⟨(R u117 Z2738 117),(R Z6493 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3839,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5086,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,Z5727,Z2071,Z2071⟩,⟨Z2906,Z6798,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z640 79),Z4272,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1441 u96 96),(R Z5321 u114 114),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2344 u110 110),(R Z5863 u124 124),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7120,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z859,(R Z4409 u124 124),Z859,Z859⟩,⟨Z1712,Z5427,Z1712,Z1712⟩,⟨(R Z2503 u110 110),Z6186,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3386,(R Z7443 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3475,(R Z7512 u30 30),(R u65 Z26 65)⟩,⟨(R Z942 u23 23),Z4496,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u107 Z1808 107),(R Z5482 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2635,Z6302,Z2635,Z2635⟩⟩,⟨⟨(R Z254 u14 14),Z3725,(R Z7717 u64 64),(R Z254 u14 14)⟩,⟨(R u87 Z1156 87),(R Z4676 u114 114),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1984,Z5580,Z1984,Z1984⟩,⟨(R u53 Z2759 53),(R Z6550 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u107 Z529 107),Z3882,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1331,Z5114,Z1331,Z1331⟩,⟨(R u42 Z2138 42),(R Z5817 u114 114),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2936 121),Z6921,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4306,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1498,Z5358,Z1498,Z1498⟩,⟨(R (R Z2423 u15 15) u43 43),Z5994,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨(R Z3235 u64 64),Z7220,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3530,Z7576,Z88⟩,⟨(R u4 Z984 4),Z4536,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R Z5498 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2677,Z6366,Z2677,Z2677⟩⟩,⟨⟨Z334,Z3763,(R Z7781 u64 64),Z334⟩,⟨(R u87 Z1180 87),(R Z4698 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2024,(R Z5681 u114 114),Z2024,Z2024⟩,⟨(R u53 Z2818 53),Z6630,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4148,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1361,Z5165,Z1361,Z1361⟩,⟨(R u107 Z2224 107),Z5833,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6990,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4352,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1560 32),(R Z5394 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u79 Z2443 79),Z6058,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7286 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3585,(R Z7647 u30 30),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),Z4630,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),(R Z5529 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),Z6451,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3808,Z7821,(R u68 Z372 68)⟩,⟨Z1235,Z4730,Z1235,Z1235⟩,⟨Z2055,Z5698,Z2055,Z2055⟩,⟨(R Z2883 u64 64),Z6716,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4179 u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1395 32),(R Z5184 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u42 Z2258 42),(R Z5850 u124 124),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z3038 121),(R Z7072 u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4390,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5411,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2485,(R Z6130 u30 30),Z2485,Z2485⟩,⟨Z3353,(R Z7382 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3635,(R Z7689 u30 30),(R u1 Z180 1)⟩,⟨(R Z1101 u30 30),(R Z4650 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1947,Z5564,Z1947,Z1947⟩,⟨(R u117 Z2742 117),Z6498,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3859,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5094,Z1288,Z1288⟩,⟨Z2077,Z5731,Z2077,Z2077⟩,⟨Z2910,(R Z6838 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z680 78),Z4284,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5325,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u46 (R u42 Z2349 42) 46),(R Z5867 u124 124),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7126,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z882,Z4413,Z882,Z882⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3415,(R (R Z7452 u30 30) u64 64),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39328 ok39328)
