import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s36185 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3162391) (lf 10335535130) (lf 548869)) (node (lf 8412526037914533249156) (lf 1035930177802911802) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 131955086458956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709823844560) (lf 855760901323079692) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 13624254603) (lf 3227975) (lf 7231979450987862016036) (lf 13624254603)) (node (lf 34637904994319) (lf 15301640199) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082885) (lf 1022418279878557708) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608659625) (lf 7010591488410552565774) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3556941843) (lf 3359091) (lf 7674701321951836094524) (lf 3556941843)) (node (lf 103916265447589) (lf 16107044908) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353737) (lf 1044959918857977888) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 7231952420594004721684) (lf 16175194343) (lf 16175194343))) (node (node (lf 6241624097) (lf 810743599364210734) (lf 6241624097) (lf 6241624097)) (node (lf 8389107771) (lf 927843783054671926) (lf 8389107771) (lf 8389107771)) (node (lf 66526426865689) (lf 6124985642184786214924) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147447) (lf 7969822184643240591382) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 3260709) (lf 828750298675085344) (lf 1335443)) (node (lf 2751782949) (lf 1117004865827602437) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 131955220676686) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280644) (lf 9396011020) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1171471) (lf 3375445) (lf 96768163708966) (lf 1171471)) (node (lf 105015105904783) (lf 16643981319) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 1022407285298987028) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 936826794127523854) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 118207768879251) (lf 3375485) (lf 127555966140476) (lf 118207768879251)) (node (lf 34638441930775) (lf 113261375242286) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 1022420481317765168) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 8560145015501272629268) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6375612439) (lf 1135002772669693998) (lf 6375612439) (lf 6375612439)) (node (lf 12819316910) (lf 15435874358) (lf 12819316910) (lf 12819316910)) (node (lf 1117015867454455960) (lf 82472767504396) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775456441) (lf 114359276273686) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1171591) (lf 3309873) (lf 7674737335355692335136) (lf 1171591)) (node (lf 15637749925) (lf 117656804573268) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 16912449620) (lf 15638012101) (lf 15638012101)) (node (lf 57731273252903) (lf 7305586271203111387150) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957263) (lf 3244383) (lf 8560118009296671146032) (lf 5435957263)) (node (lf 132503030849705) (lf 98961684070444) (lf 132503030849705) (lf 132503030849705)) (node (lf 1071971074416656582) (lf 1022407285433204758) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1958115) (lf 6789095454835348815892) (lf 1958115) (lf 1958115))) (node (node (lf 10805780631) (lf 95666571690028) (lf 7969930296323065118788) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 8855274923874838855732) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 102762974726246480931749908) (lf 13154148420) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023669) (lf 5903651740395191353366) (lf 2023669) (lf 2023669))) (node (node (lf 10551960982613844508686) (lf 1035926879268028468) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 103366442483872) (lf 1080966172667183162) (lf 103366442483872) (lf 103366442483872)) (node (lf 6241820749) (lf 7010483400919983849484) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347516) (lf 90170288537626) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1646727) (lf 3359035) (lf 7010510435711887654948) (lf 1646727)) (node (lf 837765199679471754) (lf 1026938369496236039) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1663115) (lf 126459138850916) (lf 1663115) (lf 1663115)) (node (lf 9076843046387410583718) (lf 6936696425724523053070) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027202705) (lf 3408231) (lf 7010609525898806263864) (lf 14027202705)) (node (lf 12148170899) (lf 1035940071326973996) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 1022425977399590938) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389500973) (lf 8117288049742616723476) (lf 8389500973) (lf 8389500973))) (node (node (lf 102264984453258) (lf 117653515894791) (lf 120959567364166) (lf 102264984453258)) (node (lf 105016045559963) (lf 12080283700) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804250415255) (lf 14764761180) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 8117288050842128351254) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013838499) (lf 123154228576310) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 138550948364346) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018385) (lf 7010555458514021908492) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 103364428267546) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3293463) (lf 7010501426313609642016) (lf 286739)) (node (lf 56628540203047) (lf 1116994971095728186) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497987) (lf 13825114190) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709555343520) (lf 7969876222341210996748) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 11476885643) (lf 3440973) (lf 8560145024297365651492) (lf 11476885643)) (node (lf 91277957880799342247591950) (lf 15435874309) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323589) (lf 1022435872064864268) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 7231970431693979353102) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5704687637) (lf 3506547) (lf 104466221613116) (lf 5704687637)) (node (lf 134702591025317) (lf 810743594062610478) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855378520966094717072) (lf 1022418281489170468) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911023) (lf 101165002326036) (lf 16040911023) (lf 16040911023))) (node (node (lf 6241624077) (lf 837765197128482862) (lf 6241624077) (lf 6241624077)) (node (lf 8389107757) (lf 1135009369000722486) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509769) (lf 7231790286609372577804) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 7969840199041750106134) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 106501) (lf 3391789) (lf 8117414157129253093408) (lf 106501)) (node (lf 3288670245) (lf 13691314252) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1135024762163740756) (lf 5436416069) (lf 5436416069)) (node (lf 134706081112293) (lf 6124985643284297842702) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 81605370723237347941498886) (lf 3490133) (lf 101166210285606) (lf 81605370723237347941498886)) (node (lf 8781505959783715651750) (lf 16912449543) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 43435743043599) (lf 1022420479438716948) (lf 43435743043599) (lf 43435743043599)) (node (lf 893003) (lf 990869989656068110) (lf 893003) (lf 893003))) (node (node (lf 117657878806662) (lf 3473789) (lf 7674737351848366751806) (lf 117657878806662)) (node (lf 93696104730989123407855654) (lf 123156980039726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369477) (lf 12348842040) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085498367919587536) (lf 8560172037099036901396) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812127759) (lf 98964972421172) (lf 1812127759) (lf 1812127759)) (node (lf 12819308721) (lf 7600977394952135344186) (lf 12819308721) (lf 12819308721)) (node (lf 14765670554) (lf 6936669403027247153164) (lf 14765670554) (lf 14765670554)) (node (lf 136905641107641) (lf 990874387702579222) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 204807) (lf 3473717) (lf 108862389141536) (lf 204807)) (node (lf 8560118009301034123428) (lf 125351037140999) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 131955757547606) (lf 1663051) (lf 1663051)) (node (lf 108203214755541699262988326) (lf 82472901722126) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288604689) (lf 3408225) (lf 103365904662576) (lf 3288604689)) (node (lf 16174686377) (lf 1116991671687872556) (lf 16174686377) (lf 16174686377)) (node (lf 1071971074416623758) (lf 1022425977131155478) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1859755) (lf 8117261028144852451348) (lf 1859755) (lf 1859755))) (node (node (lf 12416393365) (lf 3624239109) (lf 972885277960503364) (lf 12416393365)) (node (lf 16711622825) (lf 8486421107193269551156) (lf 16711622825) (lf 16711622825)) (node (lf 52232775720983) (lf 1022435875957178438) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 7969687076654419230742) (lf 2023651) (lf 2023651))) (node (node (lf 270361) (lf 1116991671687872519) (lf 270361) (lf 270361)) (node (lf 13356277955) (lf 117660227125306) (lf 13356277955) (lf 13356277955)) (node (lf 16980386013) (lf 7969714092754625363980) (lf 16980386013) (lf 16980386013)) (node (lf 14020088509751603462204) (lf 792718203121172506) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1646725) (lf 3506491) (lf 7969786163542802956324) (lf 1646725)) (node (lf 26941055082509) (lf 14362001415) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 138553766936676) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755045) (lf 8117288046444081840142) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812111379) (lf 3309929) (lf 7231979461982978293816) (lf 1812111379)) (node (lf 1482805) (lf 1135020364117164076) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 124804905287706) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177933) (lf 7010501419716539875348) (lf 16175177933) (lf 16175177933))) (node (node (lf 6241394715) (lf 125353251864620) (lf 118761215164496) (lf 6241394715)) (node (lf 105015911211163) (lf 8486511179185817124916) (lf 105015911211163) (lf 105015911211163)) (node (lf 972895731106496662) (lf 5460875833932270125068) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564533) (lf 6936714444521079078934) (lf 7852564533) (lf 7852564533))) (node (node (lf 1351717) (lf 442373) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 13690896460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332555800609) (lf 6936804511016068513804) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211529) (lf 7969849208440028119066) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 7010510433512864399392) (lf 1335429)) (node (lf 127005338443943) (lf 12483338298) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486173379) (lf 9150548944137946316878) (lf 127007486173379) (lf 127007486173379)) (node (lf 811075) (lf 107761535320076) (lf 811075) (lf 811075))) (node (node (lf 5167489035) (lf 3440975) (lf 114360215797796) (lf 5167489035)) (node (lf 97318524510375) (lf 16107044869) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 1022398488803180558) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388457) (lf 7674701296663068655630) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 810731505810817156) (lf 3408249) (lf 7969930291925018607676) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 98967723868206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 1044959919126413348) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 8117414150532183326740) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10478164998019837231116) (lf 95666572001326) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 16980091061) (lf 13825065014) (lf 16980091061) (lf 16980091061)) (node (lf 136903762043033) (lf 666609716973174796) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 855766398881218582) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1155205) (lf 3522861) (lf 7231979448788838760480) (lf 1155205)) (node (lf 7046832169) (lf 1008919575289135182) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 1035953265466703956) (lf 7047094345) (lf 7047094345)) (node (lf 128108474179749) (lf 666610816484802574) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 783705509597364358) (lf 3424599) (lf 846767995719483430) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 837765192095219756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 1022435872601735188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 811083) (lf 5903633724897170210836) (lf 811083) (lf 811083))) (node (node (lf 3825410071) (lf 95666571689989) (lf 114361960628286) (lf 3825410071)) (node (lf 31339772813353) (lf 136351119769646) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133264076869) (lf 1022425979681292348) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367650955440) (lf 8117504222524730900500) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6375563279) (lf 837768495797583924) (lf 6375563279) (lf 6375563279)) (node (lf 12685090977) (lf 112162668904506) (lf 12685090977) (lf 12685090977)) (node (lf 1810525) (lf 693631314737446924) (lf 1810525) (lf 1810525)) (node (lf 1121531563521802424) (lf 6789122479731647971354) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 335877) (lf 3408183) (lf 972865486751203360) (lf 335877)) (node (lf 3959808043) (lf 136348368306260) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 8486529217773582450784) (lf 13893214411) (lf 13893214411)) (node (lf 135805324288199) (lf 6936669404126758780942) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715087) (lf 3514795) (lf 104465416306736) (lf 10805715087)) (node (lf 3691421747) (lf 442412) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 10067140630) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194661) (lf 6125039689778361270292) (lf 7584194661) (lf 7584194661))) (node (node (lf 14564139161) (lf 102263507337260) (lf 120959433146436) (lf 14564139161)) (node (lf 34638710399003) (lf 8486430114392524308532) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151174) (lf 124808529166416) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 6125039690877872898070) (lf 1859763) (lf 1859763))) (node (node (lf 15100813457) (lf 12080685108) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 123157785346106) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001999) (lf 6936714439023520940044) (lf 53332690001999) (lf 53332690001999)) (node (lf 139104597409980) (lf 8117396139432208695322) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1384601) (lf 3178821) (lf 7010591500505180471332) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 15033491552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140365) (lf 138553901154406) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528037642341) (lf 6936714440123032567822) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161191059) (lf 3506539) (lf 104465953177656) (lf 14161191059)) (node (lf 33538661720085) (lf 14362001452) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353743) (lf 1022413883174158368) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135039063399366860) (lf 6494001592850987663380) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 4093861901) (lf 136347495268357) (lf 990910671586295896) (lf 4093861901)) (node (lf 846779546229620890) (lf 8855464075059188760628) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1108003719927611542) (lf 6493893502061884063756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 91269531746326) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528894341157) (lf 918836583665713157) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 9298167931624653324364) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 106389051217826615441096736) (lf 7010609501709550452748) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326217) (lf 8117450182627737239578) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 792721501656055840) (lf 1597575)) (node (lf 1035920284480454790) (lf 112159246417996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 9150611994532729618510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859779) (lf 114358605185036) (lf 1859779) (lf 1859779))) (node (node (lf 79174300680324) (lf 3244369) (lf 127554355527716) (lf 79174300680324)) (node (lf 97318524477583) (lf 1135043453861691397) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 15234875406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803241) (lf 104463134605326) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3691192343) (lf 3506553) (lf 118759872987196) (lf 3691192343)) (node (lf 9002857884217955877012) (lf 102266258800686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151123) (lf 1022425978204897318) (lf 5839151123) (lf 5839151123)) (node (lf 13577312604388730732592) (lf 7305766418486741418004) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 4228128795) (lf 1080959575597105159) (lf 4228128795) (lf 4228128795)) (node (lf 4228341815) (lf 14362001462) (lf 4228341815) (lf 4228341815)) (node (lf 1008925627905540248) (lf 5903633720499123699724) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466033208) (lf 8117459187627968741398) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 122887) (lf 3457327) (lf 104464342564896) (lf 122887)) (node (lf 12416524455) (lf 13825515598) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 1117019159478976596) (lf 14564270279) (lf 14564270279)) (node (lf 8707908163813707907236) (lf 6124994650483552600078) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1187857) (lf 3227993) (lf 855775194974240806) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 98959670804524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858267791) (lf 1044959918052671508) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958125) (lf 8117243013746342936596) (lf 1958125) (lf 1958125))) (node (node (lf 3825475609) (lf 131950455947269) (lf 120959030493246) (lf 3825475609)) (node (lf 66524279119913) (lf 1135006070465806388) (lf 66524279119913) (lf 66524279119913)) (node (lf 102762974726248130400632900) (lf 1044959920737026108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974931) (lf 8560280123490093989908) (lf 974931) (lf 974931))) (node (node (lf 6375858199) (lf 98961684070407) (lf 6375858199) (lf 6375858199)) (node (lf 104466222612656) (lf 9298086856935755857978) (lf 104466222612656) (lf 104466222612656)) (node (lf 68725987057741) (lf 6125039685380314759180) (lf 68725987057741) (lf 68725987057741)) (node (lf 1024123) (lf 8117288053041151606810) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1106053) (lf 3211577) (lf 120957017227296) (lf 1106053)) (node (lf 12550791339) (lf 1089620) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 131956428636256) (lf 13893198019) (lf 13893198019)) (node (lf 135805189808295) (lf 693632414249074702) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 3457381) (lf 114361021104176) (lf 11879456909)) (node (lf 3691405347) (lf 1116994970222805036) (lf 3691405347) (lf 3691405347)) (node (lf 62128917192781) (lf 1022408385213284378) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501029) (lf 7231844334202947633172) (lf 8389501029) (lf 8389501029))) (node (node (lf 3959644179) (lf 112159246352428) (lf 114362497499206) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 1008905279020630068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748167) (lf 124809066037336) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599349) (lf 7010483406417541988374) (lf 8389599349) (lf 8389599349))) (node (node (lf 2885984291) (lf 102263641554998) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 9298239979323086733370) (lf 55530505150531) (lf 55530505150531)) (node (lf 1576312652513853518) (lf 90169349013516) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3162371) (lf 7305757414586021543962) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006739467) (lf 3293509) (lf 7674692301558441803812) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 1117018060839911524) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827885064449117683724) (lf 1022398488668962828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807456308923179341512744) (lf 7010510423617259749390) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013756563) (lf 3441009) (lf 990893079400251448) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 15301640236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178579145) (lf 1022431475360464928) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 7010555462912068419604) (lf 7584210991) (lf 7584210991))) (node (node (lf 4093911061) (lf 360453) (lf 14764720220) (lf 4093911061)) (node (lf 4094124085) (lf 131953475846196) (lf 4094124085) (lf 4094124085)) (node (lf 66526963769431) (lf 78074720927756) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982748852) (lf 792716004097916950) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 125906229436579) (lf 1008908577555300357) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878649892996) (lf 9150611993433217990732) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890961617) (lf 846753702068322316) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195157) (lf 114359544709146) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 127553684439066) (lf 155655)) (node (lf 1026919682161262724) (lf 1080966172666970117) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 136353133035596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013430876934635680) (lf 8560145011103226118156) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 10403045515) (lf 3260743) (lf 7969849213937586257956) (lf 10403045515)) (node (lf 25841409253391) (lf 15301927012) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301387) (lf 1022420478901846028) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803303) (lf 828740403070435342) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5704425491) (lf 3391859) (lf 7969849227131725791292) (lf 5704425491)) (node (lf 103916265447573) (lf 1135043453861691436) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353681) (lf 15235022880) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194319) (lf 8117396136133673811988) (lf 16175194319) (lf 16175194319))) (node (node (lf 4093812749) (lf 810743599498428462) (lf 4093812749) (lf 4093812749)) (node (lf 4094074925) (lf 102260219002934) (lf 4094074925) (lf 4094074925)) (node (lf 103971162662587912732344344) (lf 6789068428839538032652) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798679) (lf 828744801116946454) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597587) (lf 3309861) (lf 101165807632416) (lf 1597587)) (node (lf 3288670247) (lf 1135019265344110668) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 136353267253326) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280612) (lf 127552744914956) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5301739535) (lf 3391829) (lf 6936804525309719674918) (lf 5301739535)) (node (lf 105015105872015) (lf 16644104312) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784583) (lf 1022408384810631188) (lf 52232238784583) (lf 52232238784583)) (node (lf 9150666052579047833768) (lf 114358739402766) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 83573018345606) (lf 3391869) (lf 7969876249829001691198) (lf 83573018345606)) (node (lf 31339772698647) (lf 1080959575597416494) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728707) (lf 1044959919931719728) (lf 1728707) (lf 1728707)) (node (lf 132507057856689) (lf 104463537258516) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 4228128783) (lf 11677319173) (lf 4228128783) (lf 4228128783)) (node (lf 12819341497) (lf 16107044918) (lf 12819341497) (lf 12819341497)) (node (lf 14832787611) (lf 5903651734897633214476) (lf 14832787611) (lf 14832787611)) (node (lf 136905775325369) (lf 8117540252421261557782) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1237127) (lf 3375413) (lf 8117459193125526880288) (lf 1237127)) (node (lf 12416589993) (lf 123151745449989) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 123159664394326) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563847118798918) (lf 7969669057857863204878) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731789) (lf 3277151) (lf 101166881374256) (lf 2214731789)) (node (lf 11879702673) (lf 963869282075574316) (lf 11879702673) (lf 11879702673)) (node (lf 936862535504150670) (lf 1022408384944848918) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1958091) (lf 6936669407425293664276) (lf 1958091) (lf 1958091))) (node (node (lf 12416393367) (lf 98959536521221) (lf 8117504248913009967172) (lf 12416393367)) (node (lf 12416622761) (lf 102266661453876) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400518164) (lf 15235317828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007267) (lf 6125012669280108625942) (lf 2007267) (lf 2007267))) (node (node (lf 10551960982613844475918) (lf 1035926879402246196) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1597507) (lf 12482936890) (lf 1597507) (lf 1597507)) (node (lf 8389369941) (lf 7231844329804901122060) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 7010510430214329516058) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1187973) (lf 3391803) (lf 91270471270436) (lf 1187973)) (node (lf 26941055131685) (lf 1080981567373705302) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 131956697071716) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 7010483402019495477262) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7674638256168252850316) (lf 3424615) (lf 8117414170323392626744) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 1080976068271767596) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 1022431474957811738) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315497005) (lf 720657310548230164) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214813717) (lf 117656804573228) (lf 13288325190) (lf 2214813717)) (node (lf 103916399648923) (lf 9150548929844295155764) (lf 103916399648923) (lf 103916399648923)) (node (lf 118211661586583) (lf 15235514460) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 720658410059857942) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476983971) (lf 125353251864630) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 9298086866831360507980) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 7231916387398939181068) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 7231979445490303877146) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 7305649331493499338784) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1116994971229945914) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393167559) (lf 8265105228598277226574) (lf 118211393167559) (lf 118211393167559)) (node (lf 1013430876934635680) (lf 8117450174931155845132) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 13624369291) (lf 3457357) (lf 104464611000356) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 15436128358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 1044959917515800588) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915945) (lf 846754801579950094) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980840614172431630340) (lf 3539315) (lf 8560172059089269456956) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 6862999539014284247086) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609906966672) (lf 1022420480512458788) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040714415) (lf 7010609506107596963860) (lf 16040714415) (lf 16040714415))) (node (node (lf 10478164982626674442252) (lf 837765197262700590) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 12685107381) (lf 12482723894) (lf 12685107381) (lf 12685107381)) (node (lf 136904298930391) (lf 7305577262904345001996) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 846759199626461206) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 172037) (lf 3440941) (lf 846764697184600096) (lf 172037)) (node (lf 3825541157) (lf 113255335444485) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 14362001492) (lf 5973286981) (lf 5973286981)) (node (lf 130307766132933) (lf 6493920524759159963662) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 96216999387275) (lf 3539285) (lf 7010609516003201613862) (lf 96216999387275)) (node (lf 8781442908838841073806) (lf 16912539772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 1022425976996937748) (lf 52232104501263) (lf 52232104501263)) (node (lf 892971) (lf 120955809267726) (lf 892971) (lf 892971))) (node (node (lf 1253401) (lf 3506557) (lf 891817186132803646) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 125356003328046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369429) (lf 15235219512) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919587504) (lf 107762072190996) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 4228079639) (lf 98965106638900) (lf 4228079639) (lf 4228079639)) (node (lf 12819308705) (lf 8265060181606887161914) (lf 12819308705) (lf 12819308705)) (node (lf 14765605018) (lf 7010456379322219577356) (lf 14765605018) (lf 14765605018)) (node (lf 136904835801273) (lf 120956346138646) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 598023) (lf 3506485) (lf 8117504229121800667168) (lf 598023)) (node (lf 1400875) (lf 126452763508820) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 9298276023513268551766) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563297027211302) (lf 5903651735997144842254) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5436088337) (lf 3440993) (lf 7231979457584931782704) (lf 5436088337)) (node (lf 16174686353) (lf 12080021548) (lf 16174686353) (lf 16174686353)) (node (lf 1071970524325265550) (lf 1022435872735952918) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1663147) (lf 693635712783958036) (lf 1663147) (lf 1663147))) (node (node (lf 14563877013) (lf 8925921324) (lf 8560262135479863541828) (lf 14563877013)) (node (lf 16711622809) (lf 112162266251316) (lf 16711622809) (lf 16711622809)) (node (lf 48934106488855) (lf 124807858077766) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 8117261029244364079126) (lf 2023635) (lf 2023635))) (node (node (lf 270353) (lf 1135006071070359604) (lf 270353) (lf 270353)) (node (lf 13624713411) (lf 8412724206189379584058) (lf 13624713411) (lf 13624713411)) (node (lf 16980353229) (lf 8117288045344570212364) (lf 16980353229) (lf 16980353229)) (node (lf 139104664395965) (lf 96767358402586) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1253521) (lf 3522875) (lf 8560081973902582349860) (lf 1253521)) (node (lf 33538393350157) (lf 14362402902) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458688525) (lf 131956831289446) (lf 51132458688525) (lf 51132458688525)) (node (lf 57731273498697) (lf 720654012013346830) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10134659219) (lf 3359083) (lf 8117423177522647384120) (lf 10134659219)) (node (lf 33538930286629) (lf 13825065004) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595533) (lf 1044959918455324698) (lf 132505178595533) (lf 132505178595533)) (node (lf 16980484325) (lf 7231862348601457147924) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812111373) (lf 126452763508780) (lf 120960238452816) (lf 1812111373)) (node (lf 855787295844221098) (lf 8855446060660679245876) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1108004270019068054) (lf 5682236762817187397644) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7852433461) (lf 7010501420816051503126) (lf 7852433461) (lf 7852433461))) (node (node (lf 55528894275619) (lf 1089590) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115943860034904068) (lf 117661435084876) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332555735073) (lf 8117396131735627300876) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227913) (lf 8117423161029972967450) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 7969741125347505913888) (lf 1138823)) (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 9298122896727891165262) (lf 127008023044291) (lf 127008023044291)) (node (lf 811043) (lf 8117459182130410602508) (lf 811043) (lf 811043))) (node (node (lf 3020038157) (lf 3457359) (lf 118758262374436) (lf 3020038157)) (node (lf 105015240155307) (lf 16107217008) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306960629901) (lf 1022407284896333838) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899593) (lf 7969849201842958352398) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 98966046916740) (lf 3424633) (lf 114361826410556) (lf 98966046916740)) (node (lf 9002857885867424759972) (lf 1026916379263418414) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 15235055652) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 846758100114833428) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10478164998020239884300) (lf 963865986829303854) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 138551150198964) (lf 125351037141046) (lf 138551150198964) (lf 138551150198964)) (node (lf 136904298930377) (lf 8559955859918876213260) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 104463671476246) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1220741) (lf 3359023) (lf 8117423164328507850784) (lf 1220741)) (node (lf 7046897705) (lf 1026933973664432206) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1080989262411497556) (lf 7047159881) (lf 7047159881)) (node (lf 134705543946405) (lf 81373390077966) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 927820697673220230) (lf 3490135) (lf 103365233573926) (lf 927820697673220230)) (node (lf 1450033) (lf 963865983540641836) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 972858891627593748) (lf 114912858300615) (lf 114912858300615)) (node (lf 811051) (lf 6789077440436839301140) (lf 811051) (lf 811051))) (node (node (lf 5972893719) (lf 9060139013) (lf 972881979425620030) (lf 5972893719)) (node (lf 66524279136309) (lf 138550143057966) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133264076821) (lf 1022431477239513148) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085497268139327664) (lf 114359142055956) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6375858203) (lf 918833285130780677) (lf 6375858203) (lf 6375858203)) (node (lf 12685025441) (lf 7896134307331279798330) (lf 12685025441) (lf 12685025441)) (node (lf 53332555767885) (lf 8559982881516640485388) (lf 53332555767885) (lf 53332555767885)) (node (lf 9187586568371679461560) (lf 6936696432321592819738) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 598021) (lf 3424567) (lf 8560262115688654241824) (lf 598021)) (node (lf 3959775267) (lf 136347495596039) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 8855464099248444571744) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288167) (lf 7010456380421731205134) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879456911) (lf 3375461) (lf 7969876242132420296752) (lf 11879456911)) (node (lf 3959857203) (lf 927843783054671916) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434573) (lf 15234940950) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389533805) (lf 6789122476433113088020) (lf 8389533805) (lf 8389533805))) (node (node (lf 7969822190145161576596) (lf 112155286667269) (lf 1044942872669569092) (lf 7969822190145161576596)) (node (lf 34638576115755) (lf 8855364995867386429492) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038939215151126) (lf 1044959922079203408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 6493974572352735019030) (lf 1728691) (lf 1728691))) (node (node (lf 123156108083344) (lf 12080021511) (lf 123156108083344) (lf 123156108083344)) (node (lf 8338874188302428700867) (lf 8855464078357723643962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338135) (lf 7010501415318493364236) (lf 6510338135) (lf 6510338135)) (node (lf 139104597278908) (lf 828747000140202010) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1646745) (lf 3195205) (lf 8560118002699601379364) (lf 1646745)) (node (lf 90673421184014633310388236) (lf 1035953267547095140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132458639373) (lf 136355548954736) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500738633) (lf 7010501416418004992014) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403111059) (lf 3539307) (lf 107764488110136) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 1080987063388209196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085573265) (lf 1022418281220735008) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 6936723450620822208532) (lf 1957999) (lf 1957999))) (node (node (lf 6241345549) (lf 136348368306220) (lf 120960775323736) (lf 6241345549)) (node (lf 855786745484361882) (lf 125356405981236) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777753) (lf 6936615359831718608908) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 6936768487716607623190) (lf 16980549861) (lf 16980549861))) (node (node (lf 88253503491431971867082756) (lf 918836587491065914) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 123158993305676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517664) (lf 7231970430594467725324) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162383) (lf 107762474844186) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 96767761055776) (lf 1204363)) (node (lf 1035923583082487942) (lf 963882479503720524) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466154191170060422) (lf 125358150811726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859747) (lf 118756651761676) (lf 1859747) (lf 1859747))) (node (node (lf 918813498284261508) (lf 3260753) (lf 6789194543922755797030) (lf 918813498284261508)) (node (lf 105015240155279) (lf 1135043454465704056) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 675621314609987604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063176) (lf 107761669537806) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3691175955) (lf 3539321) (lf 990895278423507004) (lf 3691175955)) (node (lf 9002857885867424645268) (lf 918829987132964910) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12470386349580669698066) (lf 1022435873809694758) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 132507192074449) (lf 7674701299961603538964) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6375612443) (lf 1116988373152940037) (lf 6375612443) (lf 6375612443)) (node (lf 4228341807) (lf 1135030259721961526) (lf 4228341807) (lf 4228341807)) (node (lf 1117015867454570648) (lf 6124994649384040972300) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643491687329514818043960) (lf 891795195900248086) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 188423) (lf 3506479) (lf 7305793446681575456800) (lf 188423)) (node (lf 15637749927) (lf 13825064967) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 15435874388) (lf 15638012103) (lf 15638012103)) (node (lf 9003056068993060733092) (lf 6789077437138304417806) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1140973581) (lf 3277145) (lf 8560145025396877279270) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 837768490630152236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131405666967695) (lf 15234924564) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941731) (lf 675621314274443284) (lf 1941731) (lf 1941731))) (node (node (lf 5972959257) (lf 138547525812229) (lf 12751454270) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 12080037940) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 102762089264516544363790356) (lf 15235252284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974899) (lf 120956211920916) (lf 974899) (lf 974899))) (node (node (lf 6375858191) (lf 1008905279020367877) (lf 6375858191) (lf 6375858191)) (node (lf 104466222612640) (lf 113262180548666) (lf 104466222612640) (lf 104466222612640)) (node (lf 6510321741) (lf 6493974566855176880140) (lf 6510321741) (lf 6510321741)) (node (lf 1007675) (lf 720660609083113498) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1187975) (lf 3227961) (lf 10738188320) (lf 1187975)) (node (lf 11745452171) (lf 688135) (lf 11745452171) (lf 11745452171)) (node (lf 1695947) (lf 136354475212896) (lf 1695947) (lf 1695947)) (node (lf 9076870068535266394310) (lf 84671925010446) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940557) (lf 3506533) (lf 118759067680816) (lf 14026940557)) (node (lf 3691405331) (lf 12482723884) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418129) (lf 1022418280818081818) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315693645) (lf 7305631310497920057364) (lf 7315693645) (lf 7315693645))) (node (node (lf 3959644171) (lf 113254932512775) (lf 8117540278809540624454) (lf 3959644171)) (node (lf 94905178115550791936065562) (lf 1026919677798547508) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748119) (lf 1044959922616074328) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 7305631311597431685142) (lf 8121131109) (lf 8121131109))) (node (node (lf 3422855203) (lf 112159112134710) (lf 3422855203) (lf 3422855203)) (node (lf 55531042021443) (lf 131953878499386) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 6494001588452941152268) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 7969840201240773361690) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597722763) (lf 3342661) (lf 7969840206738331500580) (lf 9597722763)) (node (lf 1433647) (lf 1117018059967332359) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1022399588180606988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205353373736) (lf 91268994875406) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161240211) (lf 3457393) (lf 120958627840056) (lf 14161240211)) (node (lf 103916265447603) (lf 1117019159478976556) (lf 103916265447603) (lf 103916265447603)) (node (lf 132506252353741) (lf 1022435873407041568) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449927759) (lf 96766955749396) (lf 7449927759) (lf 7449927759))) (node (node (lf 6241394709) (lf 1089580) (lf 127558113624156) (lf 6241394709)) (node (lf 68723570860085) (lf 136351522422836) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526426882073) (lf 5682263784414951669772) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023543) (lf 96767089967126) (lf 2023543) (lf 2023543))) (node (node (lf 125906229469349) (lf 1026922976333217797) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 125358016593996) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 103363488743436) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227925) (lf 118757591285786) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 548871) (lf 3227927) (lf 6125057710773940551712) (lf 548871)) (node (lf 1026919682362613892) (lf 1080966174076698682) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98531217821735768226848774) (lf 138552156323916) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709823844512) (lf 104463000387596) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 11476787339) (lf 3342663) (lf 8117423166527531106340) (lf 11476787339)) (node (lf 34637770711055) (lf 1080990363332509798) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849485) (lf 936825694951440396) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404873) (lf 101164599672846) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3556974613) (lf 3424627) (lf 855787289602146364) (lf 3556974613)) (node (lf 134702859493557) (lf 16643981356) (lf 134702859493557) (lf 134702859493557)) (node (lf 8855446076609906966728) (lf 1022408385884373028) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194287) (lf 828743701605318676) (lf 16175194287) (lf 16175194287))) (node (node (lf 6241296397) (lf 95666437537838) (lf 6241296397) (lf 6241296397)) (node (lf 68723570810925) (lf 963872580610506806) (lf 68723570810925) (lf 68723570810925)) (node (lf 103972048106303450790821912) (lf 6936642381429482881036) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7986798647) (lf 101165136543766) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597603) (lf 3260711) (lf 7010609512704666730528) (lf 1597603)) (node (lf 3825541159) (lf 13690830853) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 138552290541646) (lf 5973286983) (lf 5973286983)) (node (lf 107598382910851810972958756) (lf 5682263785514463297550) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 5301723147) (lf 3424597) (lf 7010591501604692099110) (lf 5301723147)) (node (lf 131404458745999) (lf 16912449541) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 1022413882368851988) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052578913616040) (lf 972855591146553358) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 963853893275631750) (lf 3416479) (lf 8560172060188781084734) (lf 963853893275631750)) (node (lf 30239992635415) (lf 11677630510) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728659) (lf 15235153968) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 7674728321559367811092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375612431) (lf 11678031918) (lf 6375612431) (lf 6375612431)) (node (lf 12819341489) (lf 16643981366) (lf 12819341489) (lf 12819341489)) (node (lf 14832722075) (lf 6125012663782550487052) (lf 14832722075) (lf 14832722075)) (node (lf 136905641238745) (lf 972859989193064470) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1368199) (lf 3391797) (lf 891800693458386976) (lf 1368199)) (node (lf 15637815465) (lf 125351037140997) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 125358687682646) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798886) (lf 8117243010447808053262) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473613) (lf 3318163) (lf 7969840213335401267248) (lf 3288473613)) (node (lf 16174686383) (lf 1008905279020367916) (lf 16174686383) (lf 16174686383)) (node (lf 8781587041621250719886) (lf 1022420479572934678) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958059) (lf 7010456383720266088468) (lf 1958059) (lf 1958059))) (node (node (lf 14563877015) (lf 98964972404780) (lf 8560226106682844512324) (lf 14563877015)) (node (lf 12416622745) (lf 918833285667848244) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 13154345028) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 6936669408524805292054) (lf 2007251) (lf 2007251))) (node (node (lf 10551960982613441822734) (lf 1116991671687872517) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 4765294659) (lf 8855401027962940342330) (lf 4765294659) (lf 4765294659)) (node (lf 8389369933) (lf 7305631306099873546252) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050138345532) (lf 747682206847385626) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1253509) (lf 3440955) (lf 6789194542823244169252) (lf 1253509)) (node (lf 24741897609229) (lf 1135024762902249558) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 9298276031209849946212) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 7674566188674247294990) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3457383) (lf 846777891324133432) (lf 1204243)) (node (lf 12550824083) (lf 13690830892) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 1022435873004388378) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177957) (lf 87970862596116) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214813709) (lf 123154362794028) (lf 972891875030270032) (lf 2214813709)) (node (lf 103916399583387) (lf 117659824472116) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804116066455) (lf 1859678) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566517) (lf 87970996813846) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013854883) (lf 131950321729590) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 113263388508236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332689952801) (lf 7969786150348663422988) (lf 53332689952801) (lf 53332689952801)) (node (lf 3383707) (lf 7305766421785276301338) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 7969732118148251156512) (lf 1138821)) (node (lf 96218610196643) (lf 1135009369739460666) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023060679) (lf 8412679181188222074958) (lf 127008023060679) (lf 127008023060679)) (node (lf 827491) (lf 882782499087351820) (lf 827491) (lf 827491))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 7969876235535350530084) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 15435874311) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960662733) (lf 9396051980) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803301) (lf 103363622961166) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 810731505810817156) (lf 3252619) (lf 107764756545596) (lf 810731505810817156)) (node (lf 103915996881045) (lf 810743596075876398) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609906933904) (lf 1022421580024102948) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1974385) (lf 7231970434992514236436) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020239933460) (lf 95663149137925) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 16980091067) (lf 13690830902) (lf 16980091067) (lf 16980091067)) (node (lf 123709622509721) (lf 7674512144379207122956) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 103364159832086) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 303109) (lf 3457325) (lf 8560136014899087638560) (lf 303109)) (node (lf 7046766629) (lf 113258758045774) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1135030259721961556) (lf 7047028805) (lf 7047028805)) (node (lf 130307766132901) (lf 7010429358823966933006) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 113811198713999) (lf 3359063) (lf 7231970444888118886438) (lf 113811198713999)) (node (lf 8781505959783715651726) (lf 810743593928343596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 1022431474555158548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909387) (lf 9530228750) (lf 909387) (lf 909387))) (node (node (lf 1677910037) (lf 3539325) (lf 108864402407486) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 126455514972206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51132995625029) (lf 1022421581634715708) (lf 51132995625029) (lf 51132995625029)) (node (lf 8892402629997261095088) (lf 8117459186528457113620) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6375563287) (lf 837768490630152197) (lf 6375563287) (lf 6375563287)) (node (lf 12819243169) (lf 8412634134196832010298) (lf 12819243169) (lf 12819243169)) (node (lf 120960373571738) (lf 7674539165976971395084) (lf 120960373571738) (lf 120960373571738)) (node (lf 1121531563521933528) (lf 10067099670) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 139269) (lf 3522869) (lf 936836689732173856) (lf 139269)) (node (lf 3154485291) (lf 131948912214021) (lf 3154485291) (lf 3154485291)) (node (lf 5302214723) (lf 136353804124246) (lf 5302214723) (lf 5302214723)) (node (lf 131407277777095) (lf 6051225688587089690638) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436219409) (lf 3473761) (lf 8117423173124600873008) (lf 5436219409)) (node (lf 1080961229026295952) (lf 102258474139692) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1712209) (lf 82470016630806) (lf 1712209) (lf 1712209)) (node (lf 1071986468854513834) (lf 8559982885914686996500) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 12416458905) (lf 9060139052) (lf 118760409858116) (lf 12416458905)) (node (lf 1116994424494424216) (lf 927840484922605620) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 47834326425623) (lf 15235334214) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023603) (lf 693636812295585814) (lf 2023603) (lf 2023603))) (node (node (lf 794657) (lf 1135006071204577332) (lf 794657) (lf 794657)) (node (lf 14161584323) (lf 8855446063959214129210) (lf 14161584323) (lf 14161584323)) (node (lf 139103322218701) (lf 720652912501719052) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104127525053) (lf 6936804518712649908250) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1384593) (lf 3350935) (lf 96768029491236) (lf 1384593)) (node (lf 33538124849165) (lf 1026943867054456839) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140421) (lf 9298276032309361573990) (lf 51132727140421) (lf 51132727140421)) (node (lf 57731273498665) (lf 87970459942926) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403094675) (lf 3391851) (lf 855785090578890808) (lf 10403094675)) (node (lf 33538930286613) (lf 123151745450028) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573321) (lf 15234973722) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676941) (lf 8117306064141126238228) (lf 15906676941) (lf 15906676941))) (node (node (lf 4093861909) (lf 126450682658823) (lf 13959413840) (lf 4093861909)) (node (lf 855787295844221082) (lf 9298167918430513791028) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076770979996205891734) (lf 5903597691702104670220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980582645) (lf 6936723451720333836310) (lf 16980582645) (lf 16980582645))) (node (node (lf 29140078370853) (lf 442375) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311491) (lf 8412724216084984234060) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 828739303558807564) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 855768597904474138) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 747685505382268960) (lf 1204359)) (node (lf 783718705347707014) (lf 927853682484691020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023109831) (lf 117661569302606) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876195) (lf 108861046964236) (lf 1876195) (lf 1876195))) (node (node (lf 5167521805) (lf 3490127) (lf 120957285662756) (lf 5167521805)) (node (lf 97318524510351) (lf 16107044871) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 1022420479036063758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899561) (lf 8117423154432903200782) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 98966248267908) (lf 3449251) (lf 8117540273311982485564) (lf 98966248267908)) (node (lf 9002857885867424759956) (lf 11677384750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933443) (lf 1022413883576811558) (lf 5704933443) (lf 5704933443)) (node (lf 111225344864161882050265136) (lf 103364025614356) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214813719) (lf 1026916381478387758) (lf 2214813719) (lf 2214813719)) (node (lf 1564735) (lf 688182) (lf 1564735) (lf 1564735)) (node (lf 136904298930329) (lf 81373255860236) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164312) (lf 7969876227838769135638) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1351813) (lf 3408175) (lf 855771896439357472) (lf 1351813)) (node (lf 11342766245) (lf 1135020364855738446) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1117018059967332436) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229124) (lf 5682272792713718054926) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 927837190414786694) (lf 3178841) (lf 7231979452087373643814) (lf 927837190414786694)) (node (lf 62125695688749) (lf 1135002771930857516) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300559) (lf 990873288526495764) (lf 114912858300559) (lf 114912858300559)) (node (lf 614443) (lf 7010438369321756573716) (lf 614443) (lf 614443))) (node (node (lf 2214797333) (lf 9060384773) (lf 118760007204926) (lf 2214797333)) (node (lf 66524279136297) (lf 837768490630168628) (lf 66524279136297) (lf 66524279136297)) (node (lf 48933972254741) (lf 972880880249536572) (lf 48933972254741) (lf 48933972254741)) (node (lf 958547) (lf 118757188632596) (lf 958547) (lf 958547))) (node (node (lf 4228046863) (lf 927840488210939956) (lf 4228046863) (lf 4228046863)) (node (lf 12416589985) (lf 8265069188806141919290) (lf 12416589985) (lf 12416589985)) (node (lf 68725987057749) (lf 84671790792716) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531562716496056) (lf 7010483408616565243930) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 598057) (lf 3473719) (lf 118757993938976) (lf 598057)) (node (lf 3959775243) (lf 138546787287047) (lf 3959775243) (lf 3959775243)) (node (lf 1679563) (lf 125359358771296) (lf 1679563) (lf 1679563)) (node (lf 128108608413863) (lf 7969687072256372719630) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940559) (lf 3391845) (lf 107763951239216) (lf 14026940559)) (node (lf 3557187603) (lf 1008908577555300396) (lf 3557187603) (lf 3557187603)) (node (lf 44535523155985) (lf 1022405086678351898) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584194637) (lf 6936696429023057936404) (lf 7584194637) (lf 7584194637))) (node (node (lf 1269787) (lf 112159112134700) (lf 13154107460) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 113261777895476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511405016791359471638) (lf 13959454800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1108019663920054450) (lf 6789122477532624715798) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1335331) (lf 12080701492) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 125356808634426) (lf 1613893) (lf 1613893)) (node (lf 6510338127) (lf 7674584201973245181964) (lf 6510338127) (lf 6510338127)) (node (lf 139104060407996) (lf 101165404979226) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1646761) (lf 3227973) (lf 101166076067876) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 1080989263820882020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 138554572243056) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500738601) (lf 90169483231246) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013723795) (lf 3285391) (lf 114361557975096) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 1135030259721961516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595473) (lf 1022420480244023328) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211047) (lf 7010510426915794632724) (lf 7584211047) (lf 7584211047))) (node (node (lf 6241624091) (lf 136347495268359) (lf 14496284760) (lf 6241624091)) (node (lf 1548349) (lf 126455917625396) (lf 1548349) (lf 1548349)) (node (lf 53332287348821) (lf 7010402336126691033100) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 7010555464011580047382) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274414891845003001860) (lf 102260219002885) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 8486529206778466173004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12986944728738600452128) (lf 7969840193544191967244) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244303) (lf 891797394923503642) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335435) (lf 3178789) (lf 7010591498306157215776) (lf 1335435)) (node (lf 1035923583015338118) (lf 1026932871938015237) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489772093574) (lf 9150621001731984375886) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876069) (lf 990868890144440332) (lf 1876069) (lf 1876069))) (node (node (lf 112159649513604) (lf 3342673) (lf 792724800190939174) (lf 112159649513604)) (node (lf 131404458762415) (lf 16643981317) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854107422429315212) (lf 1022401787740766228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063144) (lf 891790797853736974) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5838921751) (lf 3187075) (lf 120958896275516) (lf 5838921751)) (node (lf 31339772796967) (lf 112161863598126) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761491) (lf 1044959919260631078) (lf 1761491) (lf 1761491)) (node (lf 132507192074417) (lf 8117423157731438084116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214780943) (lf 1116988374025961518) (lf 2214780943) (lf 2214780943)) (node (lf 4228309039) (lf 15033172022) (lf 4228309039) (lf 4228309039)) (node (lf 1117012018962432152) (lf 7010438364923710062604) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496542763149099064) (lf 108861718052886) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 319495) (lf 3522863) (lf 8560172043696106668064) (lf 319495)) (node (lf 11879653541) (lf 13825531982) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 16107044948) (lf 14027399365) (lf 14027399365)) (node (lf 9003074083391570215076) (lf 6936651389728249266190) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731791) (lf 3293529) (lf 104464745218086) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 918833285130780716) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 113813078204559) (lf 1022401787874983958) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941707) (lf 82473304375316) (lf 1941707) (lf 1941707))) (node (node (lf 5973155865) (lf 1105925) (lf 127556100358206) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 7527109350565335220276) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 102762974726248130400632852) (lf 1044959920871243838) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 9932881940) (lf 679987) (lf 679987))) (node (node (lf 10551816850932691550222) (lf 1026919680013271092) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 104466222547104) (lf 1008908577555513402) (lf 104466222547104) (lf 104466222547104)) (node (lf 8389402717) (lf 6789122472035066576908) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 87971265249306) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1253511) (lf 3277113) (lf 127554087092256) (lf 1253511)) (node (lf 12550758563) (lf 1106004) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 138553498501216) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266394278) (lf 6493974567954688507918) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 3539301) (lf 120958090969136) (lf 11879587985)) (node (lf 12550840499) (lf 112155823800364) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192777) (lf 1022420479841370138) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315693613) (lf 7674566191972782178324) (lf 7315693613) (lf 7315693613))) (node (node (lf 12550627475) (lf 5637505029) (lf 972886377472131142) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 1035926877187506228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804250415303) (lf 14496325720) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131093) (lf 7674566193072293806102) (lf 8121131093) (lf 8121131093))) (node (node (lf 11208532131) (lf 5637586949) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 9298276008120105762874) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690051161) (lf 6936723446222775697420) (lf 53332690051161) (lf 53332690051161)) (node (lf 3449251) (lf 8117414153830718210074) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403029131) (lf 3162439) (lf 846766896207855652) (lf 10403029131)) (node (lf 34637904994343) (lf 15301640197) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939107644646129676) (lf 1022405085738827788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404901) (lf 7674638246268285353998) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 12348801080) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 15435874348) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 1022438072430329888) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927727) (lf 6936804515414115024916) (lf 7449927727) (lf 7449927727))) (node (node (lf 4093911053) (lf 360455) (lf 15570108510) (lf 4093911053)) (node (lf 4094124077) (lf 138550545711156) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769429) (lf 5903624713299868942348) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 6936804516513626652694) (lf 8121147495) (lf 8121147495))) (node (node (lf 810740302977712260) (lf 1026922978548154426) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 56630687948871) (lf 9150621000632472748108) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890896033) (lf 7231979437793722482700) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277077) (lf 990876586725834778) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155659) (lf 3277079) (lf 6936714450018637217824) (lf 155659)) (node (lf 1368103) (lf 1116994970222804997) (lf 1368103) (lf 1368103)) (node (lf 113812943986883) (lf 963883575726997582) (lf 113812943986883) (lf 113812943986883)) (node (lf 123709823778976) (lf 7674728317161321299980) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 13624270987) (lf 3375437) (lf 855774095462613028) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1117019160351539302) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301381) (lf 1022431474018287628) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404841) (lf 7010609502809062080526) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5704458261) (lf 3473779) (lf 8560145037491505184828) (lf 5704458261)) (node (lf 101716973625493) (lf 16912449580) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265082710607389065360) (lf 1022413883442593828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040911055) (lf 8560117993903508357140) (lf 16040911055) (lf 16040911055))) (node (node (lf 6241624085) (lf 95666571755566) (lf 6241624085) (lf 6241624085)) (node (lf 8389107765) (lf 1026922976333217846) (lf 8389107765) (lf 8389107765)) (node (lf 103972048137830297584074776) (lf 7010429357724455305228) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 7010609507207108591638) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 7969840204539308245024) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 13691297868) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 1080981565829988436) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076771388835266596) (lf 5903624714399380570126) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5301985295) (lf 3473749) (lf 8560118003799113007142) (lf 5301985295)) (node (lf 7010555477762724118670) (lf 16912523388) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 1022418280415428628) (lf 52232238784527) (lf 52232238784527)) (node (lf 893027) (lf 118756785979406) (lf 893027) (lf 893027))) (node (node (lf 117657945956486) (lf 3441021) (lf 107764890763326) (lf 117657945956486)) (node (lf 34638307581975) (lf 117659421818926) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133264076883) (lf 1022420481854636088) (lf 51133264076883) (lf 51133264076883)) (node (lf 132506789224625) (lf 8117450179329202356244) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6375858209) (lf 11678048302) (lf 6375858209) (lf 6375858209)) (node (lf 12819341473) (lf 16912449590) (lf 12819341473) (lf 12819341473)) (node (lf 14765670602) (lf 6789095450437302304780) (lf 14765670602) (lf 14765670602)) (node (lf 136905641238713) (lf 118757322850326) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1630343) (lf 3424565) (lf 8560181050895361425440) (lf 1630343)) (node (lf 15637881001) (lf 125353251864660) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 126458199326806) (lf 15638143177) (lf 15638143177)) (node (lf 108202919607636519910162470) (lf 675618015739559950) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 5435957261) (lf 3375457) (lf 846773493277622320) (lf 5435957261)) (node (lf 132503030849681) (lf 1080962874132037676) (lf 132503030849681) (lf 132503030849681)) (node (lf 1071971074416656526) (lf 1022421579084578838) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1859787) (lf 7674539170375017906196) (lf 1859787) (lf 1859787))) (node (node (lf 10805780629) (lf 98965106622508) (lf 114362363281476) (lf 10805780629)) (node (lf 16711622837) (lf 8265060178308352278580) (lf 16711622837) (lf 16711622837)) (node (lf 52232775721031) (lf 1022431477910601798) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 7010456384819777716246) (lf 2007219) (lf 2007219))) (node (node (lf 1318945) (lf 1116991672560844852) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 9298122885732774887482) (lf 5570601027) (lf 5570601027)) (node (lf 15101305037) (lf 7674566187574735667212) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 7010555466210603302938) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1384581) (lf 3473723) (lf 7010555471708161441828) (lf 1384581)) (node (lf 33538393350181) (lf 14362001413) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458688581) (lf 136354743648356) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129454243941) (lf 7969714093854136991758) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1543675923) (lf 3178857) (lf 103366441533496) (lf 1543675923)) (node (lf 837768498751226002) (lf 963883575726948396) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 101553901350691461164236816) (lf 1022438072027676698) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980517101) (lf 6936714443421567451156) (lf 16980517101) (lf 16980517101))) (node (node (lf 4093911067) (lf 125351036813317) (lf 8560262142076933308496) (lf 4093911067)) (node (lf 105015911276699) (lf 8412724202890844700724) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108004270019068102) (lf 15571116136) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7852564565) (lf 6125057705276382412822) (lf 7852564565) (lf 7852564565))) (node (node (lf 8338730055520019054755) (lf 136348368306230) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 1008918473160163404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555800657) (lf 96766418878476) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178761) (lf 7674701303260138422298) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 6936723457217891975200) (lf 1204357)) (node (lf 127004935774371) (lf 12482723845) (lf 127004935774371) (lf 127004935774371)) (node (lf 118211393151171) (lf 8486466157483194499150) (lf 118211393151171) (lf 118211393151171)) (node (lf 843875) (lf 8560172032700990390284) (lf 843875) (lf 843875))) (node (node (lf 1155085) (lf 3408207) (lf 8117450188125295378468) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 15436144742) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301325) (lf 15234859020) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388489) (lf 7305766415188206534670) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 83572884127876) (lf 3375481) (lf 108864268189756) (lf 83572884127876)) (node (lf 134702322458773) (lf 9297969756748374245422) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609772716176) (lf 1022424878559035428) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129454063665) (lf 7674692292762348781588) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478164998020239933452) (lf 95666437783598) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 139100906021045) (lf 963883575726948406) (lf 139100906021045) (lf 139100906021045)) (node (lf 136903762043081) (lf 8117234002149041668108) (lf 136903762043081) (lf 136903762043081)) (node (lf 136356019618006) (lf 7969849206241004863510) (lf 136356019618006) (lf 136356019618006)))) (node (node (node (lf 565253) (lf 3506477) (lf 103364830920736) (lf 565253)) (node (lf 3825606697) (lf 963883579015348302) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 15033172052) (lf 5973352521) (lf 5973352521)) (node (lf 134705812644037) (lf 8117234003248553295886) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 113811198697611) (lf 3408215) (lf 7305757421183091310630) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 95661135872044) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 972858890016981012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909355) (lf 127552879132686) (lf 909355) (lf 909355))) (node (node (lf 2214797335) (lf 3383707) (lf 936853182406590526) (lf 2214797335)) (node (lf 1515577) (lf 131953073193006) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 1022424880169648188) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919390896) (lf 108861583835156) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4228079631) (lf 837768495663366196) (lf 4228079631) (lf 4228079631)) (node (lf 12685090993) (lf 8855355991966666555450) (lf 12685090993) (lf 12685090993)) (node (lf 14094516378) (lf 8117261023746805940236) (lf 14094516378) (lf 14094516378)) (node (lf 1121531563521933496) (lf 127553416003606) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 204805) (lf 3359031) (lf 114359947362336) (lf 204805)) (node (lf 3959791659) (lf 136347495596037) (lf 3959791659) (lf 3959791659)) (node (lf 5302214667) (lf 138552827412566) (lf 5302214667) (lf 5302214667)) (node (lf 131407277777063) (lf 6125012664882062114830) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9731956877) (lf 3490145) (lf 855780692532379696) (lf 9731956877)) (node (lf 1466419) (lf 138546787041324) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 124804636852246) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 84672327663636) (lf 1941613) (lf 1941613))) (node (node (lf 14563942553) (lf 102258474057733) (lf 990899676470018116) (lf 14563942553)) (node (lf 1531963) (lf 8265069185507607035956) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 1022435876628267088) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 84672461881366) (lf 1859795) (lf 1859795))) (node (node (lf 15100813465) (lf 12080021509) (lf 15100813465) (lf 15100813465)) (node (lf 13624729795) (lf 9298167921729048674362) (lf 13624729795) (lf 13624729795)) (node (lf 138553499295948) (lf 87970325725196) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104597410012) (lf 7010591495007622332442) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1646737) (lf 3547567) (lf 6936804524210208047140) (lf 1646737)) (node (lf 90671650296583557193433100) (lf 15033475168) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 136354877866086) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 6125057700878335901710) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013707411) (lf 3457387) (lf 8560145035292481929272) (lf 12013707411)) (node (lf 31339638464533) (lf 688172) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595529) (lf 1022407286104293408) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980484301) (lf 90169885884436) (lf 16980484301) (lf 16980484301))) (node (node (lf 6241345557) (lf 126452897726508) (lf 127557308317776) (lf 6241345557)) (node (lf 855787295844155546) (lf 123157382692916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1108004270018969750) (lf 6124958620587021942796) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712114405) (lf 7305658333195195957270) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528894308389) (lf 1105974) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840344261) (lf 8855446073854818779212) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 101164465455116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 104463939911706) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 91270202834976) (lf 1335431)) (node (lf 8486285992611741450374) (lf 112155823800325) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 123159127523406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892579) (lf 8117504218126684389388) (lf 1892579) (lf 1892579))) (node (node (lf 5167751181) (lf 3211601) (lf 11006623780) (lf 5167751181)) (node (lf 105015240155303) (lf 16107233392) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 1022431474152505358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803273) (lf 855762000834707470) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237015) (lf 3473785) (lf 972880879913992252) (lf 1237015)) (node (lf 9002839869819446395028) (lf 8412553062806469427246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 1022420480646676518) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510795824) (lf 7231979442191768993812) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214813711) (lf 1080959575597105157) (lf 2214813711) (lf 2214813711)) (node (lf 34638576148527) (lf 1135024762163740726) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117015867454570696) (lf 5682272791614206427148) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164280) (lf 107762206408726) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1613957) (lf 3440943) (lf 8560145022098342395936) (lf 1613957)) (node (lf 11879653543) (lf 13825064965) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 15301640276) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229092) (lf 5903633721598635327502) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 927837190347636870) (lf 3211609) (lf 7969849215037097885734) (lf 927837190347636870)) (node (lf 11215841098488869093392) (lf 11677319212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405666967751) (lf 1022438071625023508) (lf 131405666967751) (lf 131405666967751)) (node (lf 109412288176133264657432618) (lf 7305586274501646270484) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3825410069) (lf 8926167047) (lf 990896377935134782) (lf 3825410069)) (node (lf 66524279136281) (lf 98961684086836) (lf 66524279136281) (lf 66524279136281)) (node (lf 51132995510293) (lf 1022435875286089788) (lf 51132995510293) (lf 51132995510293)) (node (lf 958515) (lf 990873288190951444) (lf 958515) (lf 958515))) (node (node (lf 6375530511) (lf 98961684070405) (lf 6375530511) (lf 6375530511)) (node (lf 855787295642878112) (lf 8855364999165921312826) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6510321749) (lf 6051252709085342334988) (lf 6510321749) (lf 6510321749)) (node (lf 1121530463204868280) (lf 7674566195271317061658) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 79791760605869320014184452) (lf 3178809) (lf 990879885260718112) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 688133) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 126458870415456) (lf 13758980235) (lf 13758980235)) (node (lf 131407143297191) (lf 8117261024846317568014) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 3424613) (lf 936845485825196080) (lf 10805715085)) (node (lf 3959873587) (lf 1080966172666970156) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192783) (lf 1022407285701640218) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194605) (lf 7010483405318030360596) (lf 7584194605) (lf 7584194605))) (node (node (lf 483355) (lf 112155286667271) (lf 127556503011396) (lf 483355)) (node (lf 94905178124558541550665754) (lf 963869282075836468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038389123694614) (lf 15235416144) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 6936696430122569564182) (lf 2007157) (lf 2007157))) (node (node (lf 2617548835) (lf 102263507337270) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 126456320278586) (lf 46734412128323) (lf 46734412128323)) (node (lf 6376054863) (lf 7969732107153134878732) (lf 6376054863) (lf 6376054863)) (node (lf 1139544861982818492) (lf 7010609509406131847194) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 7379454317793767374980) (lf 3260741) (lf 7010609514903689986084) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 1117018059967332357) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 138555109113976) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642281) (lf 6936723447322287325198) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 3408241) (lf 118759604551736) (lf 14161207443)) (node (lf 93091568007182266614972436) (lf 15033172012) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709085556937) (lf 1022425977802244128) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211023) (lf 91269397528596) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214764557) (lf 138547525812268) (lf 127557845188696) (lf 2214764557)) (node (lf 33539064504365) (lf 9298239976024551850036) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526426882133) (lf 639588119208902668) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547829) (lf 7674638250666331865110) (lf 16443547829) (lf 16443547829))) (node (node (lf 125905424130211) (lf 102263507550266) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026932878448541828) (lf 8855464088253328293964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944727638820388896) (lf 8117414146134136815628) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293455) (lf 936833391197290522) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 7969822190140798730272) (lf 1597579)) (node (lf 1384489) (lf 1080976068271767557) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 126457662455886) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 120955675049996) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112159850864772) (lf 3162451) (lf 8560081975002093977638) (lf 112159850864772)) (node (lf 131403519221903) (lf 16644087928) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 1022405086275698708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855486620552901755048) (lf 108861181181966) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 12617236540) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 927837186387722286) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134467) (lf 15235072038) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 855765299369590804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4228128791) (lf 1116988374160179246) (lf 4228128791) (lf 4228128791)) (node (lf 12819325103) (lf 15301640246) (lf 12819325103) (lf 12819325103)) (node (lf 9150593986187843141784) (lf 675616916227932172) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775456473) (lf 936831192174034966) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 581639) (lf 3244337) (lf 107762877497376) (lf 581639)) (node (lf 12416524453) (lf 117653516222469) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 16643981396) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 7010438366023221690382) (lf 1892455) (lf 1892455))) (node (node (lf 3288473615) (lf 3342681) (lf 120957419880486) (lf 3288473615)) (node (lf 11879702697) (lf 927840484519739436) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 1022405086409916438) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941675) (lf 5903651739295679725588) (lf 1941675) (lf 1941675))) (node (node (lf 10268893333) (lf 95666437472300) (lf 108864805060676) (lf 10268893333)) (node (lf 11511308765289750265880) (lf 8264979113515059462196) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 102762974708232082422267924) (lf 15235268670) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111830139851395718072385586) (lf 127553281785876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10551960982613844508694) (lf 1026919677798285319) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 104465954111648) (lf 1026922976333430842) (lf 104465954111648) (lf 104465954111648)) (node (lf 68725718556749) (lf 6936696424625011425292) (lf 68725718556749) (lf 68725718556749)) (node (lf 14020088513050675347548) (lf 6936714446720102334490) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1384583) (lf 3309881) (lf 6936723459416915230756) (lf 1384583)) (node (lf 12550758539) (lf 1008923973335646294) (lf 12550758539) (lf 12550758539)) (node (lf 1663171) (lf 9298194966416557129828) (lf 1663171) (lf 1663171)) (node (lf 8781695141208057757862) (lf 6789122473134578204686) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027071633) (lf 3359079) (lf 11811930160) (lf 14027071633)) (node (lf 12148170915) (lf 963882476215304236) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192721) (lf 1022421579353014298) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389501005) (lf 7969714097152671875092) (lf 8389501005) (lf 8389501005))) (node (node (lf 12550627467) (lf 5637505031) (lf 118760544075846) (lf 12550627467)) (node (lf 105016045559987) (lf 1116991671688134708) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441649815) (lf 15235481688) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 7969714098252183502870) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476967587) (lf 8926167094) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 136351925076026) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690051105) (lf 7010510422517748121612) (lf 53332690051105) (lf 53332690051105)) (node (lf 3482023) (lf 846761398649716762) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476770955) (lf 3211591) (lf 103365099356196) (lf 11476770955)) (node (lf 26941189316623) (lf 15301910628) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 1022407284762116108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835916005) (lf 96766553096206) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220629) (lf 3539313) (lf 7305766440476973973564) (lf 1220629)) (node (lf 103915996995749) (lf 1135039055815114796) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178579089) (lf 124805307940896) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449731119) (lf 7010591491709087449108) (lf 7449731119) (lf 7449731119))) (node (node (lf 6241394701) (lf 1105964) (lf 6241394701) (lf 6241394701)) (node (lf 68723570860077) (lf 918836583665713206) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526426865737) (lf 6051198665889813790732) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147479) (lf 7010591492808599076886) (lf 8121147479) (lf 8121147479))) (node (node (lf 1026913085091496068) (lf 1026922976333217799) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98530627489893313900199942) (lf 126457528238156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709622460577) (lf 8117423153333391573004) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326229) (lf 120956614574106) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p36185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x401630b92dc9ecf417c7b38e6f074e067480252eb8c1a234c413862304e24ba633282b30e553da68378f690646417a973c849105b23f441652e5a0fe3c5417790e6a5c700c401b84fb093d4b860b58cd4a5bf1c0c27884c893c316f44f047c38f721f0a8c7c251231d4b76341878925694b6e77292d99b9e05ac7de52d783e241fa96ac70309e21cba969c68325a31c04395489391fa224a7d9d2cf1b7e05ac7d952cf82c605dc6d45239a4722182966c5590ea94ab6019803525594b2e2ff81d2a59309dc0b582f8a58f1eec128839706a94b1617988d991b223f442452c38412418a960c271257f235c48a882aa52b191494a8354a57b1b14397520fa402219a874cf1705de43a28e3d1c70e7d0a3637e87850412483c1464833925e20ca95dc1f11a154ae61108d1ca56f1c0c2788728a56b1c0432e52b38b9e466a958c78b0b161eb2957c705058a1caa471c615255d2246471891511214abe3b7868d0c694ab61a38316a55723f446c47eb921a1fac02b52a989ca4a169428056a54f235c48a8926a54b050c03b5291a5264a443d84801923a2002951c59500ed4a460a6929092072494481873ea543152c51747f9923e1fe294fc37b15a94a76565837b15b54a6e2ca92998a0601da59cc2d305ae2ce2429c91510a54a5e3b48905922a241439f4845924a21123f9c91d0fe54a569358866a527053c948c0dd00ed4a3e1bf837b12894a3606f8076a517071c1e0528987aa14e2943c8a10a7921468c988508fdb015c3f688baa50b4a143f548b991724a164868898a5070ebc395528194fe2a0c03b527f81aa01da93ec15100ed49ee16582c900ed49e6127837f06b149de38282aca4eb14741e88416a4c316f49305273849e094c0f948b1922a22c2938c61f2121223e37b84d30d6e223c256489591a22252937c0e100ed21ae437886aa4db2154935c8fd11c949a63dd82d707320d52933c50b1241499690e86cca4c724944645261839a17d292fc3fd1a99482e307920aa4bb034c059525b8d8e1d3c2d6525987fa190a8d8d1b106d5495e37387d0a36716ec3718097236549560b4817b1d89494e04b83e308f9494604b83891bed493e27584c4a49b114424a5229888201da8c1c4cd0cca1ca28bfd17f06e2460c1719228a3531f4c3ea87472351492e3f68056a2ff1b2c12e825f22fd216e486885a911f23b4492888e90bf231442f52498caa1a823f2c7e5104d491e3748728a48b1c1439748ef91de1ada920c5c924821af43ea52438e0a0aa2920c5c90fa648fe3a285a6a4471d4c17182e5244616ba91ec5a90ea60dca3edc7db124548ee2698716a4731f9449087c0a46f09641cf836ea46b096436651af82be11848d7923384be057c1b8523180de01cc0e948cf8e061ca23f0c7e1119d47ee02b91fb0681166e07981288b2f15d42a9456f8b2e01cc2cd45698ade1d2c2b4522f88ba1164013464b8c1e192a916c6df0f931d8c3e4522b847608d431b48eb8fca23ac35b522985ca489e2309222a44b022c0ae922388be009a910c45708a6009a90fc6670c89487630c861b004d486e494888b91fa222a90cc5cd0dde1f5290bc6d709a64856225809708f5484e3898923124a23da908c6150ee61bac31b4863a07220f679181771c091f7e307886310ce1f6c3ef883511c223bc147864b09521ada3f1c7e31079483e3228837906e2454471520d849a0ad4143520b87fa192a904c25105ae0d72903c1450245480e36086b92405481628e85a6a4071dcc31b520191fa20e28ffc2150e1208628fec33f00ae47ee42e87ed91ea1fb28fcc3c908310c6e01a823503ba0802188c3110e8e0c6a8fbc51d0b5147d607880ef0ea947ce16e836a81331c1404f80990dd2020412d86cca3e300cc3b88114a3df1d343a98566a08310942179040a3db00cc0a48076a3cb195421d91e4a08f07740ff43cf808e0f3c2288416a07b1bb4374869ea07740ec8238421207940ee213842d2075479602291e4a3d7011411c8076821b03b408651e981da052408651e788aa1b328f2c219004a106a8f1c047087601da8f0d05d0e1e413a8efc36102c147760188098903f247c40f51d9808a47628edc235008a077410c4297852e475a8ecc219002201da8ebc045046e086a43ec91d10f9475627b8076838b0d740e2881990c6249440c51d38736029c0e051d183e20e0c3ee51cf8dd61dcc3e851cd86920d2c03b51cb888a01da8e4d1c90f8e24843f2886112020d54359873ea3931a9c355873f06aa471e482891510c9471607581128fbb17041f18767012e183431388d70fba470e4158889238346448dfc6b508f946f6035859891e3223435b87e111e146ee28985750aa146e638584caa36f14748c585af236b117c20c450b925e2182282c50500de142a8d9c4d1089611ea8d8c7470fa146be3a985aea35b1b2c12e825f0d3b1a742d751ab881e009a8c8c6e32321463630687690dba46328d4c6bf06d5469e16e8318a34b185431a51a388aa16b28d0c1091dcd467e1a38314a33b10fc3d6519b8a3a466622d85a6a32f116c2d751958eca1b841c287c0a32724944315191812e09da8c7c2d306a946360f88626a317116c28e85aea3131d6436f87c0a30f0b5c1ad5185879210d43b783f4a30716b43a98370a303025c0c7517f8b5a1a762918525004d1a6e34d80750d39) (ReplayFast.packedGroup 6 0x23144744841918a2102411c8c5104521ce48f88728a37247428d400b923a002a39fc90b0e7d23ce484873e913f241c39f47f192021cfa35bc8f30d6d146e44f851a80af1fc402b47ef8fde015a3f4c7e900ad1f9e3f38056a43f1bd4307921e86ab1eec1aa435d8f760d721abc7bb06ad0d6e3dd835a8f7f1ee43df47c78f721f1a3e2c7b90f8946263dc91888c47183431146258c1a1892313c60d0c4d474637191d0a36b011c8da44b3808e12ca974c04125d13fc630c8ff0a40f010c90352ad8ee24ab292ec04124b94ad630b92b49c1713ac70549b58dd226d2971c6e925c549d60239274a3ff01148ff530381b24772915c615245547e602391f88b37010c2cd5047846a411a8f4c03323d1479611d91e4821b00cc086530180fa477210ac0450429085e02282168433011410c421d808a087220dc047083510660238418882f011c20b441d808e107210dc045043507fe01a81fe813b00c404e41e78c36079a1e9c61907a5044e0198112821f00cc08740b7808202da331c6170cc5471601991c4824b010c0924129808604a2093c043024d02d602080b48163010405840b3808202ca04dc0310135027e018809e822300cc08841238086048a08ac033022918de30a86368c77185431d46618c2e198232fc6170cbd197630b865c8cb7185c32d41fd806a07f2102c0350409080601a8200840700d410143f3806e0fca1f8c03707e10fde01b83f687eb00dc1fa43f9806e0fe28cac7b9232918e630a86388c7b185431e52ef80824bba525c0351495238e37288e2a30b00dc8c252ff84d6099c6ec52fd8b8e169a3ecc45b0d99002e3ec800aa5f7033497cc42325514bc60588085010f021c366486190c224bc487879487a3106c30c83d10ea903f63aa80fd25e14bde364825f04ba1d5497ac51f0a42009a979d02f222617b488c52f18d921b1c046921ca5df035425a92e8896712cc8da52eb8e861d243d652e9810e02ca96ec041008a0aaa961c76f0d1a1eb2951c4550b5e0da436652958dba07c413847b78f6e498e0238568895f112c26884aea4733a6413f90bc8c6b1dbc8ce8634a3b31e2c2b587450f611ede3c585690ad60f4420c47b58f6a1d043db50639bfe3c740bb90329fe310e421f83d29ecf164c9514f1b82c605dc6d74f19828a050c3d84e0b8e0611442634a7394e605ec0bf8d9094e73cdc0bb8e1c9497017c00b82009467370476b8185206528062c9860893bf38b478d84a51e31276e74b912f094a44aa4dec5c107c626f24e0cfb91ec206a473449bd9e4e3fc40b58e0a936b1c0c275872e91cb1c0c27a872e8fbf1c0c34b84ef0e5101660348067006a00cc0318065154e016495786830fbe23941ba923911db0d1c18848e580b24abc3418aa7006e238c4bd8a7f0dc21d84472824f0f7227ac47687c7132b2484497886124d123b62e18a5891cb01a4033806300ca28443efc2c50e0a09641cf91d905510166553803711c600cc02c8011006a019c7b387df0ee20d1c9568311059e1d3410a83750f5e401433288e5130223b44d2839713d526064a5893f072e2542472c7b912d61b84476824f06aa2184433892f11fa24844728981132a1d843e385c3131d26064c089e314e626be30789ae93031ee430687610f8e26044d785c3149526be37e878525dd26062e189de91db1b843dc8031006e27f44c489d7140218343b0824d04121bf43c2864511be2384497892511a6248447689bd0c4125ae4b5894b127e254430786fd0f0a082412892948fbf274401b88e314fe2a9c7b392390fbe26bc4f589a5130226d24dec7c70d6e16c42248467093a27ca4dac03503e2422a4d7c9eb127e3d9c8318981872e2842491c5f71073498c49147df954e3d9c91c87b9006e238c02c801100ce0e544ed8215200a28cc4c089bd135e270430686d904a20b5c1aa82090f0a1bf443387df11fa20e44da4a3380b2019c0088aa71ece48e44ed8215200a0e543dc803711c64bc437092c3132a27f4539824d231e183c10487850dfa219c3ef88fd146620e641c88e50e060a1c9748644a5872a9c7b3923913b64bc416883950f7207c49618989049e0d54430892f25ba263a961caa71ece48e44ed92f103e2183400886e10eca01640338215072a1ee40188037049a4b0c8c78861125e234c413892125d6189c13b87c70d8616c4239849d144d4b0e0f89005006a4b0c50052f1872a418e7b39062a5df08243225239a51e26bc1c2895093ef27cc2df89f68fcb1f9443049db9ece276a831c7650f7200dc471893f12a225a48c786d9247127863a2855b0f61276e4d483950f7200dc471876513ae278c4c2918f0db2218449789210f8e17142d889db13c13d9e7b3877105ba4ab27b3c05900ce004410a9005006e238c7b3906300b2019c008821525de25ea41bc837050d4bbe01a89a513a229fc54581f104120e74830506393c626a44c2894b0db207c4126838525e209c44c2805900ce004410a803525de09f483152f18f7220c4437892d2329276e97189daa5df00d48454f6780b2019c0088215200a00dc4718f66a5db183446988430c460bcc332832f0f5d4b763b086d90c1a1ee446988431242189c17c85370f8d417e3b086d90f831ee43e04f67801e019402c8123001a018c05880670022085401a89a513a229fc4f5897b15160e140f882091ecd)) (q (ReplayFast.packedGroup 6 0x14f2a1fc0d7013d50f60a08126a8771c1c36654398c7a50de0f49190a86b0caca19c84f108550c6067809ea85f06a4731542d908e0bd2a15c775071e0b743e894298d7e0dc2457c10905e9165e2ba85130b2e1dac08488aea83715d4a0d8596a84f30848d98b00a84b0e2499e45538a26154a99ec7632679508e2ba85f2a8431b6ca024af396d6314c0f88af2a83f1b7c3e2541d81e60492a0dc5f31136231a5d7cbb709a22ebaa0cc0970321505e0f483d50c795056035810ea8271c1c3c684150cb550460f887690c45503e3b7863ca81b1dd43e8540b81ba074aa04c77507221f42a03c1f105e550161f1862695c71b7c57152f785ba4bdc8f9540386c61d52a00d22f0d991f8e053844b051e1f8c35b53ff907e216c1a053fd8b164fc29fdc78d0ea94fe62748451273b1c1c9ce53f78eee46929c8c76f27214f9e3b286e127cd22be29e88a3115d4fd637087bea7071dbc9c153f38f124faa9eec39f27b94fc63c593eaa6df1d949b74553823a15dc2a953d185ae4f429f7c5770a714fb6370838904e14fae3b883470f61155e08e83fd0aad2b8e3708ae2a4db1e1410489af24da0ca29f4c43109c54f9e1c287c6a7cb183c3c28904a7c70b741b653e187322f6a8efc6ff23bd4f7e12f836ea7bb09649cd53db870e1d943e153d9849e0dfc934428b814e1bfc14553d78252166c07a836ca7ab1fc449053d380ea01c42d0528b85660cbc94545978a26165a9e8c2d11681467e3b8919ea79f0b5c1ab53cd828a049a9e5c0d709314f26426873ea78f08e410d53c580da01c40e94b7796ee0e1c1c18afe96ef2ddc1c48ac6a4cb057c0ae836924c94f0e3f08918a78301ac28753bf82ae0d5a9dec2dd06294eee3aa82e324494ee67d2819d1d494ede0a08122a76b1bb41fa53b3849e0d629d8c70b0d994ebe2898538a75b0b743aa44e3a50a138a9d5c6d90ec21efa9d4c085016d4e9e0a68076a5fb115497e53a589d2171c30353918f124e429d1c46f274324ac9cfc813031d4e7620a84c0a7370e2c8f953998eaa4e5e1e683f0a6930e7c9a45395a55618829c9c3e30db61d9c2898539114e2284955889b0c42154433283fb0cb54e4633f922aa703170c3df522b8cb6198435c870924564e0410a538f8cca15cc3ca538d82120be29c5c1e103f94e2608483870a821f1c9c3c8a912554e1637886cca7071e2433f87ad0f5e15cc1a4855107f6196c33086b923fe4e060ee8636a6ff0f2420b537d8f82499c1ab537b82ae4c42997c5cd265d4de611d86a4a6ef06547c9537584760852205c0732316102c2c492fb0ad14dce29a8f3ca6e30fec260536f870e1f1a436c3e510da015a9b6c6eb0ee61f3a9b5c4d107c6451a9b4c91f09894d9e1a387b4a6cb4154824854b1ec94d8e3ed88ae8c6b1a4c31a53618dda0fbc8d253358dd64cd29afc08301614d763ed8910a6b7170c8bc535981e64d5e0a18122a6ab13cc304535383a247329a8c2470d3d4d3e3ad86690f2d4d3615682af04ae08629a5c14902214d2612c836aa68f07c44c05345810602da9a1d05d20aa1e4c81142bb8fde210415d5341a0b63cf40b19000a67f19a494dc6db253547268e4917ca67b1b843e3533b839a416a99cc3e322a14cde08f88010fcd4cd63b991a4a59f1e2c03885910f6a4b3c3d853338ee61bac998c5c90f9d4cbe37787cea65b020c92e532b810602ca994c6bd0f9d4c9e0798160a64b13a422884c0a6470b0c15f8076a64315cc3da5181839a460298fc621263b14e445488daa63716e498cc6df0f7d4c5e37785cb0f9d4c461289310a62b0e348e7531388b617242d3531187021f1c9338358a61f035405a530d8dde1f42985c0df03a54c26736819f1c914c1e3b687aea60b091434f52fb81e6048a97cc75d0afa1e5215ec7ef10820af2978c5690ace148409152ed8cca1882967c76f0d3d4a6e1f18620a4f31b643e352738af21e5292cc23d03f9483612286a2a413034c05a51df849a23ba261c6c30985472687e879322e946de1e4841aa31f04e48fe518780161f9a78dc5770f2926063b492ec92d726044b549e1807e4bea497c03f25f1223e225888e838b1eec0e249258f72472248fc04125e12476280929a813300c404c46358c2a18d2146c60f051924563c192589227011c8db47dd8dc61f72486c74b13c1242e0bd8f1a921305e496749078f76463a480c02d24e523f63dd927891f71be490648f5872e482246fc07d23bd192630786488c8f183c32343598f760d62310c60d0c41190e307864283eb00b40fa41f3805a07ca1f3c02f07cd0f9601783e487d300bc1f4411f8076047a085c02b021502a601c80a8841700f410543eb805e0faa46ac7bb230d100601f8400880700fc20143ff807e0ffa202c03f08091916307864490532494414480d924a2032451c9251145234649288d48fe324bc3f848ad925e237a44dc92f1159213e497884e902f24bc40b487791ea21da412c8f51049208647a8820910723d444d488191ea220a43ac90d10e9201648688048ff724343fd486f921a2202426c86f109920c64378830902b21bc40a48b391a222ca454c8d111512236468888c9037234440d481391a2204a477c8fd11dd23a647e88fa91af24544894847922a211a452c915114921ee48a88d690db21b443d48bf90da22fa44ec86d113922164368884918b) (q (ReplayFast.packedGroup 6 0x17c34f49c981b652324dcc0db0a0d24de11f8200917f1da430f82f290ef33cc67782ef193d0b566a58d590a96333a080c10105aa0bd23ffc0ed00fa48723fec6150c2e01cc038869e8fdb1114393865981c2143232bc7730fad18ce21d8a48800b00ec0028e4887d31fb42c1430f8d721afc156414385de0444719404b828a157c024c4390b3900160a1803f1d3e195c2af8ea70cb20c3c71980051d3646141e489bf0eee18bc3198eae800b0c3c7198659007e3a7c32b855f1d4e3ab42a28143007a39ec29a8937000a26e402483e90c3a0c6c73a861f05de3abc74287a72939012602185e30bc239b4751814101be01dc8f582351d0a0bbc73a40058a6a151400280030092012c1748775021629543fe87ff10ee22fc1f2858308c616e42ed85cf1d550c3e32c803f1d3e195c2af8ea7028600f473d91c5061e0c2c3b887771cea3a144df8e9b13923abc524c23b249127263c9861f14f526fe1e483f48cb300fc74f86570abe3a9c7568545028600f473d8075081a10ec21b843523b608647578ea31d3639d401085e10c3e0fa429a8e33238a527c3bb860914d90fa600280490096160c1f488771175195e32b8073024d195e32c8ea7007e3a7c01e8e7b23ca3abc0948143007e3a7c011802101d6106c71986570c661ddc1fa8e9b0a6a294c52487930c3e3a141848e748c67050c01e8e7b293a3a143c98a53139214d41778e9b1cea18cc1fa4657807e3a7c01e8e7b0cae1d043b891850ede54bc74d8e750a6a187c5244659807e3a7c01e8e7b23ca3abc0a18145087204942ce80eb0ee246143d4876f1c663a6c742831b1cea0bbc30f89be828700f473d803f1d3e32640a181450abe10e409280232952196420d456588b6131a2b1c5630aca1d520a1c03d1cf600fc74f8c990286158c2b2875529520794550821900e2048a550c03f1d3e32642b294a91d4e00f473d86552a663abc550879326ae3a120a1c03d1cf600fc74f81430cb23264530d4a90251050e753803d1cf600fc74f91b71d36050c8ed91e51cea18ec757861f149229842bb8a7a82874794a9c81430f6954e609291e500421ed4a9bc239043154d6075813f024954ce32a86590f5954c60ee81fcaa5f080418d82410cb954b6171825d06d554ae33193750cb554a631e824123493efe7df8dd102d63b9aa93c15f27bd531e3ad94c6aa4b037c07083bca797037c9e555238dd213fc06b849aaa4303449af551f8e4a1c7c366551d88aa171c2d552238ea6488aa8dc731076a1ed2a8cd1cd00ee1a643da551787c6538aa87c58b0f16543c2818501239a1ec43da87450d0612cc2b3550f8d861af4304872f0e52073ca87551588a213ac9ce52f78f1a4bdaa89c7010d061ca2a88c6e7281b0e3ca06550f8d2e49ea399d27b0e631ccc35c8730aa1b1ba427d8728922b183c48a550b8eda495aa84c1410249541e3df935d0f29541620a941329ee15c433192070476008410a55038eda4c5aa75d4eb0e2154060a18126a9ff22b449054fd925223a438854fb80d6048a911c5af08c2488aa7cc51d0acd53de20a878d0acd53d63388794a6e745549b99174a9e7116c26053d7a7ae53c608e8f86a9df53143ca54ed908a2442a75c8d711f153a633e87010e51539e2c68608a9cb162c3d854e38c4211d4a70c88d11b546761fc84412339537e1208204a9bb11041fc54db865e15cc3d854d987221f4aa6bc24f06a953563779408a49b13a492654d388be0fcaa68c74d0625532e16e94caa99f1154919849d092a036c8ee54cd82ba532e8d383130292043aa64c8d111ed531e3388620a98b23444885395a72a245aa61c83111fd53063338620a97f1d941bd87c0a97b14743aa54bb8b6a1d8c3df54b5a96a481aa5cc69900b201daa5bc5050a1e035426554b581ea03dca5952cb81be4b2aa59c7a50f3e1d52090c02100360484a2854b1a3ea527aa57c2ef03e552b620d8417079e50eaa55c125295303dc07a8754a94f01ec06791dc8427095c1098709055152960b093dd0161528e29a849f81ce042a24bc49f0d7a125aa50c2e304ba0dc2a4fc147021d52760a182390699526e315848907e51c6e390871b0d99526643983eb0c3a0812a4bc7ab088e1a84a40863ca8e711043749472a9031eaca4094958dca1a82a49c5f90e5d13263bb863c8987130c26442b98fde210415c54918bda45d2a47c0e10a1d5236247850ea917036c286548988761072a43c6b90d86126aa42c54f1f4d520e387917c87cf199c1f354818f561a8aa3fc0f3240d51f6a25810f0b421dc48fa52138da6484aa3dc4270fd50ede1a183b6a8f31dd43eb5477848e111c3d586a4a8eb49ac44f54738c560fcaa38c63107e951be07c8754a8db08d410a546b8a8a1662a34c0ed021d519e3d5834ca8cb01f404d407980f202a2a31c07b019e02caa30c23d0401484e90987bea8bf08fc0ff5229806e48a2a2ec51d0ad5516e4518910a223445c88885e5204d51663f8890ea8af0b5c4924d53a54e1882462c42f1aa519ee3f788c50cf5515637087630f811d7e3af8b7b0ed630fa3afc75d0ebe2d82a29d35d0f85514697a856aa7131d949c4544f8e9a1d4c2b551b7886a46da8e9c39b04a2474c40c8358a89b0c8c147544b82960452a24c14f0b3201bc0e95447812e064a9c1d38318d551161728370a88715d408494418a26) (ReplayFast.packedGroup 6 0x7f2b2dcdfb1fc2532e03e809ca8bf0b74a6580ed234e517c18a54cb85ba532c0ff8071047e043c18a485584a20b5c1048329050e480442a54d18e825342b2cc3991729595e3328712acab09648f95653a68a02dc0428370aca35404093813f0629593e1598730ac9b1b643b08622a44f1d4c17092270b5d592e2308026ac93148c22f85a6a3ab13f48ea5647932a1f02b22c703098d20de10488372c6555063dd9540ac8719a44d756418876105ab1fc51d25f958f637c8c3cac77025c1c18dd0aac31b4433395612c6558e61c2824d056a4654b1bd2952c6b20c449652998a024a62b19c667135d58c61698379277d535e169837729ad30c63388c308fc71bfc3f15619848a5862a5cc6972971000601f80008b2f16dc2cb51818b7646021e8c04707a1223e36a888eac5f01aca3453af8ec64eba090c0650241525e12394968aa71e1c2a952cf80e64b3aafec43d2bf921460218850880310b420042178476085a8b2c45f22c94b2e0a392caa94704cca5154af845652baa40c44729014d3e3be934eac1f10ecb07549b888a526a25bc43b096d561611f9584a8cf091ca335531888254c2ad4c23b2b51531e36894c6922b1bec48a54e98dca53a203cc0bb00f150962e19424ac2f08f40ff4ae38da62b8a47ac7bb11e9033e0679616937f051ca3440058072001221ac435137d58b621f8aa0a6ff10d49bf44b3886e12ca8fcc43523f1411e01a90469d0706740d08e82abe70b84af9562b925a1f0a9b0c68f26c158a6ace865aac4f123c3975625888e168293ec24324f9588e22287272c4309143524d7b829235eab0fc42f019a1f9ab0ec0db013d586e221859cac3349ec3514d7b9af60c22b0bc07b28c6585638580b0ac271c2c9af46618f1a19829fbc1fd27ee07fab08c76f0c6d583e32a8418ac1b1af4263560b8e161312b04c0d92601581e069935eac0b1b1436584caac07036c2479464ac031c3428455ff80320fd2adbc14b2b6e043aafec03701b6122c03b801907e557ee3c58570a39709148e555f98116022436655f781c2091439382ccabeb037c28744b78c9a12dc20c55f385be009aa36c02503fd07760ee946cabe3035428355ef8e061144af6c6e90d9957aea9782f4abd31a74946c15d004d21460a0928c865b0b5c196885106a9579e37484511c16579614a80d3123d4ebe2df93aeabc7112c23a55e18f321ce429c55df8eda4cbaaeed36f05a24f52aedc7450e961ec2486c5690f1624342b342af886e1062153c2af0d8a0a9a32bc6eb0cad5736ae68c2f2b9a170c62e55d9a602126aaebc2dd0716467aaeac6830f694ed69da849aab9b16dcae655d382824beaa60c6d12981574630c861500e60fd2ae7c0d1265557362de8c40a4ef0b1493b55cb8e821d3418a55c9828e043ca3480f10b59459600f80230a4605842d6515d81ae4c025f3c5c50b862f9a752cea522ca12948ae55c7a3ba125aae2c7010cb5570e92588bb0b0d570626191b72b3a0f3c38384c6ab7f0fc4ace83cb098156f63728636a8df03eca3755bb878a5662adcc02f0852492aadbc015001e052c2218076ab6b10e403b55b38f1646f2ad8c4370972105aaa7c0db2a9d56be1778340ab5b17ec327c14f0b41085e32782170e0a1a8aad5c01b23b9519e0a89466ab53195410c55a788820fd2ad2c43b0835568e248809aab4305443d584470b39567e06b809aab3b0f2421a83f0ab3710fc2cc559988460ffaacbc24700ed565642f8808ab2710e420b55918482478aac7c0ed2ac951ee01f947aab1b003c00a8076801b00340098076ab1356240874309a3ea043a17ec30905fa1d52ac5c06b00de1682ac4d1f123e9561e3c587890835561617e8200ab0713cc7b355818e0e1972abfc303269555f618191e8810301fc04086ccaa6318c41f95471888251c211ac2352a6110061e28641080155ee0a2941caaf300c406b8076aaef12d425d86ccaaeb10841e283ff07ca21cc43f55738eb21f02ab8c3cd07ed12fe37292b6897b12f425f86cc852b0a5414f86ccaadf020404d556d80d601cc28686e90a0d09e603880730caa1a8a137c26f0d5609e2ab5c43b0caa46d2ab4c03d2acf1fbc42f833aaacb052c08751bd80de46f2440c247047e18da000c881249600041ff51cb81c2472aab1c43d090e0fc26bdc30b14a524264848d7b02ce3612ab0c6232abf2344470555d81064872aa6cce50bda338a95ccca11a12349c1788ca6992f02f464b4c318cde30c25fec66717f93446aa692b91a21556e067807b01615566693817d1901555e925879310ba0d02a30c6150c365182aaac14b0b41554e09f955181d6043a650d55119520bac650555185da0bbc685554f891e026aaa6c22d044e3412687c02f005a343aaa5c0c30196321aaa4c49107ed348e18389369a3b1d0c3e84d159a2a348c1118d1c9a2b08c41138d14aa8f32c42f68cacaa8b054421c85a0aa871c9c9a8554191de219c1ad553f828e0452a9ec3572a770634a9cc81310d130e661a8667187154ce0768112926f185430d8936aa5f142c421549d885e4c7aa46c01b01354c7e06482bca4931d243a7856aa3d7359c6af87931a553a9e22386a09ab3185430d82410401333e36d83e3263d2a8630a861907e929ee6af8d570bda340a536c48714ab10f41f947ff80661ffa529c1490229292630a861700c2)))) (q (q (ReplayFast.packedGroup 6 0x5032b4ec44b2d394cfe3ae933eaf1f1e3420a94f728fe15c2bc6c23b04355e2e10496d8af1319bc3215787858a26d2b88c75d0a265c42bc2c6170d36359abc1c6d1056a504495fd2bf25295bfe28996feaf0301f4acf56e791ae22943ae85432dce1e52b7ec7f11142243cb7e577f83e2504446cc8d905f15df656a91d1175502661628705255e1cbcad384ff01321272a97c2d3049e07c41ad952f05f15dee04b83e30dba4aac445882d253611fcb5186652c9f1334b274ee783e20e0c77357798dce502430e976d2eef172cb9bd73715ed22ae16292448f37025c3ae853d114e22ac454882d102a24648c896a3032607a415981c70c6e0efc332832f0f355dd63bf9286aee715dc289875d114a235c29f96e71e355dc6afc8160a50f1d7428985770fe24a1abb7c2b50e255db637387d4aed70d6cbb4c50b11a55d9e33e872aaecb310c60b85d7222d4fb637f844b11d5414e2e182b315ee1b84a128929124e20b445296a327da09d429e853917e607a4047817701fe0f5422a86e909920c4424c8c5507661c9c30f9052aec70dfc47e933cad9f14f4b6782f4aec30b14153575f8eba16043cc8139026206fabadc1092eb55d7637291a4aeab170cbaa575b924e229429e564bac92592c2d3538fa8264e3ca7b56ad8c1e5ab2bacc66928215d5e2b595450ae131463388c50aeab0e043e1575388aa4812a2ac37f28a95d4649393aaacd307f4b319668ae9f0344059574d8e8618548238312ae7f5cfc5a3574b8b7e4c62ba4d6ab244d5d1ea6e83f9087a1cb2ba2c7730c6d5d0e454882eae83025c6f3573f96d6134c5a7573dac3a5a24397573b8dce1f3ab23c24f2c8d23f693388fcad035c14b40573985fe1d52b9bcbf318aa47445b75735806a00cc18c573382aa462aa02c32f07c61d7443d88a5280a4a6c0f48793062203fc2a157318e7a0d52b14c7010cfa58a48d2572f815a0a9ab96d4dd07f210f4394572b9e7645cc29a9150ae533a340d2902ea46b1c1491a5727a232443429a8f14ae4b579c4da572382be057490e56cbabf25b2ab90d0fb14a63ceab8fd0591e7605dc70f571daa5e58c2b8dd11f1d1a06dc7c657198a4a0582b8bc3650d995c56275845109315c4e21e83f89b47060c6d1552bacf654aab85d70b0bed5adeb1284472d6d5c463bf970fa8b23c6ab86c43f07f123c647895e2ae1723a446657098ee61bac31e57078b6615f43ae96c10ce24c749558739122e1e52b82c037006a18f2b40d6812d514c763ae83e3263a5b02944c75d114a235c3ce87990cca1ce494491a4ad63144cb58570389f61ba42e3845509355ad612696b512515c063ca85310c415bfe2bb96fd9e365beeb738538adf319a45ff56f7909a24b2b7ac08101395bceace91a4924b0b5c3b18924ade310ccae1522785be489ab59c7630f72144cb5949258a262492a2ec58b0f165172b77c6ed093159763b7965caddb0f8caf156eb82122742b74c70b098d5b9e33283d523495b9657c866715f95b8e3c4865aadc304dc29e56df8e8e1d343d949258f0e2492b6ec7950a52531ab6dc045008e198aa2bc78128ad5b6637a866f0efa1912b6bc6ad08f55b56015802f0a815b4e3768638ad67183cb59548d80d652328fad1f502255b4622d85aaad9f22a442556cd89a6578ab65d46f02c15b2636e8620ad8f1df432156c58a725b0e45488f2ad5b1bec4754f1b8eba3c6a781c75d1e054fbe28993ee92371d7448d82f50a6614dcb56879c92371d74424884d2556246ca6385310f391f6638587d8ad830f8ca63545b89920f54a2d56bf82aa16aab5ec01b021d5aee38584c0a8b71d7431b83170cca03fca2d4f1b8efe3c6aa61d4c30e2d5ae603996b780e21a92b5ac82d04e9516ea2d853ea993134c38850e38dee19c436883e309a6531ca6487109e23438c5298f10ad671e0c48256b18aee14f2b57c43f07e15a562289694ad5b5314a6356a989925aa431b56ab803e008c0b056a988820fc2b53c781174d479e37491e6ad4b1e3495a56a3812e1b8c13a56a1889611f26f0cef91f8e05ac6f050299e2237dc0bb9028ad3f15dc627569d8dc623bab4dce27036e3ac2733cf5f036e399a7abce611eae06dc81550218306061481449e1894627827c1ce5f1f163a0e0d28e3c9cbf06840ce8e8a9c7738ec8108f55036e397a71dce831f06069471d4d999b32060cb4cceb11dc606dc7134d999b9a35b40db8d98ad2f0524a34523b8dee48eab4ac4e9098d5a4e12c836ead2346b4911837098db19c4636568f8f1615aab46c08101355a2e3f888d2ad13036404f56878d721b0c24a43cb87960fdab42c43f07e95a0e3c4865cad0307e4013567facba598c1f8567d87960fc2831c08126053f4602b889d09c128ce8318a3302f605fc6c34f038efe15dc3cc4deb9e063f440b58deaacf7011c2098026acf301d42ce56778cce31c2b3ac2a9054e1c2c99553698d8a1b243659368824b051409256738cde3182b38d59d234a10eca94545ba8b61e5291ed23d0d9616aab37c10916f159b630a86cd08b61154230845f2cda0fc411a863cacdb0aa492e82b08ca708d43298636a3df47bcb35d2070ae1480e3b986eb2cc6483492c9202acd31a8c31b566787e254a6a9486a32349599611a82172405598eb2e8075088207f431b56618dae09d2b2fd1ad24460dcab2ec63d2a52) (ReplayFast.packedGroup 6 0x1d74306972c9cef235c3ae860d2d391f5e1c0945681331f5c73b931517a20b5c3eb8e770dd602641ca875d28123c448e74f8981fe0c42788c37516de2bdc19981092bd6535a73bc7d701321d743c88f11073e317459485c31cee3164b7e86d30eee0b741c587bf125249acbc58c572efa15bc62196510aee04747d34e7781323c4462e87d70f020e543ae87911cee49442b78c430aee04747c48b6f06660b44a1a90529f130e7c594838b1f1139de04c839f16521e041ca86c50e021c0c62b82091cee2dbc19982d120a650cc1944e779652305c053877705ba0e2c1b89653299a077473b838915ed49463eb86e50a3a02647888a710fae1854b7e877705ba0e2c91992a32f36173c0ae96492d01414e3ae97b29e2302641ca97988faf02643eb90530dce1bbc788839f18aa31645f9973716521704aaf877505ba4c72788c7d720a61bbc3738099072a2f4462a8c5915ee0b5c78850538fae0264bde839f1652315462e85c324a21ba4b9b82dd071648cc829525198ba1d7462c86f90ce25b72829cc5d0dd22bdc04e85cf24a22fca3ebd0532eca0e3462a87d72eee1f523ebc099073e2ca41c6877505ba4c343eb925717e616c462c955f263b4c74bbe8c56aecb414c04c83950eba2f4462a82d72ef22dbc19981092ec95de604c83950eea0e44986977918b23c4457b50538eba414cbd6576586f257acb1850538eba026482997bd073e2ca462a8c5d18b219c42e186f92dbb484c15a8af6ad3b5b74482505381321d743c897bd073e0e2c5948c5518ba5f24b4e856f188615dc08e8f8995ee310c2898c5d0b860e241269765222a3e242e7950120a626d2be4c70118ae590c47087db284a2bdab4ed7bd18aa317457b80990f7218341cf8b29284a24a4935964318ae2ca412686170a3a5e3c60b86ff2d3a4a8c5f957bd81320e543ae8bd118aa5ef462e57c782ae4df2be2c24d056a09cabbec61727f52f2ebbe8bcaaf87170c9d557c186660bd6084837905e95efe12882d70f021d74289890510ca23d41aa817502da4a1abdec2d70702055c36c937caabf590caaf933eaf771c0cb9257b981ea04a2bb3d76706a95ede1bf93d92ecf499c3e3570f8e025d9a9eacd5d27a95ac63078c56a98f1d741f194c6acdb1b4c3dc875d0f7e5ed449489272556235cb6e5669908e0bcab32c7770f35026604c8b9ca81b1d74b5852038da61efa04cd7b716de0264b87838d0f222bdca06810907063c2c1ce8b2926921d1c92b930d24065cdab31c06b0599533616e94cca4071dcc1c6952d0dd6598c12c92372cda1c2490196652cd201b4b3a57b781320e3cb8757b58c1a4f549d557b386660b441c388aeaf63103c1e957af85ca05741b657ad98ba31545b786d90b860ccc1688387021250b6a16936eae1f5c3cb7e57a9829a074a9d4d3a9014e3a1ab87c09907164f7462e8b2915ee0e241ce9108adfb1d7462e8b6f0b860ccc16893db02120e1ca16d42d124d2e6e2d0856c9237173c2d3409981322e723cdc5770eba5bf204ccb9b12361bac3b9878117a2026462185130aee473c9b69409262e0dd42d88af716de2fcc12781090f3502665cd891b01323164375877317a20b5c3ae91cf26da502498b83750b622bdc5b78bf3049e0ccc08482f51092210c445850b242e5ebc46a522ba34a5674915531d98862fcc28985772639246e48d97a917a20b5c3c087bb0eba3154621860d0ce2144cb87491baf522f4416b8b9b0eba315436886712f5a246c2d885cb17e65b0446988db0a16223457b824f06fa485c1ad97afae66305abd6c37507222bdcb148b6e9e23093c5f9837d2d825da41aa491baf522f4416b8b9b2336315460b867121c62fcc986877516de0ccc1bc810912363c42bd4c09918b15cb6b4596c0a7f714749fd562982125dfa91fc4550b9648fc9864099973a1d745cd8bd12c520264373940916de0cccbd691cf2e5a0dd459482d7072e241cbd48864af5b2f443ae8b9b2c521b9ca049736ae5b1dcc37394090e0a4abcb96868f0a4659b412b967eaf53211c457572d8ee61b9ca0482c50e0a4abc39797950d1e4bbcb3685af04ae5aacb3f56f38412219442983288ca71474bcf409997362e743c087010dce50245e8875d0f2202642b78c430a2615dcb14865317e60b5c3dd8c552e5a18341f187f12246234c1cb929b1652199495756298dce50245b784550b964c5cbb6936d0e8a0dd462a85ad15ee055432fc1092a5d026637394090f1a026432f96292e6d197e28e97a88ca71dcc33e96290ca65bcc32f57ab88aa172c91f9316af531c0430b84550b96479c2d6808904c25e9e010816081331b9ca0482c50e021cbc95786872f4e1b9c95786850e020b14397978f0132141abd3c06b01be0d341df40998e020b14bb386170dce11542e5916501315e960a29624af3f11542e585a6ac531b9c3b99628af1f1474bc7918a97372e6cbcf8bd0af471b9433e92aeaf4307a413b579f87322e72923c4eb248d5e6e28e85af2f3e47da5cdcbd12f325e6c5cd579997a25e6462e579f88aa173abcec5c307022492bcdcb9d2f331d7416b83812eaa248428593beaf2f4abcbcac2a704764d32bb3c6e52ecd5e4e2228506af2309449f656dd8eba19c4b6e452d8a5a531aa77c24f06fe51549338354a98f19c4a7794c6a81b54cc08982e506d90e3e1c791f30d7e)) (q (ReplayFast.packedGroup 6 0x31a43bb8157039a49a4432886911ae4a243f0881325f20cdc19a85f30bee063c2ea80c727d14dc61298aa51552118c2be80a30e1a1d743c08157039a49a4432886911ae1f8440992f90f3217cc2fb818f0cea19cc19b935d8baa031c271522b8dc25eda816c3e3300d224e33e863884a7028c12985b10b8216dc928963f240a47dc23a936d07960ba408494ed2a6614c62988f2a84a7028c373875d0f020b5c3dd8253013215f4a7688930ee6473c98b837508ea5024565902782ae4efc642d5392301224e3dd82d70f021d740518253013215f4a7686e70a3a50245b98acb02ae093c1be835b10ce5decbcf8b4a84a71b9cb1f85c9240a47dc9b687cf07961dd48a8953304a5218637394091596093c8e78375255e5d1458881e9258e19de3f29190895f19a499f94c525f111d637394091695094e79d81090a6a14bcbf540a38146094c1ebc5c30b8216dcbfe8c0484a71d7408d875d01460f5c12980990afa07342578c712f1e309426b85f708ea2322257c7810cde4be44888475a3264efc1be8b0687bb48c4ad6435d8cd24d72129c0a30a3a1d741a7963f07ba11d4129861506ba5e3c08d8aa71556309425783992e3a134c5be877730064fec170922702c2592c04185fb0bf2413c8b681a51d4512be3c6851d0ace1034023856b2f1e185436a82d7154e30941cc81572e3a1bdc22584d316fa1ddcc0193fb295259ec5839227024601f4127837d012e01acaa0850919090d761ee84750daa028c3ae878106ba055c33b84af18e24efc3378860895f0d7436a875d095e19de3ae82d707324df2257cc71095e2c1a32fc51d08b6466ca7b85f92739194eb7b9052895f0b5c3dd824f012e0d6c432886927ca204c295819086bb0df41c08b0684a70f7423a86d501461d743c0835d298e1604129435d85ae31a412ac38107325f1a129c6d50eba1e0416b87bb2cda19c4b608f1115522a94469887b2556145c28a839902ae142c47c891706ba1e5c357825504a60cd4005961e88eb58fc051875d023630121eec0a30eba0f5e63a811b87025d5449080a58a164efa051c75d014616c42e085b724a258fc8fb924126da05541ba839117f62b9432f8b4a814750dc3c082d70f760d3cbed80990afa53b432990270daa1364a7580a30ee61bac44a8b75039a1e34bc7922b0bee2d5433298011199028e3c084d90daa53ac2be94c705ae29f45408c610732055c0e6978f0bee306c46688cb1192231c37b85d50896222c44988e911ae464c40b84af08ea1c44baf835d037e029405183dd07ae19dc129811b230d409ea1b834f0f760b5c3c097db013215f4a768653169607341c8877526e22fec375902717ca135c2fb88c923264efc1be8ae4a04f1e441a7918b2f1e5aac5ff966715ca19bc039923106fa409cb12902ca6e30e642be878105ae1b4433894f52fea245c46b845b2f1e49acbf98bff2d3a133437a86430e164dc2c02c3f907a551e61c89478afb71d74b1f85c922ca47dc920936d07ee0e448a895331e76042429785352fcd50dea1b85c10b6e5ff46005437b00a02642be94ed16f20e443ba930d0f025f6c63186eb286e6022bedc57d29da2de43ba930d18021d743c086db2fb62194c04d3bf06fa2c02478c44b11e150de600886710ca20b494496e7065e03fc5808311049e0df4a1b580789a2578ac02d63f0b925924600936d07ee4ce463158038eee0b7c9fd580191d25feabfac57d0da219c4a6394f52fea2f92bffc06b0a115ff6b1f9250a9d71bd433794eaa77f0b5c1cc93bea9db1d743c083332f6653b43cc57fb8dee135c38857f9872e2c4244ac6eb281120ee44a883a8a5b1d742969458a6bb4d7497c57f7a75653fcb2157f591ae135cbf9c8f9119621942f787110bee1abc0cd835cadf71bac3b9857d0eba229446b96faa9d753ac97c54538f020ccc1bd94530f315fc63cc833316f94b1e16b92c6afdf1efc98c86d318015fb63f8891111425beeb7d92f8afd72dcc3098b4aafd31d74338861318015f9e5bc8b7328b31834a2c94f4afcb09441aa523b8daa48eabe4c78d2f915f8e0aa85aeafb716cc46b97daa8031c0ca0056ff865e0d0c1a296feafc30f5431357df8eea1f4abeec75b05ae0ccc0f894d706ee59a443257db8afa50143cc57d9a82e4642a7ac75b29e95f5e26c85f702fa11eabeac665062a1d3491557d389e218241e092d50e621af4be9578baf160f02be9d39d2903091ca4057d18eb61b6c3114ac786fa0de4563577989f65de2be7c70505555f3636582aaaf9717245ac57c9882a15c2923c703248d5f0637392aeaf7b13c4303571dae3a5ece3ae82d72f815eb678a8ee502ce05f476794651b295b762e396dcaf331af4361872aa73f4e7c434561b80da01ac1a654338b8e4bf4b0d86050e8a1d4ca19578b8e62568430457798dd222aab0dc6052c36181abbbc1711b9d5d961d083bcadff5bfc3cb573787420ee2b0fc7130e22587c3ca572d89f61cc2a3ac60f28ea26bab7fc66525321cc2b7ec6850f1a1c04206865aadbb13ec30356c5858a0e82309c60d07c65b1216cc61305b21fc21f6c6ed24420fb401345538aa63112b4ecb1d2f162ffab40c78d0ad557ae1fd8568a86b1bb43bb931ca8670d140a5831487db0fb424a537b82ae064298ec75d2dfd4a8e1c1824d056a5a8a928c09917393e9e2e1937a9e23) (q (ReplayFast.packedGroup 6 0x26608181fb01321eec16b87810146149c29583330a5b17045a5452b8aee144c3ae87911e0624444818d291aba0544b3c834c82b71d1497e40998206026429385770206056c2e1852a82b7149c2bb94ed020616c49b685270aee144c0fd875d0f020b5c3dd93712fce1834bbc815b1621149e0fd80a316ca040c2d8875d0f020b5c3dd85c32f6653b462788430a4e4db43f8860d188914ae0fd94ed16f90f5e1bb8b0683f7040c0fd835d8b62170c2e08f11180907ee08185c303f502662db809883f7040ca6a85b724a2028c62785770a262aac55385b10f020b5c97e951d0e8a05542958c690dda14b463a835d0dda4bf43a9951d08aa1e44a1983d7039e07440fd91d52bb114b6376951d08aa5b7427d81d12bb114ae0518c4f0aee144c081875d0f020b5c3dd860d0a5a241463a88652ef223d4599435d86ea2c1c36b835c87af1ddca2d969706310d7612785b724a24bf4a8e875302aa0d6c4338865105a235cbb98f0301fe061419797a1062d0cde2e9811d1f490b6603997fe82b70e5cbdf411b847a0f02081c75d0236028c081851306ba0cdc627857d0a561b9ca04925116ca1724199972082070d74386875d0f020b5c3dd879b07ae5ed4a299755124e248445288d7120a4f9428582d92daa14f429c87990f2a1acc30883d5085a0cd4332867911ce056c37291a50eee274c081415b9502040e1c0810306b6056c00543d78f360f5c1ae875d0f020b5c3dd83370fae301435894ed0c261acc3078b7d18d231c43bb86e50cfa18dc8d28b0703d20f541be91912e8614e23ebc79b01461e443eb8d5d1ac217242b747d786ba1b9ca04879b07ae1d743c082d70f761fc4b8888430cca5ecc23a88612fd50cde0518c4f29da1b9c19b479b86ba028c3ae878105ae1eec2bb879b189e5ed4baa8381188a249ca2b93e5072e311cbd18b268f370d742be9251014615dc373940916ca0ccc08485c92e411ac61ae875d0f021eec2bb82d707ae30143098c690dca240c3cd89110eee5fc21ebc0a30eba1e043c882d70f760f5c35887d70ade34d23ebc75d0d621e043dd82d72eaa249c48285c71ac11ac63eb86b107ae0d7405187810f220b5ca768b7d1aaa02642b78d5d0dd21d743dd89050fe25c4446588a10cca14e41ea84551fb6126488a8c710cd2599463451158c2e1c04831872c9fb7133427585ef0ba230926aac35d0f765de459983970b8e3584bdf47d787ae028c3c887d70ade172c8b947d786ba1ba4a04875d0f020b5c3dd9779243217341ba8d61120a1fc44328843258e5ecc58846b187ae0d7437480a30eba1e043c882d70f7653b45b286b10ade50246aa46b18dd25de4a048b27189e0e5c3eb43d78afa15dc928926907ad0d7605187810f220b5c1ae80990ade15f4358851329da2d947ed91150b9e45ca88ac6b10a26028c1ae80990afa53b45b2878118920b5c7ed8beb298e31143bb86d509b253ac62386eb0722445446b92892dce4be419780ff2fa944566248beb09b2232c888c1cd0bed3f6e624857d0f2215bc3ae94d5189e5d54b36838122e6249c4908c4511ae142c376877725f25b9c5788665049e46941ad849102d6386a554c6ef28f11ac63ae878105ae1eec55489050d62249cbaa4aa986ba02642be8791014615bc6ae46b18d620d7404c857d0eba1e0416b87bb120a240c3f897111056244445086650f3214e419983d51fb631d45be945918d24df4376877715513f6e1ae80990afa1d743c087bb05ae240c48887990666241446586b1250e5c443c880a30ade4c74bf48fdb0ee61bac5544fdb97f65f9c63184d9072217dc0e3816302ee05e48888fdb1bea580c88a531d85ae1d743dd87810fe2228448189110d620d7404c86ef273a1dcc98e539d8afa1d743c089110f320ccc16b87bb29aa5f9a358c35d013215f43c880a30ade1d743c082d70f763124a768b650d6235566278d35a7aa5d52358c7bb0eba15f4a2c8c450eee1bacb7d839128f2222446585cb17d61b5455486b12fae34d2554c57d0eba240cbf6435d81461d741ae85110a262aa408d8c4e9553028c62485c926264db460a8c4521c60e645f5971d29aa2d921aec75d06ba2aa4bf78d419242142c646c381277d2aa61ae80a30f020b5c3dd8aa90aee4e743078d610b9231d46028c711aba17e46aa84d3184a116c3838565098250c4ace8c8d08de35029cec7bb05ae1e04051835d155215dc3ae890512061fc4b88882b1222228433297e91e0614e419983d526fa17249b8537d98ea30146348b7d0daa1ddc583863b049e025c1be97a0a6e34db45b98f118eea5362554cc4f18922fac2e48f1126da31121aec75d0f020b5c3dd85c715520d74baa52698eba0e041cc94569553171c6b083d70aee1d743c082d70f76240c3f8891111423c0c1998aa918ea2df4a2c943518d12aa62e394d526da5f9a1ebc5c701461d743c082d70f76313ca6a8d6116ca1fc442197b286bb249c6b08904866f50245b2425386ba4eaa052c6eb2e09028e12983d70eba046c051825316fa0de4bd980a51085028e3ae811b04a6028c3ae8781069e2a9c5558b07049e0df419b8c05012e055c9df886710ca21a4416977b11ae204cb51919118d246040c882b303d21b943bb925101fe5bfcb549749062d0cde1298b0706fa093c5528aa901461c343c084632c7e1ba404c857d26e2) (ReplayFast.packedGroup 6 0x2b94b7d838909424f749cd838b27522c72b7fc83927555beeb7d93dd16395bee1ce8b8c97034f745c08bd6970b1604083854297032e14b7d8b809c7b118c1f18e3cadf7504ca7b865f2f4a5f229d7c577270f0f8c69a9387275d5bceb34833aadb34a9c69a558d8b624eaaa64c6712991105638587770ee21d143a096db29ee1054a0985890b1a198caf1823b001e56343529299015a130ab6bc703098159b613b80c504e159a633a822b2c99550637487430e821c0495a91e728661cb2a75c57d24a1383604b83f71c1935768cb845b29d63572a82d7012755510620784c0a6d31d143a08566a347116c6ae4acf86fa2b3a0e0c77103822c1271ec5cf22a1070671e96690ee230fc0e186d9297607043b8936918061d141474e898aea51020e0c1c107aa24ac40987e12a0a1dc49b48c030dd238f4b348c3f0b6a055422a8389039a06340c78535011e34a424c8c23099a17542f84817849e23520e0c7710eae38f4b3489292556070c36c86210cca2484a82936918061ba43a38745248e4abc6118b310baa029c0e0815523460e240ab8bdf0716594c1b88e890d8a121c39441c18ee238f40e08ba486b30e6c1ac41c1902e0e740e681c0a6d31dc461f81c307c6118c71e96690b6a176c36c87750eae34d4494892711162294816966518464acc6264e3d8ee238f458251bf8b7e5094b3689289c7b59a43b88e3d18060e248df4e3d8ee238f45824fa78b8e125271ec77118b65414bbc8b3126d2308cb3487471f4e2f7c1c59653014e0e245d287452c7e5504626859b023a38f27d3c77118b65414bbc8b31187e070c7d39668a6d35de427d86e90eee1d0c38195ef136a0b2c9b4843520c634a2b66c26d22195aa626682c50e615a760508d5c84cb1ad4132567981b25192b36c3892ef559ae22485aea37f070cb3486d90ee230fc2e187570f8e24a4445950507c62c14bbd8097237d59161f186db0b665912b34c7750ee231dab33c6a10e61599628985750a71591626888f09043208442e55e38e8a1d04b358566abbb136c23f80c50e2d565e04b8e10aa5720e4a114fa78db20e6c3ab8fa6aa0b1dc4a828bdf0eea31dc61f8c730386170c9d58929125649ac3f0952b18b60734a118c4d27ba2cc45d2963318de5e3c61185d509ae4982a95c74525fa1dc461f81c318060f8c3ba8c770b7e31cc36887770e8a1d0469a89292556222c54096cd0cca199c6118c6f08b61c1c32d9413086a31342d78ba50b3604747cb55058ee21dd463b83810ee231cc3b8877518ee30fc2e187710eae070c3ba8c770da21f1c490850b29e34efc5d254ed8b7e2a0495387c6a9d753ac0e8935e91fb50940ab88fc83871dc40e1877718cd070e3bb81c3186d513638291e6a71f1d5c3a2938e95074d5cacb48c78da652ea147c4550b5d070e14794ed0eee1d5ca78839529b22a0c92885b50afa4f7459581cd289a17cc0e188c6a89b1d143a085d50ba6306c62285538e0e54120e1c89b102e20cc928857d0b6a2e7c3c085530be65e3c46588c91836235c3ed86ff014e1e64a5d81c30d565132541c74525fa1ddca7694d907162a0c0aa8bfb15f2025c1c4965a95071ddca6c838b29b22a0c53f9690a9e30a3ca7687770e8e1d04a958bd527360e2c1b686c529e154ae3bb834f29b153c657c939b04be0e2ca9693dd165629fcbd78b9f2a560e741c48c450b3653c2a9cc7230d9953d61c593dd0e020f040e881cf2d2251a418881dd0cba198c34391e2895300ac0178542851f57741ca953929da1ddc3ab8c61173e08242e194f518c62be410486fd0efa183c3dc86e1049a5094494920124d623bc147864b0892028425483fb18361c0c26555ddabba0e2ca9c827b29da1ddca9695e3043a2e7c57c8209071242caaf1c77718c157763bb94d8abb317cc2f781390196559aacbd553062156161c5836caa731ddca9c8b2aaad31ba491a55398eee54e2aa0c5c7234554e69ee94d8a9ff1df4369866f2a0d53d636996d929fe1efaa76c7770eea31a2a75c4f11aba581cbe9978aa9b32e7c04c8bd498731bdc37c8b20986330c461c4c658cde199c63254c780e601c434f87b4a98b1a34398426584ca11f2998c76d266151e60419326a8b710e420d54238ba6508aa2cc08302c1515e2229596a8a73ab40ce8faca873229c445882d08fe11ec1ea86b5287150de0f49210a86b11149a85433846e078c1488214a843168c3aa5411824e048c3c594a8a497109492553fb8eda1f3a9f4d0db1df614d486a5395a69e19a49ca53d5828e04329d8c2e506e54e76159826ea387025c37191c2a6fb0274a65825f06e14dc60e68dbea63b0e0c3eb52c5a7ce0e140f89669124d4a6e12c93b0a50f5b5c3885269ac9a4a9c9d551838af217442f791830f29445690882350cb9408636e97589fb71854bc24fa58ea25d326b0c177204135762789644824301740904d558ece508269ac7632e9534a6374971495031d9c94d4a738dba5042492c6e72811240e0f0958491eb1d94aee48e7805a55a2430c6650cd2196c63847d78dba50440f892c48f3719a463146b387c622ac95784cd0cca578ca70929a8d631b6c816467986f20df4565461194e6415c77181851b9914ae16b96f3258d149e2df892483f71e3438094130e561ca432d82cb081a141a081c4430a0d028e27d849b092e521c22995a72a19))))) (q (q (q (ReplayFast.packedGroup 6 0x19d604785b106ea063c0ab838b17c10f2e0e0853907aa15dca7592510386154436586e90db216d4a5d892b0fc20f2c26691108a730a240e081c30eae19d492885390db2354ca5d4539838219d4a7592510512070c3ba8757160e5b2446d92ab1152245c97c87390b6e14e233ac2890382070c3ba87572c7e19d46278f1b122e2c1c95596c88ceb0a240e187570dfd0f2e24a83cb093115462a88743051207040e187750eae479c380870502b649443968c710cea2cca396d4eb24a21b64a5d85b51252249c95588a511ae593497c879d03d21ce41978f890a791bfe36c862110f6249cbe145518e861dd43a2855123ce1c043828c71166619d497e8c5c8ceb1dd40e0877d0512070c97c891724d6590c5d345778dd215da2a8c5510eae070c14486e90db20dd482f8929255618841ea857789f6154e22a8fa68aa3070c36c82890eae0dd482f8929255618841f0964d005a24ac3f0892711ae1d0caf781c105d24944a7585b525f21e743be87812cd2479c3808a8d183e1754aec43cb8d8a1ba403f93032c4d0c16b6c8a80851307040e186710aa20a241e58c010cd231ac61e85bf0db2199469a93af125231244459413184240b418292508aa30f2c0e182890db2070433487750aa22ffc61d85bf0aa6315ca7594bb270e24a4623888b205a4acc60f45538512070c0e08669079615445ff8c3b0cca1d5c2a98c1f09e21cc457e82c5237e093459645538512070c0e08669079615445ff8305187515462a885530aee0a241e582fd038619940e08305275e19d4a09830a8ceb2eec339c099172115de14483cb05fa15dc3a291970b7e070c36c83051a6a2bac494888b2cd6494a2bbc74505120f2c17e85bf03860f8c3bb87410e02199432d8435256a1b640e0875702ba411ca65838b150634d49d78927114a235ca0295e10ae615ac5788097071237ca2a9c55107960bf40e182890db219943ab87450aa630248cc84f10b621cc4577809707120acc16287c72d6a2c922a9c3cb05fa112c0e182890db21ee4332860d0eae2bbc2e2809707121f1c494888b23be11ecb548b248aa3154414483cb05fa30bc2dc87770e821c04332865b086a4ad40e187750b9e454430f9047212915463bb87410e02199432d843507960bf40e182890eea16fc71e43cb8e8a4bf40e181c10cd20f2c62b81cd0382070c3388669079631ac61d82890db219942a88c5729d616d4a5d892b0fc217cc2fb84cd0dd21d0c2ea8c1f0e06579c39645518382070c3388669079631ac3748c3b08aa0a243ab963f09f6171c62384950aee144c1ea85c30a722294ba8440d974602645ed43cb8382070c3388745079630f420681cd25fa4942206c74508aa5f8c0e081c30ce20f2c144840d09630e24580440d8382070c3388c3d0512170c54a8a9108c61b6433a86730eae1d143e3892b0fc2204c97e818d031e3164a7581070be64d742fb43cb8cca550414481c3099a13ec27583cb185e30242ea85bd2dfe49821e5c1c30db2070492894eb0b6a52ec495835d8fc24442185cbc901322e62144c1c10eea31041ae92510b6e0a22148cbe101322e9a144c1c10eea31041ae94eb24a2070c3388c750cd231c438086650e820a246129413248e313c602877f0ba64e4a144c1c10eea31041ae94eb24a21ddc3a081c3061610d41fd867118ea19943348c71256a1c041e5840d05121ca4374936b18090a2625081c10eea3104a75925103861ddc3b8874305221754144429198821cac374956d160e411c60289b90b420f8c70490d304d24232144c4cd0942081c15980e10a0e479c125829116661bfc05384b110760a221e5c3fb0e821c043ba8c410382070c3ab8c4f0efe144c2e88551079622c444d82fd1196243c3749182879715dc3bf939286bb1d043ba81c1038619c463a86650cd231c495a8c4107961cc415987010e521af4583950d040e1ddc18584350eae0b14599835d049a19c463a866918e21c04332950d180a1b6c2a988d311b620cc4468d5d24a5154e126867118ea19a463887010cca543460283e30db635542a988a7111620b490088611aba5b3423e4d5d8d5a112c144969d184921861ba96a28aa70f8c2a98861184a504c9f78c4e90c3093436d860d08964fb444392528797070c3ba81c10ce231d427d8c050db613c461284cd0eee1d041858435188218341e585c12dda221c2a98861166609349f648618eea31040e08ba701324f745f0455387c635121e5c775160d0c2e334867118ea31c43808860860b16fc22581c307c6118c36c81c12756438c9d78929124e4aac44588a515024cfc23e96ed0cca0f2c0e181c115020f8c23187770eae1d142a98d5d229a1e4c8798305061644340c18f2a9abb15cc2fd854302ee40fa1e5c7770e8a10d41e583f707f23fc43a093691892571462345538942454421a83cb07f245842d6806f094a4cac75542fd97d2070417e8bb101322e3217ec775180a0bf420ac5c317d10bf617e8a2714520e2cb4842fda7ba2c7420a836117d25bec0e081c30eea1d5c5729425071224a4900855318020bf42e7911c85fb532c58e824d144e28a43a287430e8235745f29345014e0a2c6b982b304d253d417e8e708aa719c437c82b52425105620a96fb17d62b941c4838b27ae2e3220ac7710e8a1d049d48be5282653dcbe48447028a168420a8552a753) (ReplayFast.packedGroup 6 0x4c6c49388d705b61344604830b256630aa185c77f24e50b6e0e187570eea000c6208c2f263624a444585b908c61b643a282db08f6112448d42db8eea000c6208289185e16e40ec846305b6173c86e917b0e4e45aa16dc1c10512070c3ab877500063104617931b12524aacbe8826915dd07663ba8003188230f40e186d905120b6c2d893ab1252222c47481d909b61c64062928683b3070c0e087750006310461e82db0b624eac49492ab124e235c14487570db223a41858c0903b21bd461d828318561dfc3cb9669063a58f431083df2fa2222c52d8a570fde21041e58719250e09a415b43cb83861dd40018c410db20a243ab81c1187a0b6c2d893ab12524aac31083df14b6249c46b88e9061630240ec86f518760a0c615877f0f2e59a452b831d0fde217c3f487f92c7a2c9423781c303821dd40018c410b624eac49492ab124e235c14487570efe1e5cb34831d1256204c3dc82e90e8a4f7419d8bc305ae5ed428c9197021605541c0819083b3000c0e181c10eea310436c88e9061630241448757255618841ef97d124d61ee452d8a570c1a0ba43898711019a08a423288ef03b2207440f887d0fd20c7461595bb05065b1c61d431d8efe15ec3ca430b8dee532216dc775000631040e08c3d03861b643ab82db18121bdca6488f7060b1f6c17ec5c526310b6e3a291988507000c0e0938f04c71e045ca4253887610620edc5b7039a17c203fc4550dd21cbc24c807f2605056e3dd97908017171c22a8553093a13f498040038382002ca75925105061dd40e1800318ea1b4414485b7039a056c62781db184a5fec26b970a83b71ddc3b8978f23361a6c8bb83dd20b9056e0e685b71e364f0ca11400b82b6070c3ba8283000631d4368828903821ddc3b887570e8a301454083e30a72438c46988db10f64aac9288c25115a223445488f9122e466478d85b1189e2e142f7865f0d3631c48a9877d0dea4e5490f86430bb25774388822508460004461400383865f0c14181c100061e045d181c100061e0439d825305fa070c1448757124e235c78d89210a16002c35786f70df20c7439681db06ea2e643b8874523165e3c0aa8b2d06b62e020edc6f71721002e0e0892911d20a240e186d900165fec92880030f020bf449388d71e3658fc5cc41d98452098c0ec81f28017070400187810e720bf4144892711ae3c6c452892911d24aac0e182e90eae076c16d89ed0db21c4c38880cd2c9a08a431083e1005a0c143f5889909c215f4005879c85b71604b70879c83b707043a285b10b6a4944b1f91991829002e36c87130e220334b268229089e1882001c25305fa070c36c82890eae24a4955862107b60f84b26802d0382249c46b8f1b11d2248418287b90c1a0ba4b8087950f2e4be4a7585810a5259a4bda81db0aa20c2c9098711019a000c00584e10796226453487ea80171e542c094eb1e361ee4005963f14d1000e36c87112cd2000c16d844fab722174b7943cb89c20f2c44c93f9151a1faa005c711019a00b4b0f87ef0016208c22781f304c623aa1e5c4e114764a12185c55104a6249c46b830b079515460e0892711ae1d5c144879529d60bf478d82830aa10c2e0e0809905123c6c37c864910664e3c18593dd164d20ce5eb93dd1659192637b8c3927ba2eea1e5c28305121d5c12981c1124e235c3ca94eb05fa3c6c5d1831d8dee2e445cc93f91741094e17e81c30512070449388d71e360a0c1299251063a1bd42a8431d8eae1ee40e181c1124e235c144892925561b643be97010c421e5429497b50b02094c928934f05fa0f8478d88e924d60a0c322831d07961c442a8d63f18910f2e0e0877d051224a49358645124e235c3ab81c325564d3cb34964d05d2239c066921317450bf60e186d905121d5c49492ab0c420f84b26892711ae23a493583050f720a0c0e082e918020bf45ff877d0dea487c9a787951cee1c4c388831d0442160406688e685070a240e18283060a070c14186d907960a240e0875705fa2ffc3be855111a6243c490950484a71df42da82528aa322b40e083cb05fa2ffc3be81c305061b643dc82890eae1d142a88beb0b864eac49489272556235c310934f0f2a15cc29493692f6a0fec324831d1719154678d891512222f943ed958d23310a0e3ba81c10eae070c14483cb180a14e49288a812556245c78d8c4f11b6223446983e30db61ddc3b887450bde455c2a8828327ba20cc205918b0cbe13c42b286a102be01b405848338b821b6c612844b24a62c1a141cd45115a1b0c37987030e021c142d78c2518e22ccc9a2844b0efa1914b5682831d3515461e5877503820a240e18c0515024aac48b8f1b189e15442f7c777086a5c349b4455183861dd41e58c0507c61d142a885af160e532cacb455183861dd41e58c0507c62f842e0815722a216947f9453995024aac48b857d0b664be439c8cce879707043ba853907aa15dc92883cb0aa213ac61285b70eea070492885d5099a53ac14485ef1196235cb5392f88dff077c130467582ae0d6a2a8c7750796070429c83d50aee53ac92885510d961ba414481c30eae125424c85b1294e073433a879512321f842f985d51c16309233ad251039a16c4a7587390efa1dfc6388c4f2a2a30942ea85f3119a232c46492ab114a235c406853d0f3a03fc1978675062207a431186dd160d)) (q (ReplayFast.packedGroup 6 0x1c663ac94fe8d6345b48b184a51d591abe3c585a08cbf017403085988ca71c0c023804108a2493a324c66717ad17c621c84430981176634196e287cb0e1c1f245b9870e4f6cb7b82f8895f00d4ac841f5826e0d0442c87f9103e042c00481f488172f6c20584af18ea31242e98c5909630e3492044af98ea12bc3b684b0895f31cc2578a97152614745d184b100061dcc5bc8c3d18c60424199838d247e5a44600815d2a6617041f195e32b3a3c9c78085c926ae5d5a258c4af15262a5c28e85b918b21754610918b02ba057c90e84b10ea916e628e85c923ee481436393ba895f1d042dc878b18e61e34635877b0e9a1d0462c85d5039a308422d918b233616c42e58c3d180217642578c628bb331cc61e94eb18b22e8c37596710be2133437585f711964a24b73832f066603fc2ec8b788be331cc61e94eb174631ac26084c30e1654849af8b2f00da562c104821b202517661c683148817102c5ed44b185c646ac354440b8f72102c62485d30bae31646108c3d0a2612c45bc85d9232e547429285c315c62e8c09481130f0e04740848c9b11e917662058c490ba612c45bc8c3d0a263164a9985c302121ee45d1859b0f0e047475c8c9b0b8e2b8c47a44b1871612c228bc0712cc512c66248ba3023a2a5c54996910b3612c47c6440b8962102c62c85d51842462c0aa919b0b6207342ec978f18d62e8c61e87630a2e0e2c9ee94cd165e077410490b28bb331642ea8c2123162e8c0e6919b0b62055461e800316f20e1c3ab8109031a203c40a8847125a414c3e38c730db21dbc631440bac7e30042058c3d1746000c5bc82fd124e211c49492ab070e1d5c1689053115e31cc197858b0f6a1dbc3328a8118c5102eb1f8c010dbe17142ed851d0a8a2a4c54b8ba30be2128422d865f2316102c2ec815502ba057c61e88c1243a1d8c4378649004a0f0c20783d307aa194c25887c71252249c495888b108e204c35487550f162c04639809720a611240c78b792b32069c1c590fe8d531d348f74653987a1d8c6358c010dbe17142a28361073e2cbc10e84b104121f1c857892907fe49ac21389ae8c932a5c549921d187a31ac60085c5004e0fc417187550f1631cc3248361073e2cbcaaf820918c62c049be8389012e37740ee821b047618ea324c25d2a5a4e6c580837516f2194c99e45f1984258fc60086df0f722e8c61e87630be22de41c382fd05a2249c4239053115e31cc19786138f1653922f8d63f18020b749ee977d165e31ac1ce82090c1e1f8c1268b008a2f2de4084818d102a58aa28ac10905fa24ac4098191012202540c68927114a24a495587630dbe0f8ca768d552712150c116843303d6145428b813b230d17be1f18f268b73172499492048b031ad413b457b8a8e152c7d64551808e56d229cc123173514ae16e958489fb0df404b939f09f914a62d986b08a371d9c2d986128a3320640df41c1823a0b5c1cc81c089fb0df49d944db82ee37c226ac0b126be4f7a267c1971d2d11fea1e83be863b1e0c18e44778a164b1a232c7850a55113e435892d0f890d661288358889311fc35484768847185c30a86a087cb1b4c3e04287872e4b1c104920f050d0f8612081fe87b74e849f343cb8412377a1e3c1f11a190c7637d920a86171dac9c64305822654cca2242fd8b8a1b7c9b742dba9d6316c2ba8c4c8513000c16e973525ed0a0e00183131af60c6212ac11d283507663069644838b2e5c04c8bc683870e042de97668383055c0e2415986d246b2001c003172a070c3ba800318821b641448757038207645f4828304aa417c49492ab0c425934490850b124e235c3dc860d05d21e043cb87952cd210ac16d8b2527ba5de45e18c2f05ae0c2c48283c707ca21e44388823120223540ac851a85b707040e187750006310414481d917d20a0c12a905f124e235c3ab87810f2e0cbc36c8929255618841ea964d03d2248428592010e8e4b1c5e1838b062203fc577824d24660b6c98182b3073a34a41458c0885b71d1c0018775188207645f482830dd2070c36c82890eae095482f8929255618841ea838b2c9a0b6c577892b102615dc61781cd032609a486442db8b62533a141c0030eea310412a81c305121dd40018c4120be24a436c89210a1623a45ca8283164a4f749df8bc2850730f4577963d2edd07663ba800318821d5c0ec83051221098e278860083b3070414481c305fa24a495597d103d2248428580030eae0764615877f0f2e0cbc3ba8c41172a047412a93bf17860e2c7c69535062109561c48aee83b30b6c2ed81c30eea000c62086d90512070417487570a8a076461d877d269e1e5409e85c5275624a4955862107be160c45e885f2de60954bfb8b2484ab070c3ba800318821b643ab825483b3076416d800304c6070c3ba8c410db20a240e0875705062e543c08797065e0c745928255a7ba2f0c16b8254863b000c5ca8c0914ba296414487770ee21d1c13d80a7073a0c741d0838b2ca63a8c75785010a06588c34383c1039e01da18ed131261e3a62131c2db00060a240e087570e8a1d04266826318120a0c61d877d0f2a15cc2b586092316073c97d42638006151416d85db14b6295c14481c10eae133c26a831d0006098c0e042fd8eea000c620875705f90c763ca8797027a0fa419a8b9485b7118c3ba800318820a240e08757185e) (q (ReplayFast.packedGroup 6 0x1f5c0a8834d0ea23e9c36483a906d60acc3a186bb0fa2088419786c10c2a1ca41658059088649ec9408aab12fe3c6c857437b84863e9c3eb815104421b043a886150d76185c3a183472e6a1e6c39482cb088649ec61c928085e719247d387d702a2088436087510d761d0c541824305e60d1cb9a879b0e524abc1658443134e01da179c7511f4e1b241d4836b04860acc3a186bb0fa21f5c0a8832f0c2a51845cd834d151a318c5ed8b7906f60bcc5804a8d8e861aec7d387d10fae08843608729255e0b2c02c8443134e4732541c6490e861aec7d387d121fe088436086150c361cac3cd91ad165e0d241a38d4504022de45ed837b1372342a324cfa721fe1c3454183470c92454c6a287430d761f448098bc68c932a0c1a38b850c2a1d0c35d8fa70fa22f1c36487510c2e2a341d4836b23560dec3248bd4a3573e9c69d50139f1234ea546ca8d23560e146904fa78442359c87f901307460ebc1108fa722a6460e68f91831a7d46b65e38c74a3570ad454651538c2a185c5968b2f0cce2caa3ebc2210e921d0c3d687d722a545666378ba504122cc2809c6c10d920ebc1d182a89a8b1b04364875126920e7c1d782a88faf186c30a82210d761b0439582c903fe1d447d386c907520dac3a192570e521d243d68d131ace351468d8d3b04da323c8098b97068a57f43eb51538f36359a6adc6671a71353e30a86190e864cbc1fb479b9506185430b8c730f3631aa462c8c5086610c46a748c5918a356a536c6150c3229b287fc6170c3654da809d4d918cd39de2a595c29a37185430b8c1f186d330e36487510c2a186c3a18cc2951f27bc5478209134d2f1e30a8617178d330ea2f837094030c0c52947d79ace350c30f8d1284a71d9c73b409fa65e027a110c617140208843d5861504a64d4422287d707621822500c221068e356430a861704a64d4422287d70d761d0c3e88a01198634ea4dccc6313722de2661c61522a52806364875106d60eac5004ca3aff22d0a5cdc61516fa2e6c5f0425384421eac35d874304a646ac651834b0596404c87f4ca38e921b04363874f0c2e010c0208047151e13142b68a3d24be29aa48dcc3b04122e52129c2210fae1eac30b861b048e086435d92d504a6246c6518617008627bc54789a7249208245358d1b1986152c68c4ca384420d1c48d86970fae1b0435d872f0a06185c30d8247043247b48e689eb1516269452c82092dd6328a48dc7d70d821aec110872f0a06185c30d824704321b243a192dd05520d2c1d190fe8faf1f5c1ca861522b2315448d82210cca0d1c1cf8b6f17a2434c57b47d78d82246c36486170c36091c10c82a922b22e7430a8c550442199419787510d761d0c1a383af16de1f441b58af705a21da462e8f890fad46ae30a8617235545668ac891aa3571114aa1515984421eac30b861b048e086436086c90c2a1aec3a1834b22b20ea41d183ab25ba0aac3e88a7b01aa1114a5c9350a2b3185c30d824704321b043648615055245641629434a30709f469250ff8fa252e248dc221068e356448d8221068e356430b861b048e086430a91831a3e344c10490ff1655460e30a8b9f04420d1c6ac8b3b1a2607c4568491b8c2a185c6308b7512362bf28acc221068e35643d586c90ea2185435d874314f60ec43e8836b1a76454e5cb8d12a1ff2c4475cc1f1156d088630b86150d36091c43886a100e6404c1a68925088e10ec20f870d1d72186c10c86c10d921d4435d872f07c20ed41d48a7b06d6088269bcb8d17d2300c04c8bb084430884699cd0f160e34be1c08ada9a1f0df41c48be08443343c67a8d371a66342c68b8d310276032c01e822100ae4aa444e84a509ce3254a538d2ea1e707342e48af6a1c720c413b50d394e65da4a6b50af93aa0bcc509508d801a4772816c97b12fe1d5a738ce7102ee059464e4d458c2a185c6a28af8a0271b0435d83af0e5d3e9e36086bb25052e5e7c48b9716f93e2694e8f1b870a0dfc5a14eb98c2a185c1238eb89a5f320c697846f1a653ae622086a09cef1b64a764cf198fa33c41348cee9ce34b8464f4e3d90fa0ffa6f9c6c10d761caa6bdc6170c32157c20d4d73adf2300a6aec38525753516582866915f934368ca94bf15b530e654786691545307e61d8669187d2f1eb3b8c6897372e5c58383771a152e5e63481f1160d2e1630a861716e6199c5ba4b819a2634941348c8e952f185430b806f00da1a7a54ac4d915ed094e30b861904a52a0e30b8a82951b185430b96e495072a0c338866718dd2a0e30a86172ce6319a534c70f1a4928ee30a861b2c2d26e60f88b00923707c468942f385a61da412781f1252a4b9c179491789360fda480c6691fb523e630b86150d361d243a183c1119b1ec42239304918703ccaae48c1ab1622f6221850c906720cc62d489bacde30f243cc24d2f0521c6222842290df2dec0848c3e90c32df40848c4090771afc362872a906b30f461f8671186d20ce9288c2e9047208c7de81731b9d208e0b4817f1b6920767918efb050238ca3f1c7e31dca05fc6ca47e382f61f8a40cc443253216823f7c44324fd1f8e0c28dce8f3b20a441a4797a0b245cc2f6916a8eff04240f88eee8eef436484882691c311dd635c960c8bd717ac2f491688ee31b7c3ac866f29fa4c623abc6970d3201da39dc4e909851cb675184ab22b1) (ReplayFast.packedGroup 6 0x2cea320c61700162e8430a8b9f174a19a47ed8d3f074e002c5d2837b0d821aec3868df30e5e0bcc438821f048219041ba8615173e1d6c30b8ba10cd227a44f682211a4a34ac6898d1f1a06357c06481390b7a2e9c36c905f12524aac310842b11ce07c415e45bd8c2a16f45cf464186ea185c0058ba10efa18545cf875b0cd215cc689879512221f6c82f8ba70b7b0e4456881f116750dee005837b078f27ac4f782210e921d4430a861b0e860f1c3d787b10386091434b82cb00ee07fc0a5831325722cea1e3c7430d761f445d3861504421d4430d8d3b01ca0b2456881ff070a0c4c59d40e58c2e2e8430a8b9f12022e92005c0e500160dee1d28d3e83871d2430a86170e8623343d7409f8c2e186c11b821880171b24360800b078e002c0e180e5001616f41cf83a70d921b0400592dd013e039411087510e860e4ca5383172aa60dec0ab8adb19e206540b28c7a8b7b063c11087490d82185435d861b0e860f843d7872b1fb50f1e15582f3031e359a0e1c18f03850dee1bd8cdf05461f5a1bdc0330c36186404180ed004d0a1e1b0945883871b0436482a905e634f20c7c2210e921aec3a18665255e1ebc3cd400b850e027c599861516561b643b080e506ea2adc0058b290b7a063c588838b16320b5c1279766831f0a1c55b809f16661854595876100162ca42de93f512524aac36086bb14e6199439591528017002c30b861b043a0a1c11087490c2a1d0c0e18b11031e3424682833306462cc43d88cc1028a162c09341c380160a1c55b809f1666185459586d90ec203941ba82210d8e1d443a1838b062e2c6416b824f2ece16c490283a12aa62c9c08e8cc680170a1c55b809f1666185459586d90ec203941ba86bb0c3607a4101838b16320b5c127976706aa070c2d885c510ce2ca458e92ab24b65f84005409f81ca0e4404f418f9d722caa04fc09f044234aa04fcd3f0d761d0c3e780e5071a039404f82d106660dd41d283a70c36185410182210e921b0436487430742063c33282f30556529c1bd8b050f62512c879887686f71854678837b17aa1da436e81f12efe05dc63f437b8c2a434c0e685c918a90bce30b861b052f08ec10c418f84421d2430a86bb0e861ebc9578bdf18ce2c143cd90d2813f03942d88375050e1b0436486170c361d0c5a18acb16220b5c12783a5074e0d54434815710260a5c04794a7031e0aac0e6821916de01b404f42979596186c30a820319e20734100c5c916dd0396143837b10aa34b417980e50ea21b241b882211a4e080419987490c2e186c3a19349043a2cc43d88d1728fe1ffa100c22104021d449a48b1084031d4469386170e860c4c18a91db078d039611087510e860a5c66280e52aa60c52072c201052e331458888f91a42039406480bf018a33d464a8c83028250f4a31812301e6462a072c2211a4e08045888297198a23e4690822f16fa18545b986d90ec22d0c072883f2c8e0ada072c2211a4e2c4447c8d21045e554c654813713a6273c30a885b0ff619043f583411a72107c3c880990846042c03880e5024523e630a8b7304420eb416288f91ab62de2320c9cf16e619ac3f542978402088469387510c2a185c30d874300760c8c0988d1704320874151829723b6087c11d8c951a420c4c69c80bf139e2dcc5c2866b0575080611086170c360ba41008d170432087415191db00e2325495c9551198a06a40868cdc8403088469382e90c2a186c1918cc50c82048c038813f04023282320c2e90442349c30a86170c36186407580f3194235641008d3900ea190469884192316106a42ac855050e1d44179893726920f5a49bcb33070e2c421ebcf8917c20f5c5be4855850e1d0c35d885507020df43e88b0690ab21546618b1890ab1d0c3a886bb26922b6c3e88d0e8faf336465e832319b50dee30b82f318e20a1c59682210ea21d0c1bd8d270fae0c547d283c7aaa60f1a3ffc32319891f5e30b8afd0c2a318430d820325762dd21bdc6170ea24d241c08bd685e71aec68e42878c2e186c13d821d1a3e0bcc14386150c2e186c1048c6106f61f5c1b0838b074e2dd41018afd03e2341c6778cd704fe059464994a718fd1f5e30b827b04421b243a886bb0e861f441e0837118e254843eb8d2104fe32523ebc61710a90bce143827b04421d2436487510d76185c3a182f3151e08241bd83a5075a1f441b88c710ffe0c8c3eb91590f6251fc662885587122bf23ffcd2719e605e4aac87ff194d1f5e30b87510d920dc4110874306460ccc5ba93bd2aa61ffc6628cbf02fa31ea179c6170c361922143c2870c2e186c13d821d05e6347a1e3ccc50646345a1bdc6170c2a3184364861b27362dd457e8203078d0a1e1bd82d70c2e185414383752fca219c435926b125a26bc63087d70d76502442a428784420d3c13d97370e861aec3e8822106f609441a786170c3609ec10e87510c2a0acc51d831310aa1bf41048287172e341242ac6150c2e318457e90d316e91f5e82f8c708c93087468f437b8c2e186c13d821d1a3e1d243a182210cca1ebc13d861722b2026468d42f397ae082458c429185223102110c2211ace43fc11086c10c2a1aec30b864905e60dec395879b18d62e8c1a38209126e26e4682437b85e619247d3832f0d921d4430b82b307520dac1bd87d718d62e8c5ed87850dfa0e5c42a47d78486)))) (q (q (ReplayFast.packedGroup 6 0x332a248c07b1a86209430a861919620fdc2488901191101ee03d8d430c2a186427183f71a86209453680fd0bda12444808c8689c703f403d85ed11ce350c4128a6d0c2a1864aa395490292245c0b28c8680f7350c30a861909c6350c4128a6d01fa01ec4128d4314da2314473875b10aa23e433480fd02760cbc48e8641107e323c02b889d02ca139c655969719c1139e53684e7029251a467644e7894232b464e84e7094a1c3c648932d194919063208d42923b20946a186150c322404aa48c8e91f319a407e813b065e350c53686150c322a841fb80730922552c41f8057113a1384643816502ee245a41fc02b005a00a447c8c788cd343fc41f407b817219a4aa5807b2b45215642a8d428eb724743ad8c8a923b350c320882491cf350c41286150c32239c48e9549191524766a1882511ce1d243a187b301fa29b430a861907ee12446448c8719021e4c2f685c718b5239e473875b81fa350c0bb816519721d6c67548e781fa350c473817702ca329c3ad8cda91cf239c07e87490e861ecc6a18825120224746588aa100e651a40b28ce4923b350c3c98c5b0c2a18642e383f6922f32b4a348ce291cf03f46a1882514da239caa3890182ee03f2473c0fd1a8620945368aa100e651a40b2954c904b350c41288e691f331fc6918c8091cf350c30a86190d76239c363891691cf350c4738aa100de03f498088f919ce058c65b48f982d205ec64e48e791ce51a492d48e7aba2350a466c7692efd21c621784e11172160a41fc03f007a3462334c0cb192d138e23183f687e70df459a40fd81fa350c27183f32c5a1d2436086c70e9e185421a8567098235346ab8d5f1aca128c33443f39932529c1f947ff94d2359a1f9c6bb0d8e0fca271c8251a850fce24d83f2898f144c2a042d584760aaa07ecd430d8e1d3c16a80fd098e138a320c6150c325522271ccd5007202843a486c10d8e185430c874318fa00a47388173017605c4b168cfd19ea33ec53688551402410467c84c519ee0fdcad38cf30f6612942318d01027a1e4c27140fd85aa350c30a86190c82496cb168a6d10aa20fc07e95a70ffe21c469d8171191d21c63a4874314020ecc3d891eb18e6216e6b38a691aad03f66a180a1006e1d243a787510e86216c07e80611541216ea1e88552c5a1d243a7856690ab185421a483f9a86496c5368ce301423384252883f154119a62a385e10cd120fe67086c71a8629b436084c52c5a33943a4874f00de01cc41f856719d2151c334483f8bb6074a3ffc6c10d761ca2320cd4305aa1b1c3a784c787e612442d643f38c2a18641fb42d587e61b1c3a785a70142350c36086c70c2e29b426391f905aa19046a884a51a950b566a1962d0c2e47e43a787490ace1e6c16a8a6d0cd2355c6b285e11abd19a66a18a6d2c5a16c46058d4f0cd10b563ff82d48cd3304c334838915cd1ffe3ff85470a9233223ffcd490a9e332a3cdc141283919a636086150d76185c6068c0f18261b643b087c712524aac31086650cce19a439492eb18e50fce3cd80a11a861d2436086c70e9e185c67f8c9f07e6131c67c91f9094e33dcb168cfb14f6159c2a3860918150fce30a8619087a29b41f98cfd09161ffa412c43d15411ffe0c28c7c8fd7037c3ebc14f03a519b606b81d289c7185430b8c1d1832199c33684e28f37350c3adc0ed0eb51e560a3930a8eb72a84324c073021d190625384ab1a8d10e621c8d7a8b7b010c023856c891f0c9c4c3437b8d760dea19fd6bd23b9082e098832304160cfc412885c878f123cb0e437b8e861f3a179c0d103a50ac630a861b07c1088614d935e83e70cf441081f284170894191820a813f0ac404f82ac831f19943d740e580820114158400b844234ac072800b063e185c30d864900160e54110818f1ace1b0436486150c2e0bcc15482c503861a6a072c615173e039456886dd0eb60dec15986bb0e861f44a048375071a16f459d8b8b14e6093c96040e586f60f1c3208b3b07162e2c00580e507362c52320c0e5162a0dec5d38ad1049a0f1c1ba82b30c2e2e8430a8b9f04421d243a181f1252a20ac43d964d2042199432040e586f60b141bd8221038603923adc617174218545cf82210e921d0c33286690c831ebc5d2437b80160e5430b861b06f608748c18b1486f7088400583950e921b0436486bb0e860aa417987af0e560392005c61500162e7c11087490e860dec32087af0cca1d6c3ca8391071a2b4459d90d317151e56005837b0c821d6c1ba82210e921d0c3d887af0c2e2e844f589ef0c2a2e7c36086bb174e1b643b087950e5e1a6448e8b9d0fae2e343cd88e10fb62e542da87c68faf1d243a182210f5e18545cf8ba70ec21b6433294ed17291e6e33289ef09d613fc5c894b9122a16445cc47958c2a002c5cf87610db20dec320875b06ea1d243a182210f5e1ec422386650f22185c4f489ed0d7618645d1869f043e1e543cd87d7173a2e54ad394ed0aa62e323ebcd251a56340c6ab80c9027213748fe479b8c2e2e8437a8615173e1b6433284cd29fa417a3cac00b06f619043ad83a71a7d1d6e3a4874304421ebc3d8844713de18545cf87510d76185c3e883c1174e053c3ca875b0d3d1e5636086bb0e5e037ca5c464186f618540058b9f04421b043a886bb0e8619043e88ba701ca1cac39788710eb709041898ad11aba) (ReplayFast.packedGroup 6 0x199429783e50f722404476867f12d50196388871704a20f94007837f00ca4ab416780690df20ad40c788f723261f6c414835b0f8a05cc13a418f801e4ab43a683470006063c389406987ca0dfc38b8069072e4b1ca77886b125a1f0431c8a4680cb0f941bf87170e6e23dc0328069072e4b1c435892d0f821d6431c8a7880d3278c37289e480cb003c001806500c6019c03486f9056a23ac940473787ca464c3ed92c70f821d644f34717920224fc41f83e506fe24044c2899507ca2404a2a898e8e230f940078035006e1b3c264891c8c7300d401b800f000618ec33284c90dca0f9439b87592fca31cc433867f24d627944d78a848a5f321c007446b9c563bc41428ef888cf365c0ce8d6a814b09341be96a30fca4b1a02cc0a500b10f960528aa6801f119c4e8800f014a24040318069134a2a9c5498a390df21d9436983e514de143426b852f144e11ac98d452f814a2a9c3698901134a1be40188037092e16c4901846b925223a4297871687cb02945538a590b86003c549846714720f9449488e908d618e44808893134911ae0078a9308ce28e4031806908d6289c28484d322d511ae0078a9308ce28e41f2892911d21c442358a9f00ca018c01a803700ce01a463f928122a2187c84a4711814a2a9c3698901134a1be401880370e221d7c26684d3092e289a235c901134a19943388a7f08d6289c449c52f24751d7e0528aa70da624044d286f90e22134c31cc5c7144d0f960078a93014a2a9c4e8876507c9119e0078a9313a218e42338a6f12f6029455386d31202269437c91952c7224a453f88e90e2e1c4c26c866508d6289a31cc901134a14be15a897a88cf02945538901134a27440328063006200dc033806908ce289c2748451092e12644bd85b10dda0e1412693e72c6e4a02233c00f1202018c0188067059a5d044bd400f801e029402c86e9006e238c4e8890100ca018c008806700d2085480289a5154e25ec9408a2708ce2a2a007c9d1001e0dd40528aa7153e27ac4bd875f14b21b8416883330212170ca16403392022692007c00f13a202940198aa7070a25ea233c7b9049a1bf4233403392f6019c01b88e300ca018c0349281006a4b5a007c035014a2404032800f0022019c4a289c712e62a6c1c28c89042a0d344f382d1006629e40f881231ed100ce0528a9b0f7224044ce8033006a00dc37288930c72294454386650f0a0824a3a90ad0a5e3bca4a2c06500ce2e141a689a9128a02944e5838900ce2404008821500ca003c87390b30646048c7c64b8592f602945538385120226940328063002200d40338069042a27ac1a6833320de428c0f882092502224c5454a8da192379c136906c93a71da4a0349178ce221e241fc90104a2093c49f40a5814a245c54f883f14de0194019806914b216842be96eb1e69029648b8a9f107e029453f806300ce01a449294d50d4a143c5498a270ce22e1248bca8d13a625ea41fc83f122e303e3739330922f296448089a51526303c41f95df144e018c033897b059a0ad448b483f907e303e052806700ca018c0349280907f20fc54f4917806200dc48b483f94b2303c4928c8b13a220fc5134c0f814a00cc018803700ce01a43528a930ce2303c6488f291c1e5bac0c183912215324651383e314b1323e38184f129e519de1be81f10cee535a645c5cd25c523be0b58fca91d700d401b97050c761b3cb2b46b78006469a235c035006e5b4a234c1092819119e1c286df0c1a07c4235918d08ce4f9c494882d08d223ba233c46708e6438c35b446b870a1b7c46988dd10f623ac418892704ee11ac9f3446988d209da2ecc7010bb132263ac8765138d224e372889291db00cc01a837511da4a3a643c033006a000c1c591a6912700d401b889299070b445414c8187c616fc60e4c7f8ede31e263ec76b0dba58a263dc4d9228d31e601a80370dda18f261cc6e727f530769f392a7231930663719252951b00cc01a8a8c982705940b18d94981f1bbc2e58031006e115424e4c0d87c607c48474c0b8a6a453a5e3c39f077d2e6e15691ff054d2e5e01d9336970b00c401b8ae79c46455c237916e954307c493448bf917e4632546c39111d92a0e306929694f707c4b1d4a6d836206a47b14a699cd606b471b4a3b9f6a50bc7ac49d394b25bac0528a7f13a200cc01a81f123a2289caef8a6f0b6e172c776490192f6274c52c890113a204240328063006600c40088035006e019c034877f1b2a4a0404b965d0dda289a4e9ca59120200cc01a89eb068e4f741888a1107222a9c4bd85c30ec648aa48bc3e3012e378a480c917120124de6c28ed502ca3b0a48ec6d90dc225a248bc9eb153e29649ee89d10666019c032834d0066245cb758f04922f27ac54f8a5927ba2744199806700ca0d341cf8033001e048cb758eff03723aca480c9eb14b22a7c04c8a1091f31d9c66748e7883215c2462ca7306ee4afa44ed4eb29fd21562df9762907f47444bd40a58ee60292412c3c500ae2214a3583fe8eb708ec21d86550d3d19a613f82b68c83512c001830889cf1b6ca8b428f851e173a248c4910ae1138e0a381d2892312e430b8619055d03f61e283fe80f7350cb168d430c2a1864ad3807b01fa239a110c0d3044103f607e86150c36585c87f8d1481fb43fc688407b91ce03f403d8491029251a467281952aa6)) (q (ReplayFast.packedGroup 6 0x1cce007873295a7003ca0043ed801e0fb2553c00f2d212a7e007964a9537003cb3d4a93801e4752545c00f244d2a1e007929890a3003c4284a85801e57ca541c00f2bd129fe007927c94f3003cb0c4a75801e560a537c00f23952986007951894b3003ca874a51801e488a523c00f28a128e600792f4944f003c9914a11801e4d4a504c00f24c928160078f6693fb003c94849f7801e4a4a4f9c00f24f527ae007917e93cf003c91749e5801e48924f1c00f24411a76007869c93af003c8f14027801e009a03bc00f00ed274600183a7075626fc8cf83110e9a0b7c3d7868d07c1272e014826b057920962108824938f2b4c1c08ae8935337ec134907e934b1d8493c499d8b1618024cac74f0e961d14530498f801e110c9374989a61206d40d18f6480ff1b1403f491b81da246a2cfc14f0b3d19de12786768417089410546a98ea61aa2355c6db2dd909963558264930b1da498e48cd8dba2332476c5b711d918660448618918b093c462493f8282074a232c39708c90bd63b582f48e6b0ddc49f453b81aa1cd207ec42101f9117622e853a8a3f147cbd8497b80064ef24b9c00327590c4e00183128633000c18c431580060c523bcc0030ef125ae01d8fac829305240a587b48d671d9c35949698ece5dea4aac00328bd23d63dc88f481471ba405148378dea20da4a8c0032ca1252e1be9026928b000ca6642f585a60bd2457c76b115d24fe3b4952e923b003c22382452525246e0a3810d27ba0582480c23d077123de47b903920b606ec73648f791ee44ec0d18eac91ef069c0d28e9891db1daca21435982ae0d62475cfab1d56067482c48e99f5606a47554893832e3912448c5b307c6450a2b6c7410e8a15b2420c047008614743c5856c907f011c021851d2bf512967cd84a51f3d20a60238041209a39ac2529044819f13a499284c3019e521a30cc00f04ba4a32262d24709d6114438186190c2e01ecad283d5098a529c6944423801e491c4da824509d61c0c2288e0b09825c94069843b23c61d0c3a787490846164478c856a8bb3052caaa85d90f1616622ecc14b28f90f3e07994fb26bd0c5e001831680671ba42ec90050c2e4b4ca89803328660f3ca8f47f78d0e4b423e0c00f23991ece97780b50166143428380850e0a57b23afc00f28ad167e918859e8e6f37bc71187931c351cd625c80b28e2f12cca8f47138f9a4bca388c0f311bd1bf6037806d0d4512b632188910959196e007874b0f5a576c12393a68c97003c0e7927a8c8300ac0148d7c8ab3052c320454d801e5c8ca5e42718dae093415a827087b730dc0f887690dba0b4c127837707b629ccbbf847791a62374285883106b605ac13b43db87b630dc36e8c41069e34341bb824f05a607c43b486dd1252249c490882d108e142c13b82f902d60d6a1edc66506ee093c1698c3703e21da4174800b07b620d460f86e70e021cac15982c9252a08144158827108e142c83182f906b605ac6ec43db8cca0ddc12782d30f7630dc0f886dd0eda2e541ed84770ef61e2c3c48c2b1876199c61e97c1164a4b1c1cb891b0dfa219c432832d24d62a0c2a6864a88ef0b4c3dd87690c1a002c4c087ad0eaa142c28892c70fe22c943c28787187630ac38485590cb50f6e5ca837705a630dc0f886dd0e9a0f6c4c0847716490f6e3328377186e07c436e874d059e1d1c1ed97c1106a2604285965929ad0f6e1a783db17d230dc6208711187e2e54b2c97dc8e2319943b4874d059e1d1c3d7832f0b8a4b121edcc370dba0f6c620871110d624b468647119786093c167837706b631040f887690dba46544948927105a211c96443db8e8e4c5a137c5b1172a0b745b082e30e9a0b3c3a383db0dde1bb437485c7092612346208c37040630f46178765070a4f9c0f892c5125224ac2dc832f066649a441687e1187e199433387b3187615cc38884d70e1e3024137941302ee30ac2e985f28e2337540bb85f687b716c416e82e30e22310438983db18791c4e16e8b6127ce249c423892925560e143b28b950e9a0b3c3a386e5186e4b145398669065e19943d78c3e87b70b745b085b118824f9c494888b070a2fa43a98097242e30248cb815506c60d9ca6583db1bf2069c6f8471197d22d842e486eb0dce1f346178c37040630f41c1809703e213646e8961d20f119a6168833313a518e678a81771bf5150e00182e1063114ee12d80af011914be26c84d317690f963b686650cce1eb43c48bd6831f150c39a853a80d309641544067801e01dc93e82450f5d0196372868d2c21018e0078043254901661148269018e129c13f80790fee21043344037987a00d64928b6080671ba438084f900631a143944011a87e5a241de400f80220f941c089eb0022003c1f2905f1242142c9638032802314bc508400f8a5e003c001890100c600c40088035006e019c02c898913fa132463c863b0dca08544eb89f312a20b3450282b500ca282433f8bd7012e08246ed40658a5e240402c8989006e003c4fe8951006a13243728a05056a1be4001863b0cca31e41f2875913ee484a02cc71707ca003c01a80370e220194264896906fe278c963886710d623a4496806914f2016453a86f9056a063a034d57307c9019638b83e5001e000c032896918f2252c4aa806912e60e049639267231101a6007894b05ae00d401b80030c76) (q (ReplayFast.packedGroup 6 0x1bbc6fd961d2225236604b81090b82363a467c073278122ee1208247062d227e18081fc879b11041e683f4911f0c4c16f8214911b183c1fe888e890b1af436184850102567a441c6150ede1d52417c14b2b35205611e83128f3b09641cf82ac8dc71e2433f876f0f5d1b4621b84b92be11b3e16187c10c951ab61c18b408c971db498387b1123a0eea313d50b0dce189a322c38d07222d02313c7890d064b4c1d793068c4b2284421876b02120bd4a6d853c886b10d40674613827a559a2e6c7030dce1ca22dcc6e70e5d139604b888b105a5f64224447996ca0b4c578824f06ee11e4434867488f32bc437593fb16ca0ddc2d88c2b0212172c5f580970c25114e371882d1116025c8e0404f88a60f4a000ca890002013c1ba847907162a94016802b09ca1b844a1876512920b442dc44e58b9a26ec3b2936f124e139452145cd8b9a2054496936f0f8e1d8c4db45cd805200ac64844799512013c1ba8aa512f211e41278a0e88f31b84014802d08f21f12027c375005200b40158391071a540c31285cd18724fec9b686cf11b2013c1278277105e184e409937a809f27c44fc8a03009e27ea2e6c3750f9a00a4016802f1486285c4ae89b713ea470c371824f10f6189c8c88a45105e223430984492366293426685cd14551896016802f0c4a27c44d6894f0ed613948e146258c4a1dac272802b0052203c9bd4625805200b4017802b1366250c4dd91c3049e22948c8818f105e204c44681930bda1122027c04f29c2184e014802f1915173634688ce8b7f036c28445779b42386c2a58e148a7f01f40b044f785b2180a272c02d0056322223cd63504ed0a3636c8c7f1349013e3688624809b1d9ca604001951217345528a9d000211e4544804d14fa1dbc02792b114cd013e36989e9051a1e143078a570a26013a146c5bf13460e741048979170a1e7447d404f8ec61ee4017802b0fe2210c45086ad264214fa026c47914fa199454486f50ede013451b8a57051a013c470926b108a27a43b187b90c1e1e142df889f0d5a144c3098a66809f2454533858b13d21e1432183fb009d0a364f48a370cca2a244d180a7073a0a3415a8978809b1a4c3328a890dea15dc32289a314ae1394533804d114e49ac27b46458ede00bc015864511c2228c3258a570f62576c3b1878b14ce116c2d385b1098d1916544802f005619144508a570ec613945338783098e237432185b1144a0fec06746ad805a00ac1978347139e1d9417b46458e161dbc544850b0c961ec4322878b1056299c4f485bf2d66295a325c93d14224d543e046458f621d343bd864513d2081c3258c8d141d192e014802d073e09649a482a906ea4e744bc45bf85a20b5c4b34577927a1a5434986650dea00bc01585730b2a162c5028a7514ae299c3b185130a7e1e0c453926b0c8a190c10383fb09ee268c3858a27015a5f34b0544f7935e27a223cca890c1e1ee4014802d005e29f449e8a910d1a1b9425492af09ee25e451b89a3144a1b84126844b27da209c44382732c9e11e2272c76f0b161e2c3d687b10d261a541a58577008e13944eb45778f16162c97844f78ede1a34b96936113e6165460f44e594224d52254c68d097d11f62c5804e80a70cbc3da40518dca13c495b92d50d1e192ca7389f2809b1d8c017802b1261000654485cd09ee1b6c0268a990ec22ed446d88a90002237452740018db6173454c8bb511b622a444688d3115a1d842ed8029005e293c2df847d089231e43568000809f1e2ca7c404d89ee2a242bb89330db62ed446d888d10f6249c45488d3115a1d842ed8029005e24d423e844918f21ab40008a3f27fa0bf44db4001809a013c0298051005e00ac25485410b0e1ce445d8883000213943338642926b16c42df8a3f0b161e2c90294f909661802499c7610db62ed446d88a914ae2376017802b0b7e131a2bbc5cd154913de54485cd11ba2a94017802b0db21d845da88db115225c44a9893509ee15cc29f851125f913de36c8bb50b8e234c456857709ee1802498c5c3098d15de30e857712622634aed92fc92632a2449889392c6624ca2bbc4fb0c1607440e78a6100320fd42bb498d86960d245088a930c1524d636c8bb511a6171c4568a89131a24d4526963313b924d627d963f147e180427d89350b2a164c39989f30cca26d448a8a2a92a71b645da887b124e285ca12895292e3321c1c3838112cf273c9ee8a0e91bb2a242e68a990db22ed443d892711ba20c44b885cd153200a40169195138a259c1c4827692cf093c1268a0727ba266a2e6c029005a00bc4b3933314ee287451085cd155248644e28375071a25c48c68a070dba237412790e2943b259c9998a770b923c444e2897123a2293a4b3d5df0eda00ac2e4936d1e2230e49fd87d30d9e0dd41c688d9192a27c44d98a1d192e287a46cc02d0056250c4b3894f0ed20b4c46c8626992b00ac64a89cf152229f464bc66705a62332312c02d005e199c3124c95935a27ec8e889f49927055c39a4c91839a064a645c4d90891189e016802f0ed2189a644c8a5108e5b5439e82f8990f1b6482f8c7fa54e2ed263cc029005e5a8260fc34b0f692ed6016802f0ec2189a5c2c029005a5f123f7c21b043a01d40128418801f003c3f748c3801e230a40cc00f10311d5e00787568aa3003c2a84ae9801e597a0acc00f02b1) (ReplayFast.packedGroup 6 0x542c1c6862717ae1db437392af0cae0fe48d288310cf620dc4928715262e30e42e48453260e1ed43c5944b237a040c1d28835107304247744835906a187c8744837970e082458b48359e420bbc87741038e621cac381810290631b9c3b683f9234a30e42e489251496081403a806d00e20d2453085990f164c1a33dc6e70eda195c1fc91a5262e4abc22987912a16189c61c85b100020e3438687992d120ebc1d983a523ae429483090112176377c85a8233018604e430f842d13fe19ea3ccc3f90eda4c5c61c85c90dce4abc22987912a16189c2d88001124a1c34398872b0e061e64283806d00d602e406a80df0436045441583a3260e56cc3da482ba0c2404485d90b51dea39e4116861f085a04d401c867a8f3301cc03a8443022a086c3da83a3216e42d429a8ef487f31db498b8c390b922494373950b0f324844b8683f90f6a10f41d787308f331e641d792590f6a0094b5747998e621cac21e870307e2141c012806d03f91dce5bf82d116791ce65c582d116851c56585820916691be615092ef0d99195ea85838d1785192e45689808c6f542c1c68b83124a2cd45668c390d1a2e1c8e885cb16fd17d633288cc88a7542c1c68c39124a17d456d8b4317162f0c168845317aa474431b44538ed6042461c85b12a160dd4032868d266a07a41ea82f91092114c31bc5cb176117d661c85b12a160dd449286e70eda0e645688b3b172a0424169876b0bea195c5cf91a50c6e0f540f482f91092114c3254657a3a2192e2e58b8c8beb199434688cd173d13165688397156d108e21184c52f7517ce28e8a590b5d173638185648b6741dc87082ef1e15136e26d8f0a8b2f0b7c0ff452983a2073c29487570b2617fc399452983a2073c53087570a02546a184c5f510721f12141c283000601c411f8309062911de1ea83e30c7a31521eecc550cca00dc5e88af7049e0b4c1bb86dd03e229cc23b88cc871f199c539435d83fe0d0c08d433782f2373a17bcf1305de41f2139cb01152a2b92137ced702fa361a0fdced102fa36020c5c64b077101363e987d50e8e50a201bc38d009a5db432b803705d248fc3e991a90faa1d1c3b6839f0d7e4df4182818b04de07ec46c8b1c84df2b945808af9160a170408483e30ce23ce4a6e8f2683f70e0c46c8bfb1802245c601418b97d22bbc0c58b24809b00dc1c685c90b9601345f48c2f239e30dc57781fb164a062c92b874726fa23ea0fdc38d04b20e7c9a4826f2361062e61e8383186e4a8c43c882b0cca199c41a884718761db43c487af172a0cbc16889d2809b172c1c6804d0316473c5fd418b806e042402685cb0b920ba41c6818b262a3154633950b0eda1f446318af90d7e136404b8383060a3614b0e8f0e831701340fd8773173e07ec3b9838d0e8e4d2459585c924a253ac01b81090ed616c41688333073a1e040e687991222243c48c88a3101a213c3f0818f065617dc2f9846f035a062a0fdc5c924a253ac01b81090ed616c41c6925703f60b44199878104e6318c37587991222228c422818f282e0bda139c78106661dac26c879906ba24620fdcb9f071a495c5d185b1006e1dac08485c929d61bac0fd88cb24a2136488841fb914a5b9c39c853c809b172c2e48037071a04240268bf315ca24c4572838303e2187417481cd03f609741018ee72a7e401a0fdc3051e2501361f1803723a2042430e85cb0b9216c41c68af7009a542c3738b0529d6063c45388a52556222c4658a81267e14a43328afd15d617340fd84cd15e2174c0ed404d8b922bdc01b81090b960ba4005838d1602136449a876d009a1d34171919d23ea080c7868f251dd658741758d891e0205f476c80df2f5101361c685c915ee00dc005876d0fa21afc1b88ad10b461d543bd878b15e2174c08e8596806f0e341a7833708c6473c01b804d04e60b74492942b0816318c4aa8b0126fa0f8c0128e0c84e7013401b838d239e0cdc5bc8b732a16495cbb683e316f61d1c2e494eb24a207342318acb26fa025c139970d07f248c46e442739c120f746e1404d809a09cc2588b6e84e7013401b838d239e002c9ee8f11285624cc2e485a3173a07a462a8b29106625cc3b395610f12315a026c337006e16cc26c85db0e1a0e348e7846304e62b2c5b9809707c61d9c224888910f62294b60804d2cca2dec5ba8b650eda1e24bc7919d0a0a451a139c337006e16cc1c691cf00064f7416e893303d209cc5688af9156e0f8c3b38d552ac2236c57e88a92efa599457842738b66136404b827316560f8c6aa94e1089109ce26c86d50df224e201bc38d239e0cdc0058b61006e30dc9ee89251e220e3ca1586d5164a17241ca85a3128a2bbc37c8c2f172a25cc0f48097049a0ad426c8273106e20c461d88ff0f1220d438a4939849a0ad4a618272926b2bbc57c8b012e0e2c1219bc00b071a24d45a58be900064f7416e8925163a30045c6839d2fbe50ac8e78ae50b92168c5fd824d056a2fcc4b9883717fe5df43c48beb0ade0b6c4a88336926b0e3491f4933871a2514a1549318c3a0e3491f91af013a0ba41c181f11262080cb1d8a29154e057408991a117d124c60f883830ed20e3491f91af013a0d3c171934911f62c745c685d50ba60b445f28beb2f1e2ffc5f495610212102c466950b1ae523ee0f8838305d218742ed80972c7608149e2937091bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x505c0c7415b94521e1419783a3075e1f042328329163a081cb97410383c218f205cc6dd268d014e3c4805281232fcc5f28ae5006a002460094d710ca211c452850b06ee0b4c3b686d701221e2c9a38bfb0dd64db42d88be902120bd4185832f03d21ec431e857307aa063a048c6d729ae21944588867105a142c1bb82d30eda2e345f5878701722ffc3c48091268e2c745fd82710cfe50da05cc5d107fa46ec5f4409185d21db43848789268e2fec029c67f222900d601b8bb08013542c492837508a618dc33d85cb0012014c5a5803515c9014e0298c0f124a2dbc04880530c6e24944a58b3a8123014c4928aca80a7002433d860d0c6e1eec2298c390b62542c1ba86e70eda0b4c3b480350122056c02983a30f6a1ec4332877b150207ac46984cd0a161fc445589070a262aca029c67b01220f8c03d950b06ea114c31b800905a61b9c05c870308b61b3412583550a16014a05cc67b01220f8c22980090b96187405c87b529ba449a05cc67b01220f8ca85837508a618dc0048035181e172c30e8c390b620ec4081866529ba02e40f59031224617b44b241038cf618744928349040a542c1d783b11872002422987910c4e16c4000870d0f320fe401e91252062448c8659081045a10cc09d931e817319ec30e892506920814a8583af07620d2c04883e306ea114c31b8009006a172c3c88627187216c4000870d0cca53743ab81eb020640c489190cb210202e4217813b04520af20adc67b01220f8c03d8c392a16172c1ba84530c6e002401a861d0f22189c2d880010dce1c343b6878b108252f43d687b1233a240c33283b107460ebc0ad9031224642040f58103219604ec0f7949c82b71f7c0ad43cb8ba6047428c415b875e23943e04091aa160dd422986370cf6002401a8aee80a7234c4218a8105ea1994029403585a6434ca6b866510ce21943da92ab108e0cbc45f4009806a19ec49286650c4e114c00486370796056c048824f0ae630e42d8950b06ea0f645a6896911f2219cb9843d98b62112c1ec8b5d1502538460c43d988961b7412787bb2d5a234c4438a8123665f2a0adc0350cca1b9c4928c390cf6172c004860d0c6e16c455e8abf0db62b0454086b311a6056c55643cb8796219c95580350cca19ec229863721a6172c5728a8115dd0f2e22996310c6d040e869803f007a256c4b689570df6191c47088d11502257a080cf7f1f9e06a474040e98baa174c60a40358b9600d433d861d124a0b24102950b2d120e941d984532e1a512c074908a806b189ca8586e7124a30e4229867b0b9600d4983878b0e6217e48de8102806b1874b86944b0f2216c4000870d0692519c1d883a3075e08149578731278e58742fc810301720354415803501d3040407490370c3e40c2080cf210c3e3c5a074c0e90c3e05dc6fe40e982ee380a01ac03d211240247749067210239cc2168231026a09fc15d4009924a1b9ca8587030012519c94140098dce542c2e587032e7a30e433d861d2e1a2494a2584530f22189c2d8800100124abc395930723ae0b241d983a50f16081401a80e9106a422483090712102374c2168233007a030c8c78323279a3daa074d01d20120bbc76b403581220024a8587030dce1cac1d283b305664abc2e5973d124a512c33d8453006a18dc49283d91582029458640358c3a0f8cb868dfd1e2e05dc81840098dce1f7c2b9867b0c6e114c61c85b12a160dd433286990f3e1c5426684f50bf203a436d8009079600d43b38a8107c623e446994e30e7a04021ecc925166d0f2e332867b0c6e114c61c85b12a160dd486981eb039a2bb20f5c76905a61b6c54083e311a6538c080c50b0d6a0d52074c5cb0cf6183431b87bb08a630e42d886270eda024416990d30ed2256457080770b222b7456f85130f061fc431240918b9611d2004c71509ea1c9c33286e72a16172c381973d124a512c33d861d0c6e114c004809121a60404325814f2e8e03a41f18ed8820335f41d38d868123002438a84f50d321b9c3ef89252a16512c2298091074e053c4288eff0eae3ad4022894d06463bd2048c009124a512c772400998721c54393879f0cf6187449294df0cca1b9ca8585cb0e065cf4a25863708a61e4431385b100020dd43b683cb074e002427e88770ed2434c16986db08b61b34125835510ce219428592ab108e2604540862105de07ac0f7895f07b20f7c0808091012a04148c344fd8cca13f2325c757012e251a27ec57301d22a0447c88d30e7a142c0b5835681d3025c56040099b7a36dc09b822b05de0d0442c87f9103e192c085800901d213f4a57464b8c3a0f8cba38dc287971b6c27a87270f3e1994381973d077e053c3ab8041008a5e5432590d31356260c4e180970795192e4a6894112de251c16b89af24da0bbc3254715924a1b9ca8585cb0e065cf4a2584530e5e0ecc1d288628b97172c61c402380460094173467b8cf61a3441880648cf72be431b8453187216c4a858375124a1db498b8bfb0b92025c5b98c55186e535c084886710ca21a444588a5102646cc32bc8ed0322306cb998c448c6f19ec346950b071a2f54a85838d124a2d0c32b86370cf5195e168867b0cca195ca85838d06ea31f456d467b8dce4abc3b686572a160e343138bd708a624941fc91a5106219ec38a8837108a294c1d1883903e22b341048ab0908b) (ReplayFast.packedGroup 6 0x3943b681910b6217043e7936d17da1af4b5f87348323042416980e5049e540c008837502ae19d443488130322025c5f944dbaa0603943c5801107220e34004876d16d62fbc8e88c530047185437586350045131e022823b00ed11d6a258a010f610f6e084876b0eda4c1c3d6832f0ae65b3a15ec1cd02ae54ec33a40e580f20424086878b0eda4c5c57c801107221db48ce8ae507c601ec072410d8f1600441c8838d0eda18543758635262e008a081d3c90615008ea5e80232cfe0fc4081407980220e44565401180220434565807900222bba03cc011057a01e41688ad0857b00443dd803715b501e61ed81090eda1f4c2e48011057a473c57c83e30ed2183408687d10d7616c4986803715b60de403c877b08022bc21edc1090eda1f4c2e48011057a473c57c83e3021a1f4435d930d0f164674072d1f51e5501e68ce91f51e1900463b687d30b9200448e7930d00f200dc1ed803508ea19dc07244758012004403c803707b61db43e985c9261a00d43b687d10cee025c1c191d108ea2f021edc76d021a4c345a580370eda0434986809716860df41ed447589b223721edc1572cb5064e3c4930680f300dc3b687d3021a00442d891cf261a00241ed8b7117a601e45fb8c33049e535c04b810910ce2194434882d108e204cb5182f52516064a1edc10d239e2dcc3b687d30b9200442d891cf261a00d45ea83db18aa0ddca6b80970212219c43288691116229440992170cad100628996c3098d0f7e8fa8a53022a1e24a63435d840a537c1a487b485cf00dc13842c38692081215ec10d00221db49868035157909ce0c1817d1dc509be27984ed00ed07863b3876b16e5029615a80a48317062c6e0902503063b5a0c5c4db02f209ba0add49122d904361a3876d0fa21aec8e787d3001204340c5831502b64fcc3da83e104821a7c010864883171d3416f83e1260d056e08695650ab2052c010878b03fe0d7403a85fb0b3104361a394d1062215649f540118eda1f4435d81e100220d1ca6883110ab21ec2072cbcb177902466fc8f1302ee40aa008c76d0fa61724008407995f20e0c5b84011812207841ca876d261a00448e7800901ca056c03c818b021a0af41be82c304e649c2161c76d072a4c3400891cf001209cc8a3970d0f6a0ed4827817d1c310af6004909922de388c1368272821b02443b6839502b6039403c800903c24c3400891cf119e523c221843d0f6a0ed4086905d02fa388a086c18b06a20434708817d207d043630f810c83170df457c410da1263f040868eef0a6a0f7a03cc15b012207841ca876d261a0044004907f1bf64484016822d0316523c2828475088610dc21e841f094209ec3da9119221e44341da803f205e030c09d947b00ae1fd4442807908023a3414c90b28317056c89083950eda4c340088dfb03c241fc04891cf0012444c15e910d2e1a1eb40c5878915e6315c3338c54857b11bc30f8bfa83171db43e887d30f6a0ed4389415b81ca0d3c048876d0fa21ae41ca91cf261a0024122815b291e1a7c3c496db0d9e27f40c59477057a4bcc0f5415b872a056c3d092310775056e1ca80910882111422380610cca03943b687d10d761f4c0c583b502b60b9c3a9942106a207841ca876d261a00441618db51fe63fe4136846f15c90b9e3b687d10d76039435e875505ce007401084fc82b703941a7809105660e543b6930d00224bcc8898dfb221a11bc0ad44fd8eda1f44072834f0d7a05842d743df869e09c2173c061069e0b9c00d80f90d390d560be8db4858741fc1a88fc081cb02441ca876d0fa21afc35e84fd01ca0b0ca96836b0e9a1d4c17286cf07be10ec22083d306a90f7ea9687ad1fe20d56a938026858702441ca84fd057e1db43e880e5239e0024297832f06960b0c4c783548587024429783b5072a1db498680110a3202441ca84fd05861db43e880e50a5e1f0498686b90d7a00241ef85f1001214bc19791cf06a914be048839509fa0afc3b687d101ca473c00483bb03161e2429787b524624c12297d23113ed13f63b6930d239e0e5400881e1006e13f228cce19222605f482744fd89fa2ec45ea8a7b15b513f66518b3488a701bc2294475aa4a523c229c075059902463b683950fa60ee41de834b012254941f2c5fd03a50d565ed8b4317aa2b6c39c83e5130902463b687d1072a002498681e1077a0ee41a58355006e02421fccead036a3eb2048c3950d72473c92081d301a20c3c2b2809121220f7e1ef8baf17990f7e2978bab09ae2ea21aac76d0fa617241aa43d99f963fe4387900286ab0e541dc83bd0eda1f441aa830f01a25ea21aac2bd21920e543b6930d0022078426282bd13510ca61348df4857b0df426241e1872a473c0f08205069224020f0d1cf072a0d1c1dc83bb047a07fc01081e1293e0c52138cb6115de0f6c5e1424b806e2f6a103c5e50bc645a2072c6bf0d7203920f5cbd1173a0e5c594415ba39e1db49868ae5168e2eac4628bec8123024405cc39d07362e2a048cb1907322c2455781f1162500d65728091006e00d45d882e90e0e014c3c4876d05a60ddca6b850b01722fea01ac03505a62ffc0048c0115ca2fcc04886d729ae219445281eb17d61e2c0ad8b8c83d723b45f4415ba9ae21944298847114a142c1bb876d268e2fec37591cf26da18d42d8815b0f6215cc5f481090616)) (q (ReplayFast.packedGroup 6 0x10068a38e1908e645aa1efc6b1094e128c74f43dd951a4bfc4d443db91de379a1c7c69b087647e4a9442f5887a143a132d0590312373a125d05902de3b920f0c14d01be1d7a0efc0032e71003e020800e8383077c0fe41938106022415640a18c62411a03cc7ed0b1a29ba029d4a92a1100d65d1833318e5008e0cb8a6c8023144c03c400980220e341ba876d00a602840f0876b02120024011950315b62ec436b91d1012e17045ea86eb26da17245e88e8909b250e2011c009004600441c68bc880131db40e0932f03c20b4c3dd80a102121dac0298035004600245788ae50a261b542e0933315f218341f184010a821dec453930725564bb2004c76d03824cbc0f080a100a600d4008839106ea002417a81932666002c3b6932f0212092c5fd85c10b923cea0c9c51305a604243b591d1119a0994332819317fd0bd63b681c1265e02840f0802300220e4423c8c4523a22faa0e0c1e10142008c00883910eda0bd4578847903810bd60f080a100a600d400883750eda0bd41c783dd18ae1e0c1ed43dd8f121b8c1ee930687b7144c16987bb02121dac30782650fe2315442188a10dd64db418593170b6207a45f984770a810e3e17a824f01420784169810900220dd42db82bc85eb028428981e105a61eec084876b006a1db457b85b70aea3a24450931715ca0bd43bd8783260e2bf433286e300f22be217ac7f10a36183c57c86e315f9099630682d30f761e0cb45838e83c3014c0088375071a0e4401180a10eda2d0c59d84db0c4a1db45658b650f0e144c0f0894b16dd07863dd932f0a5a2d2c04b85c926da2dcc0f0860d0fba1fc413242e7a10a43ac1778f1c8497512c1ef40a180220e345e1801107220e343b68aef172a09c49b693170b922fa44a58c2e80f3170447c405380122e8c004824b00220e440048b790012008c624800900220dd401a838d07224f4461e8b011136014c63587890dc64c1c2fa8c6280a7144c3b587bb27ca0f6a01ac02300220e44004832f05ce17b401a807900a62de203cc009006a30f2029c2f5109622a462485c911da316201ac5ed00220b9c3e6832f00460e4401a80a100f22b4457882d30ed6144c3c3805310860bd2029c7bb0fe218343078af900a62bf203cc0a100f1080628987870aad02862f6824f006a0044197839106ea028459d82f505a6210c2858674814317b401a87bb00220b9c3e6832f00460e441ba82d701421e2402981e104022d945b985130f0e183448283db90ca4efa100c2d70b621db417a884b1152070428988ed07b617241ee41c1988a474498b8bea814317b416b80350f760b9c00883af07460d24197802307220dd43b680a105ea2124425884d255622a42e481c1188e11e41c78c4483831dac289878711da5ac439f40a1849e2d945ba8465162208045ba87bb0ba22d54385934d0142174c0e045d18ba22234312d317169500d657785ed05ce00441c8876d0b924c5c01a8b4516b2252c59b40358eda4c5c17385c90bda093c00887cd0b620e441c683750c4a00d4a6b886704e230bc26c84e48c4b59642f645f19d8a3ed40bb8daa80a71db402945ed80220e342f68bc280a719fc0299391234a1c1c9bf45ed80220e441c68b4305ce0cbc011801107220e341ba8bc90e7222bc42588a911da17245e8426587c6234c413888715021124132870f2cc10b9e008876d0f9e0d241c8936d040a1bbc50082e70be217b45728bfb1696188608481f11dd917c6173936d0eda1f3c37785f12ae200441a48391040a0e34310827115b62d0c6068bd48c430b9c9b6876d0f9e1bbc2f895710e96144400883911402008c1c682712672078426d87bb16e631145cf81090c4a1e1c65a87f085cf1db43e786ef26da0b9c2f685c117f50b9e008839126da18842e082e68c434db43b687cf0dde00442f68a0106920e441028ae50efe14b230fd0331e3a058c7f544c5898a2b6a0f2c1e5043117c63b685f10f9d1876a6580e28be31af42d345ed80220e44173403580220e4401a8b448b97045c4e08195033a395a297cfad064243f228cc16902c63cda26dc2d305ae2cea268c397171911d60b581651dad0d6e069807683eb3b9476781951d7907667fc819182c63cca086c22b05de07d2011c02300220e345e18191049e0434011801107220dd40ab81d92302202c285835b05a62d820ecc02309b630ba0c8c02315dd0436a81802317d1039606880d3077d008e00883912a0606445a581910046540c072878b00220e44004876d021a467423a83e303b2025c8c594cb1c2107661f185db0a0a31ec2ed850507c601ec3228b53012e1eec12784d103b2381c44886f3013a1f340404475832200441c88b72832300441ba80230b6e064416980e5049e0b0e08482bc83231e2c00883910eda11d4011810d2a060394008838d0012064404b851883230424086950301ca1e2c0088391071a0dd45d68773119a199498382c30321146608491d117a6136427ecd952c3a3cca0c8c77f1759008ea81878b00220e441c6876d0322136c59f80231795136e3c580110eda136a0c8c78b00221db40c884db8b161ec41d885c90c09064600883910322540c5a385c101ca136c36b824f0f761e2c1ba80090eda04345b3860d0ece0f8c03d94bd059e13f4bc7918b16d20554bb594c089fb2d1c5a7973f0dee23c20c8c1092a06) (q (ReplayFast.packedGroup 6 0x61471047998f321f7a338c6711291256ea53895a92bf1ae435f82a892b7256c4af816902fe36c24afcfbb02e637324aec0cb017a3a8228cc95d0a323eec0b78ee28a3314640bd8eca92bb3ff479b816320ad256e70e8ffd02ca415a10ec1dd043a0b7c18949598a7e1b6a4abc3670741253e11e894e92ab582436d4953810247723efcd8b02fe3cb23eec7dd0fbe3b723eec7dd02ee05ec70b494f8b2e0812465c16f119521164a78845033606847a5494f9f723d840d6905691f723ec7de8f65035a416a4a6c0d526bd23ee47d819503363eb2411c8231297416470f81651ffd25265fe8bf8928f111c4a2d5290d35250e1a383c091ff037c2ff88bc91df23fc7fc472d834a068472445f5a94e17d2358c84910f205ec42643df87be1cb435848ed91da23bc77248ed82f623b249eceab12733eac0db9178926f03040668e7e926b007c1fa4933910e21e40c2884c92633d9482d81b71cd9248e73f90df0376434231ac63515f1246637c891e922f031406390d892233ddc86b81b71cf918e631c902e8cff19fc42448ada5b6304c4568ece921f3e848b681b71d45242e6d081771d79119e0bb84668c4f00241c940bb8c4e02ea484c9091b323d5a484c90902fa05e42f68d689213397c7418090920f05f40bc8d94920704d40978ebc884f10b4213913e920304d409c8f0891ff3a8c0d8916c91f73d3c0d090009017202c0b281631b051dee7ff8f3b02d6387a364c77b1d8e1b247db477b8ef61b240b28d8c8ef71dec76e48f99f0640ba478c1c10d9919fe443817710f117d642485f50dde1c3c33f48ef83023c52476c187205d1f8e3f1971e91d30b8c01348e5ac120efa46ec07d06c6058233fc67f209d236e8278e1902ee3cca469d0231eca0c8c80b48af8e1e451a125c8af04963cec0b48ece91a31c3c757482782c605e47f047f5825a04dc7c2419190920f640c88163104d189e06486268dd7092c3fa86ea915f092c0b1817b1ffd092e1258fbc83eb07d445792d8919706140c38da8918b05ac0b68dfa917f3b340c18db2915f07d40b188ad82ee36d2454cfaf1ef61c3c7d048a78e1e44f2451c327064643c2450cf931ee20c7c7c24893868e0c4a448c2ed21e122364748ffe911344747ff81711c3d1fb63f68265205d1bae88e81671ffd096e42483d9032a096c375870f1f5d21ee43d8fbd1eca06ac81c48879bce388c3878e1890f721ec7f7819f1e9d21ee0cc937690f33bec79f870f1e6521de00183030f5d21368b590dd0e1e45ea232d0dd1df614dc86a402380461194426484f8012173a426ce5b033a3d3a232c19708c9019e0698066903f1f8c40f48279df61c3c79f46eb8dd63f2a371c6e323b507660ec904e8b97209c2e588931381207e40f905883230f640c8884890971a2c03b4849a3c2406a422cffd032a3ea23fac17b030205a476142ff85fe4e2a22bc497087e125c00f845727691fb63f687f51bee05947ee47ed82ce06043f64843a5d216ba0f2d1db03ca0c5a364c16302ee36b224ec6bb0d8e12722cbc3150b2e0c4204fc6c9013d20e65428314906f10fcb3e482b80ea20aa41ac2df062d20c6037806b0b3920ae038859c904f172c7a5481f92163b240b28d8e88f305441a644779dba060c6e3447388f211cc23b8da31d7d202e6d381771d811f160bc817d1b191cfe39f86770da6248c3e247f582fe05a46d447f1848a0d6a3f6c17d1b5d1f7e6e3818520951f766c6817f1e611e660bb817b1c251e1609c91fa8eff01b499546db8f0a1b6c3bf8d7d03123b823c2c78502fa05e40c08d8e8f0b40a40bd817f1b091dfe0c38d611b951b6e6df8d611da919c6338866f17e919ee33d86da8ef705ac6e3400d81c600323b9cb4909a62d423b6cf7d21c20c9c8514769834a065c7fb475f834e0694748473f98ca31b462f4739805600bc0148d888db71b6c75881311da501ee1ea807b29a64e12238c02b005a00a46bf446d88e211b2359c6b31cc900e601d80388e2700ec389446d947611b472581b51e8119ee09a867a8e6b020c29d4715845608cc8354713807e00f47b74039807a00e471c46f7808a08dc03b46efa03639fc0ce8f7a8dd7406c0ca8f7a840f262474c9039033a3e4a0adc20702b5174611985d08cef19dc62d46db826e04d40968f5486b701041ad447188da11c40d1819f1c691b3e1cc8b148ccf08f412183108177199c72e80bb1b751ad606380c11ad91ace7ae81b7209919fe751819d1f4119ee09c812f1d6519de3378c508ccf030c05e8d708caf06b486f464b8156038a324c2df05c22a1454d83d28c8f417c3b08d528c8b02b4071463782623af212dcff9209e06547d0408784b6021c15542b7a7fe0ada245c48b2a6118d6338866715f5189e05f80c51ad91896073811e8beb3ebc0ce8eae8bdb06940ce8eba85eb035417a45d18866555a2dbc27d050238a22abc76f2349089e95782c5061d088e2ab82270462088c85342278aae426c11390c08aaf0894119822f213d150617682f120e114b6b4491dd0dda020228dc22b2b5d136e11b82148677565419d447988e605f4484447782da05c46be44739f6624da238cf471f6a0674729446d88da06bc0cc81ab1c6d11b651d8197032a38fa232c1950336391a011c465004629a2232ce4b1e8206dc7dd44018802119470f846d1c211196237847122a1) (ReplayFast.packedGroup 6 0x284c4d3839713dd027e2da9762801f003c072870d075e0ecc1d281c3013e185430b870d1a063f6c6ab86770bca359204fc70d0386110c3a4874f0b4205142138491013d07d64858f6481cb0a7407281f5001e1c34004842723361f34385845b052a159214ec0e5001e0ecc1c8944b053a0394004958b0e1a003c21387cd08721276974829480cf0104033429d853a1f8a229c65d11cd0a7e14f920883bf077c28284d717c90bce1908f08853b582412540e585e64acc00782f303ea0a741d783a501ca11448c5960701060afc385829509821bb42ae855100ae16443bc4439801e0ecc1d288f6884f114c28b85a086f7173c2d542f3853a003c996979a8553066489d429d801e0e941d98207028a4becbcd429385260a7436641f583ea003c38684430cb20ecc8cd870d291e1964228848d0bea12ecaf241f5a8fe1c3400784432316196209ac1b11cc5003e00781350e1a07d442d844306f6272430a86170c3600241c882031ace2e0431a413586f6003c3a481f510b6110c17987ff0c2a185c3a185b106ea15ccbcd81351ace109c39f82a91a05109e66981a11ac904d6386885b08862724b1686c10d8e151421c8515296e132c23189791a4a359c6818cbb1a9a04d421342f3893a55520fac70d001e58b43a186bb0c2e251c3fe8447152e292403b87490ea200240fa958f117615341c941f58e1a003cb1687430d76185c179894683bf1364282403fa47209f41408e7a801f07d4007814f2c4a19243c587a5074e00fc28e94bd28de500c9e2866d00ae00740ef94110d5256a415389230c9e13144db86b1837206ec724464f9f261ac489d4649801e07d40a782f32c4919067918e0502d63fba1edc3db1df518f62ad863d035606bc724463d9cb606d47a7455b9d323e4c0d48fee83eb07d431e89dd0ab518be324977c8ab70dec0fa800f088e1c34b1296b700e20514351878d0c5e173c4c0855a8c5f18f400781f52c4a05441df83610e1a111c03886a30f1a0514b5b86ed0a3a1154bc785711182193424c862f2d9502ce05980228c7b003c0fa9625028a23ea2adc51d0f961f340ef863c8807279cb5d41f5801e1e944c4800f0f161e940fa840308cf529c011440380fa015a0fac5f50f16003c3d286fb03ea020c02b43c582c6119a006c05700fa00320efd4bd03be4e2a179c0092f35003602b80830019015ea37816106c652f2007c37b00ae1c34221800f2b1616840a28151118256b42fa84430a1e123425d8919077d015e02b89c1001e562c980899a80af015c00795532b161f5c33f40bb82d60f6202bc00f12ca22a4ac587d703422122007c591001e4c2c05d800f007e25942c88057074e248a02bc05703624bec1ec42a987621eba05dc8a9001e00fc4b280bb020f06dc73f40bb836e015e4688ea2807f1644179400f8b221e2c2c7837b0a8a156c2af8403109e127438688491392118c243800f017640ec3208ee520ba406c82d9049207e39b411884ab007e041c154400f9092003c10f870d117a12843208dcf1dca406c824903f05520314083864e807f00fc3f4805710e622141e24825845a08cc111831b20c9193e01f882488070dec2ad878b0806268c98385ce88071c342c7837b0c9e27242ad855f0f1612742a28463091a121c43b8901139e109c86f81a5034e39fc20190d0939f45f40d281a71d5e100c89e4427884e273a480c9a31201273e11880c9007e1ce43f387e910fa21cc1e283e690ef458c0d281a71d3e44b4201c8bd01aa12ec48c43e79c2205dc79543c5878a0f9c201464f8ab6164497d899a8ab70dec3c5870d11f6193c2ad88488c9f23ec3c5837b0e1a27142adc84f0bea123445e84bb010655dc29d83650ae21d14b65449d90ee512a1bdc49d06f657346b1449d893a156c4e784470c9d273e4e7849d13a62776ac5930093a7156c24e96250296092a498d32b0beb17d449849cf8ab61274b12814b0fc5270606b87d68e5b554c3f146b1836e06e474c45f58e5a514a2adc49d2b1627043eb85f50ab65d4ca3285a88beb1ac42fa89c0938b25944e1c1a111512706358849d2b161f5c443884d02fe2122358c49d0e1a466c460449d8d6212743d289888d631ac424e87ab077e00242c895cd03a603444ddd1391f5606d4755449d893a213400495cc933721241ec819b12c91ac61d3878b0a3a156435887a5296a26ec4cd87e29377008ca5387e28d630e9c24e86b0843b4f1c10e46478db2191a28dc1370a3500063c8800093530504179449f825a127a46ec0f911b9027e360809e8c4b04b43124715845e1c52461c1470cd91ad606586b4913f08fc44f451f8e96156228ac0411185116622c851e851b0a3428a49698b8225a237dc14b2b1112b637d84ac913b1d7444e41f3845607ca3b8c6f50ee1141660b84d317e512762c7870d1352466c282948b093926a68cd89a8936f3884134909693670d841df49ad87362f5a4d4c58f0e1a522c4bc878b0ab21f8a453c8a72261268e3d4898893371d54a3788dc931b01dc54288ba93131644a0842a9a09255d481f420d841a0aa224ed62d093926163b786950f5d260e12081e693034e5cace857092f3110c4b8c0df0a191fbe32a87ee917b035445e48afa2ae22bc86a496f84fe377a4b6c4470f3e16724b3cfab227206ac7ff4965a2da520c86f494995ee0ad459447df9e7a)))) (q (q (ReplayFast.packedGroup 6 0x44233bc17f205d14de29f80f901da467c419438595ea0e0c5b6437f97ce2fc42e08c2c86530dfc1948385253d0dfe5b68b3f06fe2b12194caf506ee2f3a09ec5371e6904e6099813d1ea904be09c812f1f01099e133907b06524312335d1731f56152c8b0426584ca05f40c08e1e8cbb23b482c81791e75193e56386ad15ad10362068c728c931bb41f0463581b65192317cad107322b6a310d3e11745099e1338de504da41a2133c26b04ce375a30dc2b5164918563678b188bdf2f246158b99013231322e8c13d0ba117ae0988f5e8bd31d8c3b0876516b5179e12c839f24ed17969f5874d233d177e21e843707a516dea9986da8b031b842f7454d8e4e0f02148c29118ed134635f82aa85b70b6c61585790aea30fa248c4910f2d113622684d08a7b1d5c3d6450589fe13e403b44d1a0b245cc2f19178892317ac82a85e7209d1136226905b0bd245d20e1c697038511362ee85df20a910362068c3c8887000c28e862e8873026461e44278d7a1b0c397430b9fda3c7c0b58e0085ff3cf4710817720b50be68008e2102d63cf2158c2b11dc637340b58fba85031c0c2dc427d85f20bfc13e82811add0bfe4b78d7485f30b1c0b582f904fa0a0472742f99ca609fc7e142c78b6e3bd413f8e2c85832c742688bb085630ac476581651b210ac60bb81631b610a76380829581ca599a0edc0d50f65063e382979681cb111c2218730813f4544aba91608003002400087510e86027c3c5883f0a9a5e6a04fc393068e00043a887430f165e6cac7831705621eba02bc041008e130a000c001074a16442c783b300ae0e9404f918b2c0e23da04fc3a5241223da032c2c1058e01da02bc2bf144e0d6c0218206801b120c39740018f160be42ac80090b1e0dd42b995cd001a0e2c02b80010b9e019439884cd2c3a027cb8680e515de2d845f48c370dc24f9c04b81f11252222c416858108f503960728ae5159625f457c828d02aa26f2072c763284a24a4493888b114a211c0728b7316960f8c04b844881cb23640c78bfa813f1dbc372829511022612032c0090b9e57340328aef16c24f9c953809e80cb1a34a6f86650872141414e94251256204c0848621039a511c5fd400186ea002417c800d0716015c3dc95cd0f1615642c8858f08c61ba44da92d3000201945778a5d16c230ec52d8c2f18121b849f3860f12524aac416809f0e624abc27f8b2500ee1f0412691df043e26142268c3703e23074539966d0cd64c2c987886d039a029c0828e26813f19943468a73186d019617c89b50dd20dd4004800d0716015c3c585590b1e027c39892af09fe0394032876f0f5e1f0400b889e81cb13341c580092b9a16441ba857326164c3c0728af715962bac08481cd1c4e029c55b40e58ec65094493892b114a211c3f080e5031e2dbc0ed8b54831f04240f8853d0e7a0c2a072cc5503b6306a04fc3750b220be4004800d0716015c3c5868d0f4a1eac04f80e50eae1f5c5e389a681cb1ba41c595cd09fe1cbc45580e516222adc59583d51839027e17c800d071626d42c785910d1a537c34c86e925a609ec10d809f0eae40b405a928113aa28f454780a703e239ba04fc27b0ae60be4006838b136a0dd400495cd00ae1eac3d2868d0cca1ba4969878b0ab213fc39780e507aa47e4b4283cd003e52cc05b835f013e2b2c5758ad102120e744ef409f8ec6509449489272556229404f40e58d864f2c1df835f2979027eb64818f010f04245b94057ab9a1e2c2ac8c4116fa218458380570b9e301417f88d92c3a531202bcc5d0f1615642c889b5184a147422a95691666073405380570e624c2c9878e2680af199434694b318d20b3c466400d801257343c582f90ab216442c78375084e189c00183470f5e1a3407285cf001a2bbc6178be9186e2694494888b2366466c604400d8f16000c1a387af0d1a1a0c34c866506ea10e42f2809f0922079438280570d7e1c844af82ab074e529c006881e80af1c14b7a88ab010e4c2c02b881e8bcb2ec41298bd481cb0dd42c882f90f160024ae684270c4e000c1a387af0d1a1a0c33286e901ca297461d8c370eae269427f8929115649ac59289af1729039617c86e90b221e2c213862700060d1c3d7858f0bca185427f930b205a039447e46158b220be421386270f160024ae68003068e1ebc2f287630dd21a344558615013e0e6c47e8af68c2b2adc9158b14813f0e6c0ab809e8bcb1e2c00183470bca1eba04fc763013e4c442f7c6d915f1179637486830cca284c56d8bd717161d5ca1284ff125222ac93589af1631145600e97a68a0b2d2c1298b7289232c741298b2a88732fcc1298c5483b717540ed442785f200242c8878b06ea310462e8be11556189c00183470f5e2c1c3468757049e31a40e68157084e30144b488112301109e37489b509fe309445585d523a62cca17fcc0518825c342f78c6885f30be417f4397a87e387a17fc0090b9e003c1ba95cd18ea30f460087630dbe1f1c494888b180231648cd942685f3002400783750ae6573463a8c3d0ec60bfc1c5889b16f22c049f38927114a211c0c7853d07aa1cf417c81e913721bb4a0742ff8012003c63a8c3d2b9a0dd45ed81571602093c99e89210a1623545d1429d95ca094c57c429580ca1dbc47182ff273103961ca80e5077d070e34695ff0ead03963d587c1255e) (ReplayFast.packedGroup 6 0x1ab40d181991cb527a603980710d4526064c0824a8cef1cbc37494ca863f19dc190831f1b363d0c0b28f508cef19dc1918ddf202205947e1468b81ba0b3233bcf591b3a05947a345b78d1616da132c2650ced228e24684832e2d220685e88a31f25209e440882713d23b92501c07300ea0d324ffd0391e46058c7f743098da60c224fed15d030d27ee39894950e5d232e908933503fa00941f8488581ae24fca53863c8f33562c3eb46a1919636140b98ec28bd71cbc39887010d4104e644287991db606146e2412f827204bc2f5901e8c2f185c22d943a93f303b429f48d1875a0e94239416782ce23424c4c0d72f511c564c487148aa315442b541fb83f6060c6dc49df9e3e05dc81a499b93be45a23fac78b13351f56382806529251f463ea87d12b5a256231bc7f50c6d27de218842922ad0f9e1f3903e93eb178487a49f1805600bc79549dda38a54cca25811500e625f21aac3272151059e0b397771f79059e0b383548d174f540c3c68b13ea06240c38d9482eb27c44ee8175030e3b3a4facdfb030a3c524f8cfe11e2a05bc88e4985ac0618e23b6c9850eda3e1c19190aa904f209c0b68fbc8c7318e4483c9071b9e060c77249e982ce3b3a4efc70f22ed277679d8fff02da4472425c131109527560b78e4a93a73c8c70281832211273e01f90d121420a1473f49c98b1647624e0c00123b126f684290cd04d237fa4dcc6bf257926de38187750e5d26be21397932f31268e212842b227d266e2d1856a931326240b881831d8126266c1816d1b4d22fe45f816d02e2364a4c2c76d06420c7c7b64981822a044c03595aa92fb14742b4856b0f1a244a4bccddd1de605dc80747a78ad215ac3c684188d8f1b1c3d3496f8ad2011c523495f892e5a1ca53969492b31d043a2856a92a73cdc6059170928f37ac4a3817302de360a4a3cda7030a3b02491cfb502de3b5a425c321172d1f162ae92cc8d130354425442d8f8a1a248b3842d228109e613c86550df91f1621787c4827304ec09c43fd87fa2eea45ccabb15822b2404c8ab8909712e449147c5885210c48a54689885610cc8a24587885e138445c85868b1f16442c780768a831a24425437986f20e0c56644778f8a11da175c5411dd20bac77f4587885e161a491c4370a1923c658d8b2309a62c7a3d9c0d90f651b76a6f82410dda23c20f8c1f10dba09da30dc61b15dd1b5e36b8389070e2b2a48cd53f0ef524060b18e2e91fb306c5aa8be515d6474460448f3822622b2476cf051bda061487c48e7a8ca18d44188608903f207c1b08a3291c71e0c3c38ba08ecb1e1c64146a792561d949b786a711e5040e3b583830205236627d86e909352356afb87b48daf2df41c18b068c1b1d645bd876518ed031e0638fd0866f54cca32833684eb1b5c15a824d04e9040e30681f1020523468178dfb02ca3f820e2cc4b038a30a219bd7ad066e18e2458d55311591a2e70f911d03063cea339d5a509851556108868b2d051396272886687fb308c3398c08864b01dc4f987f6863b144c1fe87831252249c93588b12d66245418e83250cca4c842aa48cda42e2c12460c763270122f62a485471f31229e3a687b0913f1e1c47a4767a2323e342a4911e89cf1d9c27344ad87fa12b2405c517077d09ce4058272910b1e64821429d853a1cba19bc183066d220678a902f02c63f8243bc14b2d790ade11782b68f930e0436987c88cef37ec33b911c8be31e8c1df42f785ee439223ac5f108ea37040b18d8684e73b4c6de816b1f61024613980908cbb23b432e911c84e709cc6e681791b2121ce06c908c90db0f644248165110d216e12e82e303cd21161c9818a904b1af436187288fff000c18a874d0f5d1ff614785a88fd31d143a587ae8f2f0c3c92247159bd23bf40b58fcc84531c543cb9073045243023f0c8a721a11ece2498952817721e405d888684fb09f46f047a78d7a1b0c22a968c8f4315242a38f5a84f310ec13c84c68f2f08c4412457980e601ac28645758af215f42ba8b628af32d5c2bc8b5e89ab5a4c26a46c18f2e1b047c781a91d251b060d581af1c85056e3d0815b0d811e860ad90548ea31d447fd46918d221a3c03b42a98552416a3a7c74f20011e5e72a8fe9036a3d223a8d11902da3cd23a7cf3d02da447a3a4c4c12c26130a3a1c53b003e56c239fd0c71d1609fc85844cf8e7e0664267473f9fda068c72c473d8f4e1e843aa46c1a0b6178482746ad9f7a39b40d790388bdb44ec0cf8fac830317b4718417f889a1b3c226817f0d8227ac0c0815f02ba592436c802708b60b8c2cd85a7269220cc3a586ad27d654ca356c6db2ab623aa0c0c18101da1b0422686d908b6169c3568832830305fc360815f02ba592401382e30b364d2436d955b11f2061c0c0969a8d8357348bc45379d2e3e440ce903482ff11340bf85372da21b6229bc17f089a1b0429b911a8d8311340bf83290a6e2114a9a95010b572a2c18a45378b5611541bf417f889a1cf4419817f0db2116c2d387530a4a467ca9a86c102c2020c47c417f8e7a11343608537223640ac0bf8df88e7b113439e86d908b6169c292953312b11cf622683292a6630bc88d91170a663c4a36ccc430bae305a367c00910650e161c2838707122b12360c6c107120e0456a46c195ea0df45e746bb8f6a1ec43b794dc8d5b1d2caed93eb0696)) (q (ReplayFast.packedGroup 6 0x13245aa430f987e300c611844b18061b7c530830f152e48b22f9c4f10a02140c3e095d50be611f43da84190e4e26ccb5548cd8b362932392cd9f02ee3aea38fc9b307161c7c3928a0907751f26304811309f613c43e48a5290df0e2c55347c98b361dc63a185f48c1b554c30645bfa61e0a9437c41138b8e044a23dd35913650cdea2e851d29ee08248cb421d8ad212e42fa420981e64bec9ab92ce83f71e2c00187b105f62b62089c1130c1213342d881fb180230f410486df1a6a24a4445821d1842112c23d8097160108766008c3d1a6a249c423851d232e31cc61e8ba3081a414c5498b7883f7044c304821d066e0b6428e81fb13ba16fc306c8ad0b5e036cab745bf8e8618320fdc2d90a3a13342d880030d5634dc0fd85bf0f1a5df42b592fb15151aae9ee838b261e2a9c306d2fb0be90cde30481130a3a465cb0194f709e616c410e8a8f240624ac40989210a16133430689dd066e241c3558d370b7e290a355c9dd120e0bfc28e919702aa05741b0886f11ee2a7443184b926ae069c4f493428c1b13345498d37161a16fe3b88a4e843b044c304847d28ba10dcaa9821d05b216fc97d88ac843b18245858112841330f460084cd28ba4fc454889291616222c16c8c210d56318c3b78ad483f730fc5d281fb0f922f7a0fdc2d90b6207ec3068929111623320fdcba51846000c16e93dd07165df49878b31043a2a9c6378209014e580ca34897903f605e47144b0d82aa2e9458689211256142c4098c8d17be2a4c5bd838710dd2a4e5498a7327ba26cc28b9468961b30fc6018a6124592c2e23e843728ba147427994f7232e1f0496792fa8227171c0894aa5929a17d2537c5af25de008a3a1c0d52655044e30481130e85294e52988fa8e872a942848073024e24c447d41138c1213cc22d811310aa29bcb01859b0bea1d0c04193650aee05840bb80ed1e6a15ec7974113822629be2d7899511f5044eb01859b02ba29bc19b811306c22a7617f81f50372218a537ca4b0be9202e27684f30f822914b5587b5114e4facac384f31016054c45d826e901751a40768a4b23720e844054a458f6a2a74a99815314de26ce4d983c090ab30ac6248b9917921f266a087c88ce719cc522953510a9228e1c583bc8017002c451471b80161c6a41ac00b10690036005800c8dbb002c36e4b0980165c5a3e2c00b0f891ece00587b28e7b002c39e4b038016513257dc00b2ee10a4e005829295eb002ca014af380165bd2576c00b295514b6005852c8df3002c37c40538016014a141c00b0505121600584848e2f002c38b46fb80161bea572c00b25352b86005956883b7002c0ed451f8016147a2ecc00b0bb11566005855895bf002c8314add8016579256cc00b29792b56005941095a7002ca104ac980162b4a563c00b24692b1600595f88fb3002c3ec4ac18016479a4b9c00b12e502060058080957f002cabb4abd801651ba25ec00b09792aee005951e8ac7002c2b14ab3801652a2558c00b29612abe00594ac9553002ca59491f8016247a366c00b0d991d560058754954b01ac06a81270be9018eaa98a730686018a54ec7b507164f74afb83c095331b8436f8ae4952f486c23d4a9586860d145434a9386860d14137460d8c1a480c548cc0105fa2de2547c7590ec630fa546c3992f392a2635f86c50e512a0637e867e94fb0e041c48ad894f7007c012845f0d39287650e818a8cdf31d463b8ba718e22df4430866f06663c1a53bc45b2d7529ce1c5897a94db4df40484a69a99619ca533d3a3283d2986582838918ed296e04b80a71ad129665ee837d1605295e1c48d2e922b166c103477d980a31a45838b7d23a23102129c253188a2454630420197ca2fac5ff8b8d17f62fa4100936313491bd63be86f494a754d451b418183025a6224ed2090016034c24e40b3aaa60454089953300d6006c29291970165293e5d08bd7013230ea37ac6f52f1129365268e67034a06847214a4da7724142525c0832949287650e8090935b26b4596486f90de300ca0c8b0494931afc9fb4a4788b65ba2522c673056106460c896891159270660184d3184521567a68d9f02ca3d8a18ecbc515ae2f5c5db831d178106660cc89c102ae30245f28aeb10aa30924e0c4d3180a134c5f48beb171a2b944e08bfe93d3159c2b4878d13d24bea521d4f117bd28fe5c690531695233660188cd184528760d381bb143a3982267c537294e277a0cccbbb09a62ec209ac199099e28fc09a8fb4947f066c0d28e52899f133c81a4a3b98ee5a7c6204a378ce622b230bc7750c2d277e4ef8e009457002c2d19402914f1d1c45349c997aa094c5e14673a862272230bc6170ce527260118127291a04a218ec31d2679270618e942492bf13a44af49559392270216dc5db05b5100e02b840292a35ee44a84637865e18da3e4c5c30f9115563848554851b1714146465b8e8a196a375c9550dd508062eb8200944b17fc3f540018b160002194c347065128861208312943f03cc29f4a17802a285a50ece27030635b250bc05d021d0c3e58280971805063e187818e9427194434d4a119c0a422c13490d0935f11544d74a0fa87a18f2503d5a50d0e275a41ac71d2a711bfe450832106a90036374800d0d991ab637286e928e62954398426185961b1435f89f30d221ca421e975c83471bfc41a82608333) (q (ReplayFast.packedGroup 6 0x14742d7958f05560bf44d99467048e0e2c16e80772fa6594c30e42fd874209341df83bd2d5e519c18082fb00065df4a4b42ab93e6109c28e85af25f626e4399870511560bf433b86e5049a14543bc835706be1e3414b89fb0efe0aaa1afc571157a1064ad48a9b01060aaa1abc9f32fa6468c3228393015e26321a9c9b9055505160a2804b0b3a5b5c223882485530aa480043378aca130c383945a863b1cecb0a9324861f20942d741f5814a08740fa85c710624f3412993cd27ba0e7c534944b15390bf612c93dd073e289c43d89b3069a586c11c967485830eec11083c083eb087405285c7049a5abc2e385f9279a16c469b88fb02aa563c473890705fe07d446d83e70342299a159c7312b420f0213ad3cd04a70cdc47d4201834240e20f4caa90cfd029610e858b279a171c0528275289607a46158b950bea0474a1881f483d3087405282750b26165410085c703d2162c1298beb164e2d9417e8929105a4a8c57842538b6215cc13a8253279a09d4a25811d03ea529c2fa4253971a2e6459d851304a509d61a3886f2b1e29ca129c7632eb60bf20f4c1e9043a02941a785950b26162c2e3840b04022e8c9e6827504a6309c08e86731f223d8cac783611d7605e47c54275873a2cba129cba3279a16c46248c010a261e1c08e86df0ce63e44666958f06c20d9c47a919f16f103fe07f8a7284030e7c5138ae9077a17c41df87a9145502ae89d903903423e4a052c21d0f7a02941ca80ab033302e430a40ab8b2a164c5138252814b08740528789015615644ff886311ca14fc3d48abc8157162c9e6878907421554502870911f617d4b5582a3015a564c33140a583d208742ca85930156289c2c582b30bf216c41008199135a215430788e3014a171c16040a5898a0e243dc80a5012e1d8c91685131252249c41689052d4609d41a98b188333171c3de81e9043a17e42c580ab0b2a164c513820107424f34b44824d28b60664a25884483330d1c0cc84c30fe2581c3f4919683330e843de9209033214dc3af86b284030e849e6862110f6563cb0396ab099e516c26182008157171c05542cf938a2122100cc210bae3122055c7bd043a094c100858b049a516c2fc83a114ee02aa129c3bd077e0d1c1c9420186ea250c7c440ab87420e54100876f03d208743de824d2d5e162c2fc80ab07260f043d585570c761ae435f91db0556529c129911e81570e5410081e915c6087412696af0b1617e42d883470156155c3f486bd0b5e0554a65825312ca2e8c18e844f279d094e1ab8ba3081630f4bce8c48815708043b7821d0b1617e434a879f140a15641d0824d14d2038c0558a8515a628da100c1e9043a164c2c585f90f7a4f342d8820107260f043d58f890f7a0e4c2d882cf223d0806126945b12860d1c1ba83bf072a0e8453b93cd04a60b3c4b28ba3063a080461e852710a90b3e1878ae30f8e248428582cf138621221abc86d2b1e19fa167cba3277e102a129cae30cca1a7c3cf82410ab20c5c1678a8b02aa094c187c7630c19094e3e389210a160d5c18741e983d21a0c10e85f90b26165439941e9843a16542c9858b0bf216c44f98733084e531433287a50f561e7c1df83c106ea07a41c5835f15520f4428896d70b8e16042f487c7124e1ee41298b9516c230dc3b28c2a84a716042f487c7125249ac100825311f907a62e3821d0b2a164c4f985f90e661eac1e0879f0df61a64a628665077e13240f283750eae16044dc85b10742093438282ab01562a1418b81e90be61824306c761186d18263e3892912424aac2858623177e32345c945f38b021d8c3e3892912424aac2858623061e32345cf44c98f7a0e4a25fc6e50d221ca2256c9e72882009a224c6e5097e19f496a868f14f10c3e4e48bb085b323541e040a5964a30f45778b95014a2f0a10ec5c900c5044e4c2882680c7044c256851d061e31dc2e38c050c122e9c1488063043a140c16c89dd16fa218419984490b5e2ba455386c7074609ca224cc252c061d0c2f38b0714b62cca16cc86f0b4a112210ec60902260c3c256806305222e9c63b85c705b208744ee8b7d0666132497d812315d22a9c00d83a32a9e09ca264c51d0ee229ba10ec0630d560a42031c29109da13c48c5978f00c6277410e93591366483433744ad82260c3c30485b11476313c63b8ba7052212b443780630e862332256cc4116fa02cc43082d1195e32ccbba406389e613b4437806327ba0cde9af85f4861f044c2e38c050c12133418785030a0213c42f987c1184a313c3da95d50bae112c3328c710f0612b2187c1130b8e182418793f128ba0cdc16c8ad50ede1df2187c113189e171c3048ba7023a0c3c61282d90bae049c3398f632c0651a4392430f989e2e9c08e87871882144c27684f308b61f04aed91970b3629144058be116fa2ce4a9988610f760e643b596311936471a126d6ab14f5044e30481130f9213ec28e8501049a18344be424d8c12044c3e484fb0be62a3c27884cd0b6216943a1830f049a34dc1fe86df02aa295c3e389291242222c28592150c5e2b6c9e78ad0849b13ec27884cd0bce2a6412684490dae1f1c49489271116211c2649215147e2fa2264caef15a2414c5654449952a1c7a126cc0917ca2e445758b2107124fd404b824d1252249c4b4888b105a211c60d84492322414c37283d503d2) (ReplayFast.packedGroup 6 0x4c00b8aab00120e34285892524ae47743a08745008a172402f805d069a0054088805b008e01840e985391066197c23983c102b60da42d28aba808b0e34004805d00b6017c1a685c903a60eea00bc0450012005c4bb4045820225dc08080178e1a0f944d0801700b6004c8ee8a0d06fa094400a8041008605840ab839b06b2219c4169201008a288c3298a35014e0a2c7288d6b1ca609a41d38e4d1c960c341e28e24808b016c00991dd008a010404b96a31ad609fc6d2401780b6004c8ee8a0d06fa24ec02e8047002a005c020804300be04441c989cd03fa0b4c0b084730d423efc0ab839b038e074c7ee953d03da36a47288fd91fae176c2fe8105012609a4053892f11a22442080c3e512fe249402f805d069a005400981610222016c02280170082010c8ee81fd02020df4139898713560e6c1d085b308da0ecc13e4273924a016c00991dd02020df402f805d069a00540b08111008a010402183a10eda09cc1d9839904fa149a139c04500860c7c139410180be01741a680150026058408880410086262c4ec8a0b13620e7419988ad0e2a0e9c08043e580ba016c00a801300be0b1438291dd02c217c450689d90b7200244928a0b02220d344d88333115a0f944a345f1955627bc0048aa3013229722f4c047008616f68ba857b22c516b6023804322563e442a591328b23011c021866a83df04c40f743538e0a0d4a2c3c04500825d82288c05d00b6010402181d30be9138645888fa894b14743c58882891f03e4474816088df40e47f7819b22750bd68db82f488cb000c542875488bb116c8d1870315ba4b52063c46f018d0fae0d981ad1f0d0f6e385879c8103020422e435f81a2138a0fdc00103f50cee3738ac8860f008caa9835e860716442b093cc82f30e2c16e889282870504aa9812305c20c5201fc3031d1a00fc7368179142e38ca01fc1431d0a011473d80431c920ed41d5802f1d320a9c01f848e8607050c74283b11cda0c0c0a18e850086392400a957f1c66067c0b18e9911be396a181c30302863a1402183070746081a183c3031cda35e40be8e8c860735e40a18e85008a005419d8e3326960c1c1818e751d1a09b41da83ab005e0a9c01f89408677050c74283b103063a320a1c143142e38cc0218e4907b601142f88625026239ec112833a8287005c02f82e907d60ba40a143eb83fa39d21edc0431c92011c74f854f1d59050e02e8015028507be1128323172d02bea538166805f16b480d802f1ef6437c0db81b91cfe4344a5380af1bce3bec0c183a7219105b63c587b1230a2432017c141005e074c0b683a721a2574c7e580d1035e39fa0b6d0c92ba63f2c075816d1df503ae075949e805f00bc7bd81ef0a210cd622284c683df07bc86e816f1f96180c01795d31ef507be0f790db0bf6180a0f7c02f1ef6010c2b9821d21be07bca538e7f066a06c47e54335af0258fc3cd41ef805e3dec0218573043a07bcae983da83df17a4017c02f0c05041eb5583372b2500be01786571f9500be01789bf1df500be306802f21aa16f42ed85fb21be436c08390df137e3bec86c94a72a42573c6f384a1122e07bc231959d14ed07be217854901ce04b4015803b09c23f442c38899100a047c19a81b921860eac868402f87aa26fc01793e90bf61192017c9bf1df604b42de90d90c16176c30a802f294e379c48b818521ba17ec86f84a521b500be2de90d9137e3bec09686150c1610a4017803b0bb624dc2708fd11132225c10f87fb10ea127c1f582e903de526483646158942573c73f84a721bd183686e818522ba379a305c46308de182a2dec5fd21be43742de80af1df5182ebc08de6815f06dc0d68e7f1f965484ae780af123516f60db81850b7a39fa301c5ad203517a6aa98f7a8b5b16b47bd81a121bd16f6a538de68b5b437c0d2819b1cfe3f2c07993570106071c2a9c9b302c11446aa98efa894b152443843cd848e275a131c4a51c8d070e0e881cf00ed0366393860a8147162c3c580d925621d142de87b501461cc428085030f81028e051858b01b21ed4121878b25621d142de834b043a2a1c30140a38b16028a06cc58b0d061a5c06c847d28ba244c13180f303850ace2f487c684c7162c13186970d321a0c4ce860510a21eda0e1d3b7043903662c5884081471444294401f8b8e1ba427d80d90aa6028c30580d7003e073c0e140d98146007c34684fb0dd2162c2ca84550aa6171c1e681c32a4616b455480d911ba0aca051c01f0d1a171c051460996420e745c8401f803e14a4b9684fb104a171c46c805d00be0184439401fae5a13ec41285c711b2182c2ca8593003e017c439401fae5a13ec2e3860b0b26209446c86e9092a0364502823d2c220fd400f93028c071ed41da860a8be749d42d445f19cf60c8c72445919566481a2c0c9510be9155eaa9802287cf08743024237846e0f9a2aac7b32d11149e4cf809913211446021926289974d5cb6f42f589960bd4260450b871a5db2267d1cf15f113262f388ab25de2b1a262c21d0c051226169824f0ce9120654389f30e5d113e53e8a5887cf077444743d180061e2c1a393eb0f5e16443ab435f86be3b8c71381b11d7d0d7e1af8e31032e3b2a1afc1a5033638921abc48909021b32180c5890b1a27ca17ec7592a0d0aae10e85f903ea16342c489f3084e1ccc05287bd0b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c6ca5381868c4703acb8d422b81d6188c115462d8c1a529c31c462381d61f5c068971a8c3f03ac7c695cf2a4212ec88f86f90c3b06e4884460d81d63e3430682331fc118662fe930a8c2b06b47f0460d937e0b06075822b9f1a40bc0d0911e8337046c00c40bd818602f46fd40eb81d640bc88f972903363f849ac82c081d703ac88f860d1d1a06c4115460d9e2a529c462822a8b3312e4887422baba63f82050d0e70456028483f4233835a447a05ec0bd294e3a32020c0412ddd02868738225046642cc05091208a6f0b8418945218c5a0f821e4c4250856443c1e4910c82370d0c08d831289670904318946d28e10c2e3c4878d0b39078e357859883970f2425b949b2b5219540f184b30d9906962fd87d6832b3c7c75a81b71c5905ae8828f87036e3a1a0b2d55302d605940bec17d032a06840d28d9d294e38fa0cac537294e38020bed0351eb237040db94a71cc505960b5955302ca1e440ca958f207200a40e581c902fa06848828537226655f48768521061608bc11290cf21720a64b034521885e1094897873522550c2e01d861d231d06567ac817d1f0e03b47c881a51c7e020c0b0838b2a6505ae4df81658c1a05ac0b294a70ab505960b2816b1e8e3b14096802b007611bc41987911b56060c0c28fd71fd60ec41d98fcf1f8e08bc062819501a21f5c7f487b506163f9423a8fc3064647f4217842b1fce3f8c24386d088eb25548f2430b825a00ac01d84251ced065631e816b906611bc0048165287a4edc29095cd051e3faa0b2c16b0c3211d4aa99039032a05946ce416b8c3220cc004830b2aa650f40a093b703a6148406895cd02d60a3c89b430b8c7a034427186150615187608e95c28c332214a53813482d706c4716816b1ae918560d68eb502d6529c6ce460daaa621ec27180d10ab5182e5ce839d1651180e0af80128be3057c013432f8dda0cba0cecda11af206746e745e98a4a009a228c5fd04390cbe2288ae481ff0cbc07f44298852031a2dcd11f0b5b3cf40c18e208b57231c2da952a8b23057c089451992b6155c28c458f8c3e495449143258b161312018c0310e020c94036848080631c0428080308b0f26e40f0883a8a9f14748fb85af0bf2109a2a5c1fd13f5151e36286bf01aa247a2a0c2cb0619123e092957b0a4a465a21ac43512bd004e009848e88cb004c23243e780260f9a0e1c01303850cee009833a898b004c26242ab80260aaa1e8c01307a112b600984ac897f004c25f44498026112229ec0130fa914e60098a948603004c180424d80260932240c013090107d600981f480c7004c031421d80260872052c013014914a60098a7a8a4f004c2d54261802609820f0c01303c1144600985408a1b004c2c7432580260c92285c0130d21110e00984428a0b004c29e417f802605fa236c0130a090196009806487db004c4c643e5802620e203cc01300f109be009826e878b004c2944051802601421cdc0130cb50d6600986188667004c4c7431f8026247218ec01310310c3600987568517004c574428980260a220acc01302b109f6009873284e7004c1f6426380262a9a128c013153d07f60098a8683db004c542411380262a0a088c01314fd040600995788137004c53a40938026294203bc013245101860098a3880bf004c513405d8026281202dc01313e5015e00989ea808f004c4f3404380262792020c01313c500fe009869c804f004c0134019802601da00bc0130f810056089865c8027016c023801300be005402b80170a220c7401f80930bfa011c0218569143600640308a1707e229042e08952807f026c00bc0470086017c2b48a6b008e004c00a805b002e0c7402b805f008628a452e85c1007e17f445e915b0a9e3e8a01fc05f008e01040218a4d0f42151c2a481a51c81005e023804300be15a453585d314e10056023804300be15a400b805d00b6018401f81d30a1a0054080815b14bd04062eb85d31461005602d8061002e00fc286805d03a6011c021805f0ad204040e68a5f002a28c201fc111007d005602f8047002a004c02080431d4a098c2a5811d1d3a029c0d481b51fea16b40b0839f130d00fe01f8061002e016c0f68509008e010c02f8569002a004c0208a1b145e298c13184d31d42029c0d481b513263fdc4ed839f02c107b6023804300be15a400a80132a3a171c0b0803f09622974088935b14c9044601f809b80be17a201fc0470086017c2b4803e80bf017c02e80610b4220fc2cc405f8136171c030805d0026115402d801900be0444ae383f50dda423424d41118082010c2ff85f48137024c02e805b03a617fc2fd81110026026c00c806107e210020c4c7df22f1044602180410bea017402d80470082074c2ff84c307be285201fca3d0bae29aa00bc03f0a22044400f80170b86171450c403f8a22010401f8093008607f42fe89388223024c28881110bfe011c0f641118222024c02d83a70a22005c02380130082010c2b481fd09f617f404d971b0712258c02380430b2206242bb41fd808e14440f6c04125be011c02083df1479044608885870a22011c0208043134e29ac96f8a3d014e175c723811d13dd04462888093002e011c020804300c215a496f95ad0bfe0f7c51685c3137504162ac83148203011c02190451ec6414441492a08127010402185f4808b1e3c4b9401780b6) (ReplayFast.packedGroup 6 0xe1c146412185b2056a06cc08d005a0b2c06c93cd058a094a06cc08d05960b2400b80cb005a0b140bf87b5074a1c743938723092203640f58adf02ca28ca06cc08d002e1ed439384910e461c7416582c9019600b40bf83a5058a2b7c3058165103d032e02e821d01b21ed200bc2cb002e1a5c0658a89104a0d2c1d483af024254b41b5836f0e8e1d343a980f90a0a3fc42f84121868e0ebc0e540cb86960ebc01682c9001202340fe833308da011e2e7817e805b0b24165800907a21e2c2868047075e0ea400b834b0a0a1d1c01684370ada01541eb935906d900b63c582cb05921434023834b0a0a1d1c16280172dfa475c34b83a9075e4b0c1e8835d01461514004808d15120dac01683d725e500b63c881eb06524404812910320ee42ac883813b019600b4116803d2de1011e16482cb0a1a1e2c96183d1058a02343da95d50e3a1c8c023812107761ed4bc688a706ba05641b28b0903ce010a0acc62707750486004808d008e0eec16583d107260a2c023c2cb059214343da830d2baa0b14bc68697114e1e2c96183d106ba243409083a102b220d40f380472369072e00481f881431ba424a408d876602840e581ef05320ed406e808d09c60ecc4bd81ef0dae02820f7c037076a0ecc06e808d09c607bc05081cb06f20fcc55c41ef8cce07ba14cc29907022b3a14ccacd07122e22142c6e3208d09b6297913a8397023406e84e3039508de37f888083df473c2cb41cb87660ed41d6828503de08cc050888128660dbc8ae81ca8467574c14f41ef84660b14142808d076603741d681d3246208dc13681ef0f225ae49068709014214b40e5426d8766473c004962083df0ecc0f7829903f108de06e808d0fae08cc15f828507660ed41d687b505ca08dc8e781ef889e07ba11bc94f0b2e0b32119c285067a02341d980dd076a0eb411b91cf0012074c91893c50fae050417a8003106608ccb5c82e506362dec448876c846700241d991cf076a0eb4bb6894f04662dec17288b90dce1c742aa87d11c0a15d4881826d210508de14283b5075a43c41d9805507ae0a141d983b5075a08dc0a182ea85330ecc1da87ff063e1792142c3b301ba0ed41d682ed05320bc402a83212ba64edc00d80f501620db48548fd51d0a0d441428b1886430eb41da83b305da0a6417883551f090bc626d952d03310a661d9805505da0ecc1da82f102860a62178c2ed067a0ed419082f120ea08d492c90a900420c9c9db8f8486430ed41d9839905333e1419390a9053206d474242ed879207bc19e82ed076a0ecc1cc832107d645740c18da087d70ed41d9833d03de0bb41e4839906420ed41d688a1053218f21ccd5d3028648dc1cc8b4287930cf41e482ed03dd0f261da83c914e60e7458843c987320e7458c43c38a221ed42af8660867b0cf404680dd127d0bce1798ebc867b0eb419e8f228637473c004831b05990cf675e83b505e5023619e808d076649040fc433d8766023425883398dae015217ac3b324ae1a2a175c2f51f250b9687891350f2644f2166c23316f50a7e1b682e5276d08ce17585b283f30f5c02a41cb9c0a060c791419583623a62046c233039e0ecc1da83ad02860234b0394692c1225ec0b5c19902d606540c18e011aea06dc6ce408d8006073c1d980dd076a0b341e2805b059214040e5850b26c212fc22482612b7a2094a1f829f011a07e401f42cd875a14ac1da83b30466073c06e81430332156c058801b021e199c16643318ea61d342a886a885eb0c8c85e423384660ecc17a83ad2caa34cc0f7432d8d261ed217ac233057e073c1d983b5239e072a119c2330b92073c1d98233022a4864a1f818685830b047c58fdf03564412160c3eb1fae06e47a242338dae07be1d980548397165c08780212c2e14da096c12d07020df457f412d95ae0e245ec411f8f0e0cb2061d4a7018503f625d86f90a8e2afa061c77b0186208a075c78b00021ec2073c447098d030e06896d125d2572205ed05b0186388202ac055014202f481740a18c46529c02a8dfb018a43240758f8d223e0eb430e40558c4601542ed82c12232447c2f091130142107c212859903b50286160911900aa447c2f0911301aa177488e85e3205e03ac3b385db1f1a183478a812d005600ec0739727087a121cab180a103b656741e187e7094238f488740e78582446402a911f0bc2444c97785dd223a178c81780eb0ece176c7c681cb094212e425d910f0ad2039c20283ff01fa18fc1e1910d090e0bd452a82330dca187c7f040e7858203ac3b391191f1a183478a80e7025a00ac01d887f10fa1fe445a810b0b0a047c87383390fcd072e0758f8d2b9e1852050c43d043e02840a6801880ab0b04075876701d63e3402a811f1d1a23e40da862e823f18b407586311f19015602a82c1223203ac7c6860d1e2a039c096802b0076439c0f790b3023e0fa4ae1884b0a6653ac884911d043a447cb8d81ad01a20a8c9af8fe0823f439c160911901d63e343068f15025a028488697270b0622d445b88010ff2189419894a280ab0b0488c80eb1f1a183478a80e7025a0154217842b086610941e49113221a4484887801503c2439c0e5811f1012200c42f87f909164b9424f857f0679122ea98848b090e061a0e5c0eb1f1a0c8c0e590b28c63447c1d5861c8c5f0eac88442c1858208ac075860d0bf6)) (q (ReplayFast.packedGroup 6 0x13fca8882dd06e24bec2e795cd11d5038616e806106e203841a1811b033726fc4bd40e1827e0b74030837125f6052c00c84370ad1018609f82dd00061b2c12f825d00c2066c070824304c200640ff85df06260c6401383a901da4f8a0cdc2dd0d8a1afc09f82bf0596066c06f83ab0032288441d419b85ba04fc0cd811b03f9066e362813f0d7e0afc16582cd00da066a166c00324ae0da4365846d06f50b2e222872a83370b7409f819a8593087490242bf827e0afc0fe930b07790afe09f806d076e074c29c8164847f03b42a1823f062904fe1a28165057e09642a38369068a29cc09f814700450afe16e93dd057e07741a28312857f0b7415f837102960d1453981470a9a26ccb5287170ad10afe16e837126b204fc4bd42ad810614ec2b4404789d613c4023414b85ba052c8cf82dd02960c540a88319047e0c720a5c14b055a0c7416e92cb02350ab696580328487090c40a40af815e008a14fd72b092e029214cd553049509ceb248416829b532c17f404d829a013212bc973049a1192067d63f08b6171c376951d25fa493406784e90936592403e80fb07de2abc13995c104ae556a148c70d0af10a36046802e82e7129c2518e8e82df05cc0b78d9484731ae4268404d876201340048338846721e4443818300a904560848aca80af6014021404d869a04549e280570762013490c943e822b0ec402a93d5278a0ec48ae828d09621b5a02bc3492c360ec41d5805507ae08cc26a863c809b0ec4046800914060d34b0d93c50472091c90c811500aa0a4402680bb04c6193a026d1cf0c32142402687d300ae1d04ac04291aeda186413e405787ae02340e3864f0d3602ec45f861900ae19c2146c3d70b92061a13ad5cf01065c648cc4215842a47fc3ce420398e6102c8e44181a39225946394145a1ee27d487e4125937e575a077c22f044a4272050c0551bde060c7844035806a2de202dd1e9269603bc1b64017802e021416480a10296147c02d8333088e20942d340a18142021404687e281430b2c05083a52c1202140468017024a163c162923d033104960a5833e8143005c04282c9011a1bac0a5805b066610fc2238825024a0284b444125802e023404286eb2b1e1fb200bc085002e0234302844d1065021604682c505960214aa98252810b021404682c52c12581c09283a50c71049604688f6810b023404280232aa602340428135074a209a042c125058a0b2c0589209003a006c042870306762b042e74125811a0b14165821d060205141d28181024a008caad80b110ee11ca092c2cb2aa60494ad588d0830305141d483a5011a087418082c52af6581cac788f924821b5c5398d32828b023410e830103ea17e400b82c5028a5824abd96072b1e28748d185c905220e2c6278c2510c2175c0c04145826a21ec0a2920883f3005c1df41f181a61bda0d1c019068629ca03fc07f2e55067e2ed857d0f3245d2052c40117d1028e1d591f280ff14cc2984065ad5e0fc421e8600803f171420a4011801217ec05285f90b2616540518011033e007c62785d71849007e03285cd08b61fc40699607022201fa008c01f014617ec05285f90ae653143988665180a3104627801118d1067e2ca85f9003e068c2fd80a50b26028c6028b0714d2025c04882b11b9a55ec2d18d9f03e2067c4ef41f186c20e4c12683a504fa1e7c18683a10c9611920d1c55928d2147c3cf830e832f03340628e18832707d43034179839e0744046850b0e61054e2318f1100ae071c0a98057038e1f8c02b81c710463c44a994153a99626020a4c24f03d61f940f8405788c63c440a4838d00ae532c2db414982923c442e0936d04e105260a4905902a6023c788891882a7416478893d50292023c0a9838d030d054e788905927aa0524047818720b202349b68f110a2a080c00493d50292025c04783b1074e054c0bc87cf0d721af42d3852502c222e40c9819905cd05e61d383b1011a4db4788820327aa1d1498995cf0b4e1b2c36182ad03320b9c45c4153874e4db423196ab07ee145491881530e8a169c128845b01e6573c4dd415388c65cecafa84008293118c1cb9058824301bc03680df01ba17aa06cd4dd2e261cc2065c9a3229a10848af40b5872607e203fc7e90b5d013e0bf85a68067005c1c58942805b148c1e94017858a002400b807f005a0e841c98164805b0b24162802d029201fc04682cb002e032c0048423016a013c1d2803301b21b6409087b50a82054c2cd838520563a2c0cb8fde82434f341c288f881b309d40904033809e0e9401982cb058a0524016808d0592005c0658423016a01fc004953511f2008cac7815b0709013e165808d005a052421182c5016a24541454033829200b400b84230066036416295f7090e120c27c87e91576107412e825f009e044a03fc07f0293036404682cb0592005c065884e80ff005c03f8a73005a02341658423058a052400b807f14e6068a0a4c0b50f6a4f341d0820680ff005c016808d05960b2406580d9058a052403f95b711a90526004882f0f6a576c346869709660a3c1fa81792d5501fe37482cb08aa01fc24c883502920cfa0d1c455058a1c9c3468697106a01fc49a81a2845b207c36d404380861642040cac5010107beb6885f283d70ddc24441cb895211220bfc5f908a105961dc808d077505663dc86a68277) (q (ReplayFast.packedGroup 6 0x17ec0bf867e80b3022c35e920502fe1724059808528ba58fc28e85db0a8a5a042b4944f043a5674bc089bf00b20234454803b085a1ce401788af10f222a40cb899b026614d45f483e904622b9a02cc9bf2f0256741fd86b90d7e1c3421d86a304f2483445d8241005e079c05a815d02be12b4ae7823900b22bbc15a88f10eed01669b9813b00b204245bd87730eba1bd447087db01ea218202ccd951dde3bdc02c8e32811702cc042945d0e1a58fc28e80bb2f02022cb4089590ad615a408a817f137e5674b388a13014a26fc5738c3102761c3c146413b9e66451c29a9168814b2fa433891771e7e14d48ab408b811602cc05d80850bf6466cae7893c811702ccb1f80bb2f02021438685b123365924032811511fe0294b1f80850b62466c08a80bb0e1a23fc2c68589016626fc902808b0d965924bc0945d0b82023400981d1038624cc073824103ce010c69b4115ac92466c28e96810ad20abc30040f5803e480a05dc0b32c7e0f9cac780bb02fe18d43f140bb810a58fc05d94310be902ee05d80b30c0e16942e483e72b1e0214a2e85f501061474bc7863901ea12f4207855d06ca119405a40f58e1a29dc3a49607150102ee05986070b4a17241f3858d0b120214a2e958f0e1a147431c85f5093a020c99593450cfe1bf4384830b1612095c05a40b3810a5174b1f851d232e47dc2d7817f0d7a02cc10e8589106e02ec12d849d004502ee38680bb08ce22b205dd44b0ab2000c3c68944816714742d786bd0e1a47dc8cb808528ba17ecb4089590ad20e3c0bf808d12ca22a40d683d8810b1c34b1f851d2aa602140bf8121232e16bc23080b3276e5d3cacf808d01ea02ec08a813b0006158c09f83fd0716098a09fc17f07bd04ee38680850b921474090963f016616bc230959f2aa605fc0a0808d01764edc07a8115004217ec35e852903a204ec3a0878d2cfe1a6a09dd2f115b210ec4eb87790d02244a08ac1410a3a16bc8cb847d0e7a55ac21d891303a20f0a072c263074e0a2a059d63f0e1a02142d885c90a3a04848cb817f2aa6018c19281910ae619940598b8d180a300c3c086d305f902ce36a81d91382134c61280b317210216b1f919b02750146b1f8b8d0a3a00245d38051010a2e445d1811509a6554c072813ba3ee574ca3f84f725f503960bf81210b5e098c1458461074e027436440858a3a005c042812123ee16bc0bf8426810b005cb1f8b8d00a22e442258009174e2e540728085240a47dcbcc84270cca13343a1850309ce23ac5cf81cf0a15021600b8b9500122e9cb1f8b8d0a3a27b40bf82ab084e1cc42fd81d1039e05e42d78569289e12bc1e69469173e055418b813b167501460048ba701ca14748cb919902ba05fc0908115174602148d1805105561cc40688a4b15a22e7c3328aa116750486ae9947f07cd04565ca876301ca58fc5c686df28ba2e943df8929111649ac08a8b912f1e2e8438c86f50ae657aa08ad21715a103962e2963f171903060148097057102de076831681671e0417e403792ba41340608e6a801f003c2b7400984ba054c2e486cf04ba118c00485db02ae005c0a98037078e0a04059943f02b502ceac5856f28ca147409f403784ba055c0a981eb0f9600242ed8925002e1b9c231803702920934059879924620e9c1f880b704e20484a7581d3028253641f19149224606e47ca40b784ba118c01b824d24620fc49e286e7124a59fc4659709003a145411a81c1248603941408427016e16bc28e943d0332156a072c0df0e36116cbc940b3849a118c059967f0042145447940b38bb6118c13894eb0166562c9e980e5053a15bc283978f0e063a9c39540b3839a02cc6e48edf012e04520f5c157124a005c37385db006e052400491cf03d6015412193c5077a0f0412397c10741090e10282710cf253ac1338ada83d74f4c14e8799063a05441e0415783d62c040f5825d0b7600dc0a484d90486176c56d8aef159619e4a758109039a055c0c682bd0bed090e12e81490722133cb838aee83d7097c12e84d90292025c0a985bb08c600dc130837507221f343e5826b049e090c5b0827109ca07aa121c4d90bb653ac2dd81cd02ae17dc12182bd901a2322135cbc31686042427e953f016509868e7805506fa2f54b838bc284bf00dc004840c84bb5eac01b80091a6d090e1be9180847f031413582b682935eac0048149006e2f7a0a4c14900122c120a4c24300120df40a98149112a2dec2e4815703d6321462d41498486054c2d8809706fa093c004823f16f60b4c2e48c5b05860df40a48c34847f0df411f4243849e00245f4837d04862fe412e823f16f509760848c928487002444a936d16f616c42e482d302120af462d423f872201520a4c14916f5084610882a6844f03e411f414b854e089c19a879681031c2c040413f935e16ba019c04701c200cc262815b1065038600b80e500660b7402389b906e21cc421380032b1e0c540a895a12c4a1f14b6b88bb00324f749a280e32dba532a030c2410031011e9ee806105ba25449198047062a0384552837129421b2c01f40e1811a0eac2c391f2808f011c038946904c5011e023814703fa4c2a023d3dd008e4c3c0308580808f000c92b8061029613d427884ef01c200640a3804681c30b74070411b868a0d0c00c40e1a78a046a030c13f00c2038406f850301aa) (ReplayFast.packedGroup 6 0x569453b425f874a00ba12ec0030605096e9ac93b126ad06d68788e85036a3e1212aca0f0269092e1de9521139d092674d81b71f2d02960528152848f091c0e891bc848f138c28f85fb048d06a68008fad03523ab2123c14728d216a2121c34702c908fe58e8097156d08f67a781b9200108ee063943f0495087617482ef009a43ea10bd0011e9e06dc72d40c7818e1dea107cd9f036a35da059d0fd1c4202cc7d64151888e054400c41e18f6207843d640b58bd21192004c0090169080e0048d32838b00240e2420180120f5a0fbc0090dad07c600487fc83d700241bf407b801201ea0ecc009138d072e004828e83470024bcd419180122dda0c7c00918d106160048b0e82fb00245dc4179801231020b9c00918b905be0048ba682d3002463b415780122cca0a9c009189d05360048be082930024612413f8012301209ec00918e904ce0048b06826300241c9412d80122df208ac0090b9d04460048be281ff002455a40fd80121bc207ac0090ef103a623782a9034e06cc7de40e7829e039a071c6d31662170c4608927114a235c234940d1e0603fc58840e19cd2172c72b95531201034e069817b13a9034e71381691c49030e061888c818f05bc76781851b6902f60048c5d0ba6313a05dc0092b9902ce098823e814b002408e8ba681471e1c12a409981fa16fa047c2fb114d022e07486d880ff276c0b98e91095644a203ccc11180e2ecc04c8b8e80c701fcb95813d229900f604185528043008400d803c807f1cc421d86550476583c4fd8025042d00f655e803e806300c428e8063006a048403c856928ba093401e83e7022a02340e881cf074e0ec40bf808f0e6210ec26387a7137259d4a9085cc80f3018c09080310ad201e40318035007a58fc1f38165022a5e044df808d03a2073c1e6817f0e6218844e94079a48200d4031803107ce04844df83ab289e0c5405a4063806a00c401e851d23ee16bc2e4817f043a1af4361808d0e5e018c096805480c700f48fb817f0a3a16bc36186bd00620874046872f074e0ec4031945d011d018e01e80350a3a47dc2d7817f0d861af4018821d011a1cbc31083a7090a0146aa98640806b00c4258803523ee0a2c13183a700c500d601883e7006a057401893b7022900d60ae84b10062018ca4f812103a2073c2b4803514e6068c1c5840906b2028a01ac4b10672048401884b100c6073c2b4803d069e05fc046945d009a00d421d81d1098e0d8411b8050806b1cc41014031807a58fc28e858b0b1200c41a784b1006a1e342ac8973017a04840ae815f0ae22a6c1718ad90ef2022c03c817f29d202ca045c08d03860134340820f03ee092201ac031007a00d413180bd0716512a01ac0bb0ac200c41a7858d0b12162c01e963f0a3a563c0ae808b240a094403c85ff011a5e040e881a3009a109c205803511d901e6b1f86070c6a01e420586108117563c018803d2c7e05fc2fd808b07160294059408b8bf600c40bf958f01761d3401e963f0116038405240bb806216242c5803d0a3a15644b980bd02be02ec57a8ad900260d9cb2481650bf6586c08883bc817b0d3cb1f851d23ee16bc145826302fe17ec35e86c3074a109c579840b056102ee2c5803109621de428e85590b1a00f4b1f80bb2332072c2fd80b3869e02ca05dc51d024215c401889730ab20d3c2c4803d2c7e1064b24817f0bf60294059c40b029902962c68589060209f4a3389b281170d3c2058a6c806309342c685890b16147404580a50602153c09085710062106498981cb23461de404180ba80630294180854f0242022c2c685890b1658fc018970f0d7a1b9c3bc920529962af456c817f0bf6058413e80830d0e038c19840a58b1600f4206408b8b1600f43c6808b081a16342c48301014a48140bf85fb04fa5d941e094810a79029635e86c3084e5e642408a25048e1532045c55d0f1a16342c4858b007a022c05283a1074a1034647854f0e0a152c036932b016605fc90286cb05aa5e62059c27d04760d4a052c5610b1600f40478301077e17fc2fd84272409023e5d18c730872102c136408b8aba1e342c685890b1600f41d183af011618840cc8c8f0a9e1c140c7877f0a95022e50083b10746158443183b10746023c0be40798a02140c90286c30d961af4b24919b0a3a04542c681fd011601e43a687f7055e15c2045c6c30d9601e4bcc8335130501e603c86f7047a114c3a681e6810b0344ae7884280bf017c2f6905a80bf06e40d38f6480b3017cb03403d80b21624386808b0d7a48140bf80b3010a5174b1f803d018e02f405240c78d7a1ae4bc787752b7e130434d808308b2157431480bb80262b62052c70d01161af490280590bf658fc042945d016600f4a65958f0b1a162435c85c90c72029405d86290c56031ca4086fd136602d412683ec818f1474185844315ea0e4a05dc7790d364de4bbe830b0cc6104c00940a5810617d201ec0b32c7e532c059808b0d7a0164ac792050bf616342c4817f0d720214b1f85db0a8a029405e84a10eea56fc05d835b03e21ce47d08da11f2e3dc47b2821f13ee00f448180c6817b02cc04586bd00b248142fd8085265a17d205dc6b90eea56fc11080d306b607c4088821f0cf608dc05d86251e7a06e479140bb8076201c05d916d017a56e48aa40bb83720802052c0b301161af402c958f240a)))) (q (q (ReplayFast.packedGroup 6 0x80638280a283f31ba405141f58dca028a0f9c70d0a1d07ae27d80a283c31c3435241cb8e1a1a6a0d5c4f1014503f638680fc833f1cc4051418d806230ba0acc0e3014605640188b3102ae2ca42ea8b2123365e3c2d88b2d113a2c920acc0a302ae1b4c071878b0a3a25cc588803116521754590919b231616c40aa81cd070e4dbc4958813031a042459240e3964e175c590815701c62c9c592851302ae170c05186d3162a03ac08e878702b22c4466888f481c7028c59380e31649064628d8821295d013e292804e827b0b1c23541038bfe0782023c38b008d00b622f802c814730f4051813d020616d43b18ba324562c02051cba30816028c0818c73033e4cea051cbdb0816064409e81030b6a31240e680a2832314743c589730322226c08181cd027a16d42ed87630f8624ac409818d02aa068a0c8c78b0a3a25cc0c84159abae0e2c1a38263137e05b2067c5c7019e10d2081c1ab1892316409e81cb069e102c08182dd0b864f741c58b2f174625441319233073a04747d581f50b463e441d589bf0269040e5bc81ab189204f42e18387020631cc23488a5124e4cf4580410383962de40d5834f081631245d18b01027a170c28982d10f0e056445987b90dc2040c44f8c630c1e4e0a0e5c1ab189204f45ed8a8d174505b60b683c0835700c462c416d824e05920b3ca73074105062c582c8824f0e94046814102ce049c2ab8826828302341d2814107ce563c31c865d0b8e59e20a0c221002e0e941d4808d0282005431c865d0aaa05b4a3f815b1066166ca3f87b504121934486416d811a17d20a0c08d0442554c2fa41278536556a087d58f02b504060b28001077d03c6a80847e8187175c0a94053817603c4061814103a60344080805304ce44dc75481af1ff90406061814103a6034491893c510a2554c078810f0356040441987510bc223ba080c1ab01860eac91893c50282040442895530176576c0e5812702da0a7a0d5c1a30125043e061955301e21d3a006c9b90e020032061c0c303961d2c3a28ab101ca043c1d581aa818702ec061410f81e2014c05d816513122222078c0bb074e0ec408880f103a6138c0a081a3021e072caed80e5106607aca5382f903e3174c2f7410fa2f25b4404540f1834601ac093806b074e02ec0f8810f01e2072c4b341f181ae034408883b1074e02ec3bd81cb2bb607ac41941ef81ee07c20f5c2db0d81014e0d181cb0e8a1d2c558805304a9075ebd4816480a703943a5874500a61d4c06897a9062a080416041ab8ea60e9c0c3c315040201520c0c23d1fdd05d6a538375026e05d40b34179891a02620bac1372aa6017c04180ed02ea5054058417586ea020c076816106ce4d2209bc9bf293e006c07891972e9d04d6ae5825682331cc43da818081d7166c4ca919681d31d1c1df88a701d6024a000c001074a0234074859b00bd000600083a5011a017a000c51d074a023400085af2316118492e8134800300044198119011a005c098d2fb28fe233c0ad4119874a023408c82c5079e23da08cd753000220cc1d2808d023251e447b411981e602341b2812328fe01cc28b815b0cb212343ec40018a3a0ebc1d2808d03f207ec3c5800101d6159c3da876f0876091434f875b2f1e1934209865903d611540d186dd0262216c2c841118126007c0008798820f06ac7d640e78d7e1ae410640cd8116116c3a440c7973a2e545cc85ab02dd024e00f944880cb180c049405d87f244ea00fc1d100ca017410f8791003e17ec0638031048e17fc046803b029e00bc87d8f3b026e033442680e712da1e9412090bf00a642540eb8fab043a0c8c10582b503e5033601d85fb21f6091c79d8137005617fc8b591790b26176c4f0916104e645940f78275066d01960188247003e17ec2ff85db011a00ec0a7859d0092111c21f884d005e45e48b590fb1e7645844f8822f0199007e06381d10bf617fc018824722ca046413a8337020e05d4a328065003e10041ef811082eb4bf407d81610a7e115a0a8c01f027e17040bc4119aa3a08ea063c031018d033609b89e0818f17ec12380cd031217ec04685ff048e03340639649069e054408c804282a31cc4499840a823307440a78447098e070c06fc24110b5033606683a703a24c04a538254819b17ec12380b993fa05d201dc03b0bf607441d583b1009a0d0c08d81510b1210fc12380b9273654b452486b6817305d40c3853f2f0203ec97e403b8fd600ec13e859e80db06e44b2403b809a000c03683b1029e502c06f83ab0456085406680b90075033614493e3278e092a01dc14f281600bc3989131227a1f8418180cd086208c45d18f930076502c01781190cda272c7024215805e000c3988215226244f43f08303019a10c41188ba3132e26647c9811905750856001819927c647cc16e87c52a4258141ef860880db0a2c1d8814f28160eac147806d01a20a9c004952d04290a3e145814f051e01d41a485a0851f143423c428b829e074c1a3958a81bf111c0a787ab0b41037606f80dc8503005c0e78a070e6109f61a3804c81bb037406889b684e3059402683bc81570d1c1c5816480c31ed41ae832d00c1017e02f80aa83d75a24138811500061d0404683af02b61aec61781eb129654cc0314271811a0f9a135c7310a421cba133c2671cae06cc74a4267837606c47f54261849a) (q (ReplayFast.packedGroup 6 0x8c0e784c48047008401882630356008c024814f0c0d008e1188051004200c4418935f0356098c04185a3059a07d441580f500460a6c2fd804b00bd008e0cf828b0ca2104400987548043008c010805080470194011801105a90086012802100ca563c2c9859508b6008c0a095d7274a532c17596ab0cfe016419b402580420194ac785930b2a116c01181410012033ca0e8025013600440338361040e532c02c867e8137008c3038025804201940bf809b23320d243f4402180ca164c2ca8021001202940bf80252c92010a052c45b0046050403287a50f3e1654010800915da181c2d18aa906ce017a010c45b00ca1e943cf80212b1e008c0a080a50c0e168c4b994592d560cda052c06502fe026c8cc87531175019601183e6804b13cc13784c701bd008e07f802302fe13b4279839b2331008e01180090062014407f96ab0a2a116c01280d101061d2405a87892b4a4d9a012c023001200c402889bf01fe045cb5585650d8a090c30b83b10f69008e0188065004a01443cd810302fe008c067815f02ba26fc22d826703a20234aeb80b1014a070c454869501fa2b94a908e4903ee01541b082d91ef206ec7ba406580a21e6c081817f01fe008c4df845b06b2010c032826703a202340e795d70e9202940268061115247940f3410381fe46643a2874b02061802011c02301ff162c049402384ce049402880cf2f0205744df845b0bb6074404681cf009a048c3da95db00621994288919902fe1d241fd89d723ca1a5407e8ae52a421594379802302b203fc02a8361227608fc10740238b621b4c0fb82b300aa24a41b0926b027a008c471864318c22bf45ff8b75190230ea092c12500a1045e1d385e480cf164c2ca816d06921e8c3d4826f0c0e168c3aa8367077a019c10340a5822e5174052410980760592083c29908ce208a00cc20d0416006207bc3a7075626fc0c340e384ae0022070c4b9086e076a028c0e30212002402880e101c601441d380f7020e06b40d88e4900aa529c0b88da080a303dc08381b3035a04a4a5380511f2504a607b810703660652084c0e501c5041e07181072aa604241d3874e8213041caa98109294e0be2084c1af01ed041e07b81072276038c1d38055035203dc0b894a71c41030e061814881ef0424071805300623fbc80081810376542472d80f7232e0212084c0e300a60eac1d380e5001200c42939535026e085a071c2e300a503861d583a70285014e02988fb03de068c09440ada5de0a3a053c101024e26ca045d5db0116465c05380bd0f6a229c3cd808d2462032407180ad01c2174c3058af7173a25241c4811d1ee60e9c7ba40e38116576c0539197019202343cd81c7021206641d080c701c6174c08e89491ee9042604595db014e03240e380c72bb6029c045845b232e032400493f30f6a0984b5595a5237203549e2851504321e6c11b40e3a3b2022caed80a708b6465c0649231011a4f143da88a701c2002428a96ab27e6569410c8237074e0e842f2835f2371038601780ad01c60ad457840ad8116116c9a4839f0e160f6c03491e501a602b406640d3801608aa064c23d0229029e8cc808a813b574c9d893b6806f47a49ea89b2806b0f9c247883104a500561d588fb07465a5c00a401d818a03246e7400d8012003400e81f700aa0d841d39340803b2c842eb85d5164e00c4594400d83ee003400e80548047008c0848b6f006a2d92011c18d185500760048361074e0c1c00e8b550212302200ec3070046029c2ea80d301c2007408482e7185d007609682ab16dd0036004812703ee00741b083a7060e00340538184803b1cfc74581dd014e0bdc5aa400d860e0ac428c83c7006e067c0c28163203209fc80a93752f1a0074006809c82c700ac0e681c902c61da47e48fd304fe08bc7e2892f0fde3fd20c2ce6b02c6396207fc185070e0e0c07f4185955a0e240c24281888a4bf4b0041a1874e073c0e88031050208cc4eb96412b4a1a0452380fd054212f208cc8a9023206e40d042edaa42574c0cc913b03420ae43d3808a85730ae42b28707043906863f0819e82eb529c0ba86388133082404c417985fe068448540d5888a03540bc81f285d705fc3f1404fa8b24bbc02741afa27606bc75642e385c6008c173c3e700624f32171d4a709c10b76067815085b705242e18c0885b304cc15a8156858f0fec2bd94850b7902c601384070986100c05841c1838208d416340a3af9e028a0acc70d02b1038e38680e282631c3409842818502028a06ec0dd0145003600680a284d709ac05142d5af7a028a01fc03f01450b4e2c380a2808f011c05140338066028a0a5c14b0145004600880a281b3036405142d1ae06028a166c45d01450b2e26480a285570aac05142c987a2028a163d24301450b1629c80a2802f005c05142c3adae028a160c6ad01450afe4fd80a2857b5b1405142b9936e028a157c9b901450aa63868688854f1c344b842798e1a09e214fc50b01450a762f380a2852b2c0c051428f884e028a145c29501450a2638695f480f71c3403d4273af0e028a133c3c50145098e64780a284ab2b84051424b93a2028a123c8ab01450916b8780a2847b108c051423b8e1a59c2118d1a3014507f60fe80a284571c34a5b421f936a028a10ec70d0d45085634680a2841b1a1c051420b8d0a028a104c7210145) (ReplayFast.packedGroup 6 0xb4046800100860592016c051005a26cc0288043005b0144ae9805700b601448ae95d3008a0014005802d07160d941d893d5278a48c401195212b9e02b4b3a82010382018c156804c805b0114002802d02c901160028051009e0164022805b8222042202cc051000a013cae9805781a2008a022c00500a2013c0eb8051000a013c8ae95d300160e2c1b283b127aa4f14918802301065484b3a8235009a01143c6821312dd013e00588a302020ef481c961b2afa4c0441e404d94223e4c791913b211643c489a82ef0a922b0a022c471043a00bc5088f231c0a422c878913505ca44f4062897505de1742005c00b0089011e10393590201002e005839500a2548401195d300a1002e0058395008e023402b4047801602349ee83950002040491b83952c12016c31c400ba7ba09641ca800500ba027400593d506be18f2005c259072a016402e93dd009a001404e8111009e011c07483730016573c011400b80b20dd402e811127ba0134002839504b2027402780470f6a19941ea800b0c8e01845cf82f3010e30da030c2590c561f62023d3dd009a48c49e28259072a008c02880d12b9e59d4385806100ca0cbc144804680cb078403d835700910186165827303ea0362027c05900ba04449ee804d000a48c49e2839504b20274027802300a20344ae794a703a659d4385812b046a018416580ad03ea018c15680e1041208a4139811104f60a3400680cb189a2fac39b8095012e25840604063857e067c32a82c280c3573c385825901a259d402395cf094248c425a80e10512034c006846300c602ec04f404f84b20e5402c805d27ba01340748373013a008c02795ce80bb001412c83950202096c02f4059872a0162018c07d010600c49e28b9a80b34f74138405780a2048402f400b80160e54002805100860402005d3dd009a002c0b4839504b202740b281112bb6013c0428022809f4f7402681650222576c3da8259013a00149188051011a1c2c22d80690b4e11d406480d314ed012608c819e806b0004a9393030063081caa98a1c801700c41ca8259001623dc04e8022801700d43c8800500a24f7412c8395294e0114026808d2462573c1af89a901a21f5c0b2870b2cea011c0f982ad001602f40c4404794ee09e408c4045800a01441ca80a700874d6402f4035806209649ee8133052a04fc09681f7000a01440b9815523022044407888b108e46cc0a487d903ea063c334816e8063055c1ce816e805b005c16983ab2f524e6cb0d4021868e05b200fd5d3004500661b096ab0012004c1d1831680230adc1a0826910ba4034925900a801b0b1c2de8f9d0a92457a002c02100220144ae781d1039e001400b89bf001a00c43cd80190bfa07ac02381fd058a145400f814b074e0c54113875304a1007e1d080348033003401880030042004402895cf003e07440e78005002e099c300819f055e168c00c8045291214543c782970eaa028c4ab819900fe0ff2006c031000a00440e8805100124c0416880212b9e0a7402689bf002e1e6c016819f0bfa054400689ba805b0044028800503a2002498082d10042573c14e81cf002e0a7ca6f801901b2522401680432f1a216a002c011004200c40028051039e074404989bf0092575c02687b52bb60184140851125fa1804a4485a5009e070c263869510b6015a027d48900a21e6cae7807508820f4c021885b04360e7c0114049801214549f583470e9a1ed418b88bb07c20cb40e1403582a226ea002c03100220084028943d2b9e008c002805106c20154028836100220eac0fb819b002100160188011004200241748051287a5aacae78515011a073c0e88093137e00140178023074e0eac02a831507ca0c443a982e100fa0944050817f0c6e08bc0cb8233095e090403b83df0e72032c03c95670aee0b1c08e81831d6d008e02e86b11d3206dc7c940118062008c01a802100a24cac3a184c50c0e00444184023806a01440108743098a008ca31958f0326030c0484023804200d40288743098a4cac0358083265a518c01185152d56516400480b501da25b433f402380a20d8c01080350e861314995932d28c6008c2d1958f03d220c2011c051004200d43a184c5265601bca3180232c92105c02481390c2208b43ee84a30372069c16d8f608093563c02840358bea008e2cd805080430124018802100a200d44df8023074e012e1d5805502ce07da012c2b90049008e025802300620124010803503a201443cd89bf011a5484067978108b612842b287750e921c1cace804f0476072c012404f93e2024c046802f000a176c0018009009a06d431b822f0c364dcc09d824902b210a440e85351c35012e0188049004200d4028879b2a4205fc16e89ba809300c422d80eb0092291c8dc85f502fe13b4b24919908361d4c3a5804b011a08440e1404b89da0e7c0e183a705060022024c031019e008c02880210106529c0248221073e002428a96ab28b2013c05a80ed14ee1e3c0d086510cfd01260108023006203ac02f805101061c2c049808d039e01240bf85a314ee012c071878f0ca20092025c08d01264f74034804d23ca0462024c0510106116cb2482750c022b9408980e704dd0096454806d0fc1008e11882630356014401082cd00621afc0fa8023098a548406e8025011a067c31980192cea0e7c13040258356))) (q (ReplayFast.packedGroup 6 0x4200ac1110762000402885150012023c3da821507c226fc18b4011801e0144ae983b1074e004400480510a2a5aac9e2816103da07fc05b400f8002005c0fa800f074e044412280512ba6004400080090a2a5aac01180b52a421e3c15682468023020c011400f80a2574c00081f5001e020c56282010742008a007c0512d560014006c0512ba600240b0801301f603b409a83ab0045002e0288007001603b4aa994590be9002e0288007000200341d0800b00fa477406d80352995002e31c800b0bea002c003800d074619ec00083a1040209ec15e80512d56145404182a1054602b400c86cd04d60b0404c853b0e72088c389825f02f2007481d82ba801b017c005c05126b2002c00281008017014497d806b0b364d640038009000a00041d082bd059208040108832800f001c000805100160d840198005014e4d640fb88f8800f0004028800b06c200cc1ca8005044200dc0214003852a0e82000c0050002001c91893c5011a009c004800307620e9c08880512ba65aac28a8023010609d406895cf016a169400680490e92194410e400d8002000c0288007004e0e9cae9802304ea16c408883751066071c26682ad055200340f883090389000e0038027001248c402895d32d56003c009802307420eac00182a7051212343ca808107c9000eae980110005004e0138009010603441af80132f520c52008c023148e0e82001d5cf121e000c0ef400f800e009c02895d300020154419827500460e840088a470176003a008c0072616051c05c400fa2d6135c0084007800e0144007836100aa029c9ac81750be9003e000802d000f01440008833000e073482d85d30036580c00780250bea017c15680d5002a4d0c62640258002001c41981cd0036009497d8131264e0a442468080801f563c007401b8036413a012c94d074223da007c001001e18e2003c00704ca001c083872d0fc617d402f80ed050d001e08394a7000e23dc38885f4800f041c32e962f26010006028802902aa00941ba8791000200ac1ca83a707460d8400482e903f6166c1d0867b04f600bc369803918862bdc5e88b9d0f0e2a349ec824f05ae0474433886510d221ac08f882d10a6206c496832b044a0d0442b88590fe61fe40038ebd02f605dc4d2810d04ed001e75881bd037e3d4c08580bf0bae001c05440398742073482d85f50ba60a8c4698b98805f05cc0a98133029a05bc0e683cb102d00ae0058009068e0094000802901d207ec1df831701e2071c1428237018d00a6012802906c2002a014c009004a07ec01280012a6a26fc076957d007a17d2012c02902da00a40128347238a47a40574029804a051c8f880290f162ac2014c025011a009c01483a1118609ec00482e904fa554c3c88093011600bc0598054804b0094013820300a900a613e8164804b009408a865c804b01540fb80550cba000c01488270b46575c0124029891a124c23b4025868e5aac18a8025026a03e4bdc825d143e132c56286a9096e11da010c0510012097407992fb28f2056c57d80712ada08e4bc781e48037000c08a401183b20e241be817c8007006c22a84cd00a6168c001883302b6043c2b793d32b16004412e80210aba55144b98025001e040401a83a080431d244984011801211e405340038006006c266801100160022008c053001200449ac80a68023014c1b083670b4605b4093873d059e067a001c01b0006575c0299697014d000e029800305d21e4400d8455099a093428a80212aa6563c4fc969728d203b48ec812f0f621ed4039807100d651643c48297083638ec10386b5149a067481e8039019a0e84149842f00521264077827b0dde51c43c280108043014c01081fb0b36145422a84cd068e000408083a1006a17d4a53808305420a9433f80190c921b32012c13500fa020c484401b804a006c1d380270012024c02996ab137e03dc0f685e500fa20cc02a81f10b59006e00d8025004e20cc0f8943d00120ba491893c50126023426680532d5625ac2d189bf00760ec4176803509ba137c146814504da45d479e822f0056184a01dc053137e009cb55883303e250f4004808d00620f944c485b88063014c28a808900fa020c018816a80370094a1e8027001248c49e2809308aa133413e80532d56168c4df8515007604d48cf8311003601f4b6f94710082165a01dc9bf011a457404793f300920c5c81e84b3093100962668024806b07e412340258a3a009c0049231278a023401a803b00a65aac4df95d30f4e513cb4780f7062a046c11e80d1004900ee28e8001074e0ec49e29231004e00249f880532d56574c3d396810092087411e4035822200ec0a781a5278a48c43cc802701ae17640f180090006041418882e105be1ebc2cb84b30081009e01389bf01c9009e00583a7073e012a005c00b00a200140168035011a574c9e2827d00b602ac01b88a722ba009c0ea8047040a129402240478f22013405d8046809b1e443fa808b21da3c7c7009087219e09a40c840479e3a42144de819121d5009e13e805b02ba057c00580272c921fd4022c08b227500d601a805108f6081c0288035114600dca53800b10c5010e0568043294e095408a822c8087556c9a2822d043e045201ac00500a2010c9ee96070069010e0028051008e001400080510016581c12c9609060a062a016c00500a2) (q (ReplayFast.packedGroup 2 0x1c01380018016000400b800900a2574cb5580110026003c00289bf001a00c4044800280270144000834704960592007c0512f02004400096ab0a2a005c0048005001e4f14009800d011207fc00a83ab0742165c10080a300aa0f743ca856503b200fc1ef401580a20044b5580050026007a008c015000a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36185 : (runProg 6 (evenMask 217) (s36185,get4 s36185 0) p36185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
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
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h86 h91 h96 h106 h109 h111 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s36185 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3422,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u1 Z7 1)⟩,⟨Z914,Z4402,Z914,Z914⟩,⟨Z1788,(R (R Z5704 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6853 u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3645,Z7531,(R u65 Z208 65)⟩,⟨Z1137,(R (R Z4691 u63 63) u127 127),Z1137,Z1137⟩,⟨Z1951,Z5986,Z1951,Z1951⟩,⟨Z2696,Z6983,Z2696,Z2696⟩⟩,⟨⟨(R u14 Z446 14),Z3833,Z7735,(R u14 Z446 14)⟩,⟨Z1325,(R (R (R Z5189 u63 63) u86 86) u127 127),Z1325,Z1325⟩,⟨Z2073,Z6342,Z2073,Z2073⟩,⟨(R u117 Z2833 117),Z7120,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z668 14),Z4190,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u14 Z1510 14),(R Z5420 u91 91),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2258,Z6735,Z2258,Z2258⟩,⟨(R u57 Z3003 57),Z7243,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R Z7441 u111 111),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4501,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),(R (R Z5749 u63 63) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2581,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2581,Z2581⟩⟩,⟨⟨Z281,Z3707,(R (R Z7577 u64 64) u128 128),Z281⟩,⟨Z1169,(R (R Z4727 u63 63) u127 127),Z1169,Z1169⟩,⟨Z1977,Z6114,Z1977,Z1977⟩,⟨Z2716,(R Z7024 u111 111),Z2716,Z2716⟩⟩,⟨⟨Z523,Z3873,(R (R Z7768 u64 64) u128 128),Z523⟩,⟨Z1347,(R (R Z5267 u63 63) u127 127),Z1347,Z1347⟩,⟨(R u121 Z2125 121),Z6454,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2897,Z7143,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z712 15),Z4248,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z5502 u63 63) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R Z2294 u106 106),(R (R Z6763 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3087,(R (R Z7282 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,Z7468,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4556 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2623,Z6910,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z341 4),Z3753,Z7641,(R u4 Z341 4)⟩,⟨Z1215,(R (R Z5078 u86 86) u106 106),Z1215,Z1215⟩,⟨(R Z2024 u111 111),Z6178,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2742 117),Z7057,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4124 u86 86),Z7803,(R u68 Z577 68)⟩,⟨(R Z1420 u32 32),Z5336,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2161,(R (R Z6625 u64 64) u128 128),Z2161,Z2161⟩,⟨(R u121 Z2930 121),Z7173,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z729 15),Z4294,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5547 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u14 Z2366 14),Z6784,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3180 u64 64),(R (R Z7319 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3589,Z7492,(R u68 Z163 68)⟩,⟨(R Z1070 u86 86),Z4599,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5856 u63 63) u127 127),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2663,Z6936,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z379 68),Z3786,Z7688,(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),(R Z5133 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2052,Z6266,Z2052,Z2052⟩,⟨(R u53 Z2762 53),Z7078,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4155 u86 86),(R (R Z7829 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨Z1476,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1476,Z1476⟩,⟨Z2225,(R (R Z6697 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u57 Z2951 57),Z7198,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4342 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R (R Z5586 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2459,Z6820,Z2459,Z2459⟩,⟨Z3337,(R (R Z7361 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,Z7402,(R u1 Z15 1)⟩,⟨Z935,Z4410,Z935,Z935⟩,⟨Z1793,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1793,Z1793⟩,⟨(R (R Z2505 u111 111) u128 128),Z6858,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3674,Z7537,(R u65 Z218 65)⟩,⟨Z1152,(R (R Z4705 u63 63) u127 127),Z1152,Z1152⟩,⟨Z1962,Z6010,Z1962,Z1962⟩,⟨Z2700,Z6993,Z2700,Z2700⟩⟩,⟨⟨(R u14 Z459 14),Z3840,(R (R Z7740 u64 64) u128 128),(R u14 Z459 14)⟩,⟨Z1329,(R Z5193 u91 91),Z1329,Z1329⟩,⟨Z2079,Z6358,Z2079,Z2079⟩,⟨(R u117 Z2845 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z672 14),Z4198,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u14 Z1520 14),(R Z5429 u91 91),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2273,Z6740,Z2273,Z2273⟩,⟨(R u121 Z3027 121),Z7252,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3528,Z7449,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4512 u63 63) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z5759 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2597,Z6888,Z2597,Z2597⟩⟩,⟨⟨Z304,Z3713,(R (R Z7587 u64 64) u128 128),Z304⟩,⟨Z1177,(R (R Z4731 u63 63) u127 127),Z1177,Z1177⟩,⟨Z1990,Z6130,Z1990,Z1990⟩,⟨(R u53 Z2724 53),(R Z7031 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3877,Z7776,(R (R Z545 u79 79) u91 91)⟩,⟨Z1363,(R (R Z5297 u63 63) u127 127),Z1363,Z1363⟩,⟨Z2138,(R (R Z6529 u64 64) u128 128),Z2138,Z2138⟩,⟨(R Z2906 u128 128),Z7150,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4254 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1637 96),Z5521,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6769,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3094,(R Z7287 u111 111),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3568,(R (R Z7473 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1018,(R Z4567 u106 106),Z1018,Z1018⟩,⟨Z1871,(R (R Z5813 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2637,(R (R Z6916 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨(R u4 Z351 4),Z3759,(R (R Z7651 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u96 Z1226 96),(R Z5085 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2028 u111 111),Z6206,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2748 117),Z7064,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4129 u86 86) u91 91),(R Z7809 u111 111),(R u68 Z586 68)⟩,⟨(R u96 Z1438 96),Z5358,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2196,Z6634,Z2196,Z2196⟩,⟨(R u121 Z2936 121),Z7183,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4303,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u65 Z1689 65),(R (R Z5558 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2377 109),Z6788,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3184 u64 64),(R Z7340 u111 111),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3595,Z7507,(R u68 Z167 68)⟩,⟨Z1088,(R (R Z4619 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1931,(R (R Z5862 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2668,Z6942,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z392 1),Z3799,Z7697,(R u1 Z392 1)⟩,⟨Z1288,(R Z5146 u86 86),Z1288,Z1288⟩,⟨Z2058,(R Z6282 u111 111),Z2058,Z2058⟩,⟨(R u117 Z2782 117),Z7086,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4166 u86 86),(R (R Z7836 u64 64) u128 128),(R u14 Z656 14)⟩,⟨Z1487,Z5398,Z1487,Z1487⟩,⟨(R Z2237 u111 111),Z6713,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2955 57),Z7205,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z864,(R (R (R Z4365 u63 63) u91 91) u127 127),Z864,Z864⟩,⟨Z1736,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1736,Z1736⟩,⟨Z2467,Z6829,Z2467,Z2467⟩,⟨Z3352,Z7365,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7414,(R u65 Z22 65)⟩,⟨Z950,(R (R Z4418 u63 63) u127 127),Z950,Z950⟩,⟨Z1803,Z5722,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6862 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u14 Z237 14),Z3683,(R (R Z7556 u64 64) u128 128),(R u14 Z237 14)⟩,⟨Z1156,(R (R Z4717 u63 63) u127 127),Z1156,Z1156⟩,⟨Z1968,Z6030,Z1968,Z1968⟩,⟨Z2705,Z7003,Z2705,Z2705⟩⟩,⟨⟨(R Z490 u106 106),Z3859,Z7754,(R Z490 u106 106)⟩,⟨Z1335,(R (R Z5207 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2083,Z6394,Z2083,Z2083⟩,⟨(R Z2880 u64 64),Z7133,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4216 u106 106),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u96 Z1539 96),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2278,(R Z6745 u111 111),Z2278,Z2278⟩,⟨Z3052,(R Z7262 u111 111),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3534,Z7453,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),Z4528,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R Z5774 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2602,(R Z6898 u111 111),Z2602,Z2602⟩⟩,⟨⟨(R Z328 u79 79),Z3719,(R Z7594 u111 111),(R Z328 u79 79)⟩,⟨Z1181,(R Z5059 u86 86),Z1181,Z1181⟩,⟨Z2002,Z6150,Z2002,Z2002⟩,⟨(R u53 Z2731 53),Z7038,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3906,(R (R Z7786 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1396,(R (R Z5311 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2147,Z6542,Z2147,Z2147⟩,⟨(R Z2910 u128 128),Z7159,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z720 15),Z4260,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1644 96),(R (R Z5531 u63 63) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2348,(R Z6776 u111 111),Z2348,Z2348⟩,⟨(R Z3101 u128 128),Z7296,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3574,(R Z7480 u111 111),(R u4 Z150 4)⟩,⟨(R u53 Z1038 53),(R Z4578 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),Z5838,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2647,Z6922,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z365 68),Z3763,(R (R Z7659 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5101 u63 63) u86 86) u91 91) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2032,(R (R Z6229 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u53 Z2754 53),Z7069,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4134 u86 86),(R (R Z7814 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1450,Z5368,Z1450,Z1450⟩,⟨Z2210,(R Z6662 u111 111),Z2210,Z2210⟩,⟨(R u121 Z2943 121),Z7189,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4310 u63 63) u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1700 65),(R (R Z5571 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2406,Z6796,Z2406,Z2406⟩,⟨(R (R Z3206 u125 125) u128 128),Z7349,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3632,Z7513,(R u68 Z171 68)⟩,⟨Z1098,(R (R Z4672 u63 63) u127 127),Z1098,Z1098⟩,⟨Z1939,(R (R Z5868 u63 63) u127 127),Z1939,Z1939⟩,⟨Z2677,Z6949,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z422 65),Z3808,(R (R Z7704 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1305,(R (R (R Z5164 u63 63) u86 86) u127 127),Z1305,Z1305⟩,⟨Z2064,Z6302,Z2064,Z2064⟩,⟨(R Z2805 u86 86),Z7095,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4177 u86 86),(R Z7843 u111 111),(R u14 Z660 14)⟩,⟨(R Z1498 u125 125),Z5404,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2241 u111 111),Z6719,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2976 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z882,Z4373,Z882,Z882⟩,⟨(R Z1760 u106 106),Z5691,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2476,Z6839,Z2476,Z2476⟩,⟨Z3359,Z7373,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R Z7431 u111 111),(R u65 Z27 65)⟩,⟨(R Z967 u91 91),(R Z4476 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1814,Z5740,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3691,(R (R Z7566 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1161,Z4721,Z1161,Z1161⟩,⟨Z1973,(R (R Z6098 u64 64) u128 128),Z1973,Z1973⟩,⟨Z2710,(R (R Z7008 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u15 Z499 15),Z3863,(R (R Z7762 u64 64) u128 128),(R u15 Z499 15)⟩,⟨Z1339,(R (R Z5234 u63 63) u127 127),Z1339,Z1339⟩,⟨(R u57 Z2099 57),Z6422,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2885 u64 64),Z7138,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4239,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1565 15),(R (R (R Z5480 u63 63) u91 91) u127 127),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2290 u106 106),Z6749,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3075 u64 64),Z7274,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3540,(R (R Z7460 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4550 u63 63) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R Z5780 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2609,Z6904,Z2609,Z2609⟩⟩,⟨⟨Z334,Z3727,(R Z7602 u111 111),Z334⟩,⟨Z1205,(R (R Z5073 u86 86) u91 91),Z1205,Z1205⟩,⟨Z2010,Z6162,Z2010,Z2010⟩,⟨(R u117 Z2737 117),Z7049,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3958,(R (R Z7793 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1409,(R Z5325 u91 91),Z1409,Z1409⟩,⟨Z2157,Z6562,Z2157,Z2157⟩,⟨(R u57 Z2921 57),Z7168,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4275 u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5540,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2362,Z6780,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7303,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3582,(R (R Z7485 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),(R (R Z5849 u63 63) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2659,(R Z6929 u111 111),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z372 68),Z3780,(R (R Z7677 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u57 Z1250 57),(R Z5112 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2044,Z6242,Z2044,Z2044⟩,⟨(R u53 Z2758 53),Z7074,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4144 u86 86),(R (R Z7822 u64 64) u128 128),(R u14 Z605 14)⟩,⟨Z1471,(R Z5375 u106 106),Z1471,Z1471⟩,⟨Z2217,(R Z6678 u111 111),Z2217,Z2217⟩,⟨(R u57 Z2947 57),Z7193,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4316 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,Z5582,Z1718,Z1718⟩,⟨(R (R Z2422 u45 45) u63 63),(R (R Z6805 u64 64) u128 128),(R (R Z2422 u45 45) u63 63),(R (R Z2422 u45 45) u63 63)⟩,⟨Z3317,Z7355,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3639,Z7525,(R u1 Z176 1)⟩,⟨Z1102,Z4682,Z1102,Z1102⟩,⟨Z1947,Z5958,Z1947,Z1947⟩,⟨Z2689,Z6962,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z430 65),Z3828,(R Z7727 u111 111),(R u65 Z430 65)⟩,⟨Z1313,(R (R (R Z5182 u63 63) u86 86) u127 127),Z1313,Z1313⟩,⟨Z2068,Z6326,Z2068,Z2068⟩,⟨(R u53 Z2810 53),Z7109,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z664 14),(R (R (R Z4185 u63 63) u86 86) u127 127),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u14 Z664 14)⟩,⟨(R u14 Z1506 14),(R (R Z5414 u63 63) u127 127),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2248,(R (R Z6730 u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z2998 u106 106),(R Z7235 u111 111),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z899,Z4393,Z899,Z899⟩,⟨(R Z1764 u106 106),Z5695,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2491,(R Z6845 u111 111),Z2491,Z2491⟩,⟨Z3413,(R (R Z7387 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R (R Z7397 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z915 u86 86),Z4405,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1789,(R (R Z5706 u63 63) u127 127),Z1789,Z1789⟩,⟨(R Z2502 u111 111),Z6854,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3647,Z7534,(R u65 Z212 65)⟩,⟨Z1141,(R (R Z4692 u63 63) u127 127),Z1141,Z1141⟩,⟨Z1952,Z5990,Z1952,Z1952⟩,⟨Z2697,(R Z6989 u111 111),Z2697,Z2697⟩⟩,⟨⟨(R u14 Z447 14),Z3835,Z7736,(R u14 Z447 14)⟩,⟨Z1326,(R Z5190 u86 86),Z1326,Z1326⟩,⟨Z2076,(R (R Z6346 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u117 Z2835 117),Z7124,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u14 Z669 14),Z4192,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1517 14),(R (R Z5421 u91 91) u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2264,Z6737,Z2264,Z2264⟩,⟨(R u57 Z3013 57),(R Z7245 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R (R Z7443 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4508,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),(R (R Z5751 u63 63) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2582,(R (R Z6883 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨(R u15 Z290 15),Z3708,Z7578,(R u15 Z290 15)⟩,⟨Z1172,(R (R Z4728 u63 63) u127 127),Z1172,Z1172⟩,⟨Z1982,Z6118,Z1982,Z1982⟩,⟨Z2717,(R (R Z7026 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3874,Z7771,(R (R Z540 u79 79) u91 91)⟩,⟨Z1349,(R Z5273 u106 106),Z1349,Z1349⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6486,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2898,(R (R Z7144 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4249 u63 63) u127 127),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1633 96),(R (R (R Z5505 u63 63) u91 91) u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u109 Z2328 109),Z6764,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3088,Z7283,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,Z7470,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4561 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R (R Z5801 u63 63) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2634,Z6912,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z345 4),Z3754,(R (R Z7642 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 Z1216 96),(R Z5079 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2025 u111 111),Z6182,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2744 117),Z7058,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4125 u86 86),Z7804,(R u68 Z580 68)⟩,⟨(R u96 Z1431 96),(R (R Z5339 u63 63) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2162,(R (R Z6626 u64 64) u128 128),Z2162,Z2162⟩,⟨(R u121 Z2932 121),Z7175,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z730 15),Z4296,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1659,Z1659⟩,⟨(R u14 Z2367 14),Z6785,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3181 u64 64),Z7323,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3591,(R (R Z7500 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1077,Z4608,Z1077,Z1077⟩,⟨Z1924,(R (R Z5859 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2665,Z6937,Z2665,Z2665⟩⟩,⟨⟨Z384,Z3787,Z7693,Z384⟩,⟨(R u121 Z1279 121),(R Z5134 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,Z6270,Z2053,Z2053⟩,⟨(R u53 Z2763 53),(R Z7079 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4156 u86 86),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u14 Z653 14)⟩,⟨Z1479,Z5387,Z1479,Z1479⟩,⟨Z2230,(R (R Z6698 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z2952 57),(R Z7199 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4346 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5661,Z1729,Z1729⟩,⟨Z2461,Z6821,Z2461,Z2461⟩,⟨Z3339,Z7362,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z7404,(R u1 Z18 1)⟩,⟨Z938,Z4412,Z938,Z938⟩,⟨Z1796,Z5718,Z1796,Z1796⟩,⟨(R Z2506 u128 128),Z6859,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3675,(R (R Z7538 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1153,(R (R Z4706 u63 63) u127 127),Z1153,Z1153⟩,⟨Z1963,Z6022,Z1963,Z1963⟩,⟨Z2701,(R Z6998 u111 111),Z2701,Z2701⟩⟩,⟨⟨Z464,Z3841,Z7746,Z464⟩,⟨Z1330,Z5194,Z1330,Z1330⟩,⟨Z2080,Z6362,Z2080,Z2080⟩,⟨(R u117 Z2848 117),Z7128,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z674 14),Z4200,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u96 Z1527 96),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2274,Z6741,Z2274,Z2274⟩,⟨(R u121 Z3028 121),(R Z7254 u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3530,(R Z7450 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R Z4513 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2598,Z6889,Z2598,Z2598⟩⟩,⟨⟨Z310,Z3715,Z7588,Z310⟩,⟨Z1178,(R (R Z4732 u63 63) u127 127),Z1178,Z1178⟩,⟨Z1995,Z6142,Z1995,Z1995⟩,⟨(R u53 Z2725 53),(R (R Z7033 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z546,Z3878,(R Z7779 u111 111),Z546⟩,⟨Z1364,(R (R Z5302 u63 63) u127 127),Z1364,Z1364⟩,⟨Z2140,(R (R Z6530 u64 64) u128 128),Z2140,Z2140⟩,⟨(R Z2907 u128 128),(R (R Z7151 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4256 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1638 96),Z5525,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6770,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3098,(R (R Z7289 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3569,Z7475,(R u4 Z147 4)⟩,⟨Z1023,(R Z4570 u106 106),Z1023,Z1023⟩,⟨(R u53 Z1874 53),Z5814,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2639,Z6917,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z352 4),Z3760,Z7652,(R u4 Z352 4)⟩,⟨(R u96 Z1228 96),(R (R (R Z5087 u63 63) u86 86) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2029 u111 111),Z6214,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2751 117),(R Z7065 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4130 u86 86) u91 91),Z7810,(R u68 Z587 68)⟩,⟨(R u96 Z1439 96),(R (R Z5362 u63 63) u127 127),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2198,(R Z6642 u111 111),Z2198,Z2198⟩,⟨(R u121 Z2937 121),Z7184,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4306,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u65 Z1692 65),Z5566,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2382 109),Z6789,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3203,(R (R Z7342 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3596,Z7510,(R u68 Z168 68)⟩,⟨Z1090,(R (R Z4620 u63 63) u127 127),Z1090,Z1090⟩,⟨Z1933,(R (R Z5865 u63 63) u127 127),Z1933,Z1933⟩,⟨Z2669,(R Z6943 u111 111),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z415 65),Z3801,Z7701,(R u65 Z415 65)⟩,⟨Z1299,(R (R (R Z5147 u63 63) u86 86) u127 127),Z1299,Z1299⟩,⟨Z2059,Z6286,Z2059,Z2059⟩,⟨(R u117 Z2784 117),Z7087,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4170 u86 86),(R (R Z7839 u64 64) u128 128),(R u14 Z657 14)⟩,⟨(R Z1495 u125 125),Z5399,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2238 u111 111),Z6715,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2956 57),Z7206,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z873,(R (R (R Z4366 u63 63) u91 91) u127 127),Z873,Z873⟩,⟨Z1738,(R (R Z5679 u63 63) u127 127),Z1738,Z1738⟩,⟨Z2469,Z6835,Z2469,Z2469⟩,⟨Z3353,Z7366,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,Z7418,(R u65 Z24 65)⟩,⟨Z956,(R (R Z4420 u63 63) u127 127),Z956,Z956⟩,⟨Z1805,Z5723,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6865,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u14 Z242 14),Z3684,(R (R Z7560 u64 64) u128 128),(R u14 Z242 14)⟩,⟨Z1157,(R (R Z4718 u63 63) u127 127),Z1157,Z1157⟩,⟨Z1970,Z6046,Z1970,Z1970⟩,⟨Z2706,Z7004,Z2706,Z2706⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3860,(R (R Z7758 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1336,(R Z5216 u91 91),Z1336,Z1336⟩,⟨(R u57 Z2086 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2881 u64 64),(R Z7134 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z678 14),Z4220,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5467 u91 91) u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2285,Z6746,Z2285,Z2285⟩,⟨Z3072,(R (R Z7264 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3536,Z7457,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),Z4530,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),(R Z5775 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2606,(R (R Z6900 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R Z329 u79 79),Z3722,(R (R Z7596 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1182,(R Z5064 u86 86),Z1182,Z1182⟩,⟨Z2004,Z6151,Z2004,Z2004⟩,⟨(R u53 Z2732 53),Z7042,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3914 u91 91),(R Z7788 u111 111),(R u4 Z555 4)⟩,⟨Z1398,(R (R Z5312 u63 63) u127 127),Z1398,Z1398⟩,⟨Z2149,Z6546,Z2149,Z2149⟩,⟨(R Z2911 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z721 15),Z4265,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1646 96),Z5533,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2359,Z6777,Z2359,Z2359⟩,⟨Z3102,Z7297,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3575,Z7481,(R u4 Z151 4)⟩,⟨(R u53 Z1041 53),(R Z4579 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),Z5839,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2648,Z6923,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z366 68),Z3775,Z7662,(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R Z5104 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2033,(R (R Z6230 u64 64) u128 128),Z2033,Z2033⟩,⟨(R u53 Z2755 53),Z7071,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z595,(R Z4141 u86 86),(R Z7815 u111 111),Z595⟩,⟨Z1458,Z5369,Z1458,Z1458⟩,⟨Z2212,Z6666,Z2212,Z2212⟩,⟨(R u121 Z2944 121),Z7190,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4311 u63 63) u127 127),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1706,Z5573,Z1706,Z1706⟩,⟨(R u15 Z2408 15),Z6797,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7350 u111 111),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3633,Z7520,(R u68 Z172 68)⟩,⟨Z1099,Z4674,Z1099,Z1099⟩,⟨Z1942,(R (R Z5870 u63 63) u127 127),Z1942,Z1942⟩,⟨Z2680,Z6950,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z424 65),Z3809,(R (R Z7711 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1310,(R Z5174 u86 86),Z1310,Z1310⟩,⟨Z2065,Z6306,Z2065,Z2065⟩,⟨Z2806,Z7097,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z661 14),(R Z4178 u86 86),(R (R Z7845 u64 64) u128 128),(R u14 Z661 14)⟩,⟨(R Z1499 u125 125),(R (R Z5407 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2242,Z6721,Z2242,Z2242⟩,⟨(R u121 Z2977 121),Z7228,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z885,Z4374,Z885,Z885⟩,⟨Z1761,(R (R Z5692 u63 63) u127 127),Z1761,Z1761⟩,⟨(R Z2477 u64 64),Z6840,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3382,(R (R Z7376 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R (R Z7433 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z968 u91 91),Z4480,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1815,(R (R Z5742 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z277 u86 86),Z3692,Z7567,(R Z277 u86 86)⟩,⟨Z1163,Z4722,Z1163,Z1163⟩,⟨Z1974,Z6101,Z1974,Z1974⟩,⟨Z2713,(R (R Z7015 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u15 Z505 15),Z3864,(R Z7763 u111 111),(R u15 Z505 15)⟩,⟨Z1340,(R Z5248 u106 106),Z1340,Z1340⟩,⟨(R Z2105 u45 45),Z6430,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨Z2891,Z7139,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z709 15),Z4241,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1567 15),(R Z5492 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2291 u106 106),Z6751,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3076,(R Z7275 u111 111),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3542,Z7461,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4551 u63 63) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2610,Z6906,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z335 4),Z3729,Z7603,(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),(R Z5074 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2013,(R (R Z6166 u64 64) u128 128),Z2013,Z2013⟩,⟨(R u117 Z2738 117),(R Z7050 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3966,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u4 Z564 4)⟩,⟨(R Z1415 u32 32),(R (R (R Z5326 u63 63) u91 91) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2158,(R (R Z6566 u64 64) u128 128),Z2158,Z2158⟩,⟨(R u57 Z2922 57),(R (R Z7169 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4285,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5541 u63 63) u127 127),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u14 Z2363 14),Z6781,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7304 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3583,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5851 u63 63) u127 127),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2660,(R (R Z6931 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z373 68),Z3782,(R (R Z7681 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u57 Z1251 57),(R (R (R Z5114 u63 63) u86 86) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2046,Z6250,Z2046,Z2046⟩,⟨(R u53 Z2759 53),Z7075,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4147 u86 86),Z7823,(R u14 Z607 14)⟩,⟨Z1472,(R Z5376 u106 106),Z1472,Z1472⟩,⟨Z2219,Z6682,Z2219,Z2219⟩,⟨(R u57 Z2948 57),Z7195,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4322 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1720,(R (R Z5583 u63 63) u127 127),Z1720,Z1720⟩,⟨Z2454,Z6806,Z2454,Z2454⟩,⟨Z3331,Z7357,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3641,Z7526,(R u65 Z202 65)⟩,⟨Z1129,Z4683,Z1129,Z1129⟩,⟨Z1948,Z5962,Z1948,Z1948⟩,⟨Z2692,(R (R Z6970 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z431 65),Z3829,(R (R Z7729 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1315,(R Z5184 u86 86),Z1315,Z1315⟩,⟨Z2070,Z6330,Z2070,Z2070⟩,⟨(R u53 Z2818 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z665 14),(R (R (R Z4186 u63 63) u86 86) u127 127),(R (R Z7851 u64 64) u128 128),(R u14 Z665 14)⟩,⟨Z1507,(R (R Z5416 u63 63) u127 127),Z1507,Z1507⟩,⟨Z2252,Z6732,Z2252,Z2252⟩,⟨Z2999,(R (R Z7237 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z905,Z4397,Z905,Z905⟩,⟨Z1765,(R (R Z5697 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2493,(R (R Z6847 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3415,(R (R Z7391 u64 64) u128 128),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3425,Z7398,(R u1 Z11 1)⟩,⟨(R Z916 u86 86),Z4406,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1790,(R (R Z5707 u63 63) u127 127),Z1790,Z1790⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6855 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3651,Z7535,(R u65 Z213 65)⟩,⟨Z1146,Z4694,Z1146,Z1146⟩,⟨Z1959,Z6005,Z1959,Z1959⟩,⟨Z2698,(R (R Z6991 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u14 Z452 14),Z3837,(R Z7738 u111 111),(R u14 Z452 14)⟩,⟨Z1327,(R (R (R Z5191 u63 63) u86 86) u127 127),Z1327,Z1327⟩,⟨Z2077,Z6350,Z2077,Z2077⟩,⟨(R u117 Z2836 117),(R Z7125 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4194 u91 91),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1518,(R Z5422 u91 91),Z1518,Z1518⟩,⟨Z2266,Z6738,Z2266,Z2266⟩,⟨(R u57 Z3014 57),(R (R Z7247 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,Z7444,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R Z4509 u63 63) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R (R Z5752 u63 63) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2583,Z6885,Z2583,Z2583⟩⟩,⟨⟨(R u15 Z296 15),Z3710,Z7579,(R u15 Z296 15)⟩,⟨Z1175,(R (R Z4729 u63 63) u127 127),Z1175,Z1175⟩,⟨Z1984,Z6122,Z1984,Z1984⟩,⟨Z2718,(R Z7028 u111 111),Z2718,Z2718⟩⟩,⟨⟨(R Z543 u91 91),Z3875,Z7774,(R Z543 u91 91)⟩,⟨Z1355,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1355,Z1355⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2901,Z7146,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4250 u63 63) u127 127),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1634 96),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u109 Z2330 109),Z6766,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3092,(R Z7284 u111 111),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3564,(R Z7471 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4565 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),(R (R Z5806 u63 63) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2635,Z6913,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z346 4),Z3756,Z7647,(R u4 Z346 4)⟩,⟨(R u96 Z1217 96),(R Z5081 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2026,Z6194,Z2026,Z2026⟩,⟨(R u117 Z2745 117),Z7059,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4126 u86 86),Z7806,(R u68 Z581 68)⟩,⟨(R u96 Z1432 96),(R Z5353 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2189,(R (R Z6627 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z2933 121),Z7178,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4301,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u1 Z1663 1),Z5555,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u14 Z2368 14),Z6786,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3182 u64 64),(R Z7329 u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3593,Z7501,(R u68 Z165 68)⟩,⟨Z1082,Z4616,Z1082,Z1082⟩,⟨Z1925,Z5860,Z1925,Z1925⟩,⟨Z2666,Z6940,Z2666,Z2666⟩⟩,⟨⟨Z387,Z3789,(R Z7694 u111 111),Z387⟩,⟨(R u121 Z1280 121),(R (R (R Z5137 u63 63) u86 86) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,Z6274,Z2055,Z2055⟩,⟨(R u117 Z2780 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4164 u86 86),(R Z7834 u111 111),(R u14 Z654 14)⟩,⟨Z1481,(R (R Z5389 u63 63) u127 127),Z1481,Z1481⟩,⟨Z2235,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2235,Z2235⟩,⟨(R u57 Z2953 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4354 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R (R Z5662 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2463,Z6824,Z2463,Z2463⟩,⟨Z3341,Z7363,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z7406,(R u65 Z20 65)⟩,⟨Z944,Z4416,Z944,Z944⟩,⟨Z1799,Z5719,Z1799,Z1799⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6860 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z225,Z3677,Z7541,Z225⟩,⟨Z1154,(R (R Z4707 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1964,(R (R Z6025 u64 64) u128 128),Z1964,Z1964⟩,⟨Z2703,(R (R Z7000 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R Z487 u78 78),Z3854,(R (R Z7747 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1331,(R Z5198 u106 106),Z1331,Z1331⟩,⟨Z2081,Z6366,Z2081,Z2081⟩,⟨Z2859,Z7129,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z675 14),(R Z4213 u106 106),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u96 Z1530 96),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2275,Z6742,Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R (R Z7256 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3531,Z7451,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z4516 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z5772 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2599,Z6892,Z2599,Z2599⟩⟩,⟨⟨Z317,Z3716,Z7589,Z317⟩,⟨Z1179,(R Z5057 u86 86),Z1179,Z1179⟩,⟨Z1998,Z6146,Z1998,Z1998⟩,⟨(R u53 Z2728 53),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3879,(R (R Z7781 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1367,(R (R Z5306 u63 63) u127 127),Z1367,Z1367⟩,⟨Z2141,Z6534,Z2141,Z2141⟩,⟨Z2908,Z7154,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z718 15),Z4257,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1640 96),Z5526,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6773,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3099 u128 128),(R (R (R Z7291 u64 64) u111 111) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3570,(R Z7476 u111 111),(R u4 Z148 4)⟩,⟨(R u53 Z1027 53),(R Z4573 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1883 53),(R (R Z5815 u63 63) u127 127),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2645,Z6918,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z353 4),Z3761,Z7656,(R u4 Z353 4)⟩,⟨(R Z1231 u86 86),(R (R Z5088 u86 86) u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2030,(R Z6221 u111 111),Z2030,Z2030⟩,⟨(R (R u117 Z2752 117) u125 125),Z7066,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4132 u86 86) u91 91),(R (R Z7811 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R Z1444 u91 91),(R Z5363 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2204,(R (R Z6650 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u121 Z2938 121),(R Z7185 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4308,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u65 Z1694 65),Z5568,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2388,(R Z6790 u111 111),Z2388,Z2388⟩,⟨Z3204,Z7343,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3613,(R (R Z7511 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1093,Z4651,Z1093,Z1093⟩,⟨Z1935,Z5866,Z1935,Z1935⟩,⟨Z2670,(R (R Z6945 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z418 65),Z3803,(R Z7702 u111 111),(R u65 Z418 65)⟩,⟨Z1300,(R (R Z5150 u86 86) u106 106),Z1300,Z1300⟩,⟨Z2061,(R (R Z6290 u64 64) u128 128),Z2061,Z2061⟩,⟨(R u117 Z2785 117),Z7091,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4171 u86 86),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u14 Z658 14)⟩,⟨(R Z1496 u125 125),Z5401,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2239,Z6716,Z2239,Z2239⟩,⟨(R u121 Z2973 121),Z7217,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z875,(R (R (R Z4367 u63 63) u91 91) u127 127),Z875,Z875⟩,⟨Z1744,Z5687,Z1744,Z1744⟩,⟨Z2472,(R Z6836 u111 111),Z2472,Z2472⟩,⟨Z3355,(R Z7367 u111 111),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7420 u111 111),(R u65 Z25 65)⟩,⟨(R Z964 u91 91),Z4472,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1808,(R (R Z5724 u63 63) u127 127),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u14 Z243 14),Z3686,(R (R Z7563 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1158,(R (R Z4719 u63 63) u127 127),Z1158,Z1158⟩,⟨Z1971,Z6062,Z1971,Z1971⟩,⟨Z2707,Z7005,Z2707,Z2707⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3861,Z7759,(R (R Z492 u78 78) u106 106)⟩,⟨Z1337,(R (R (R Z5221 u63 63) u91 91) u127 127),Z1337,Z1337⟩,⟨(R u57 Z2091 57),Z6402,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2882,(R (R Z7136 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z706 15),Z4230,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1553,(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127),Z1553,Z1553⟩,⟨Z2287,(R (R Z6747 u64 64) u128 128),Z2287,Z2287⟩,⟨(R Z3073 u64 64),Z7267,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3538,(R Z7458 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),Z4548,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z5776 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2607,Z6901,Z2607,Z2607⟩⟩,⟨⟨(R Z332 u79 79),Z3725,Z7597,(R Z332 u79 79)⟩,⟨Z1186,(R Z5071 u86 86),Z1186,Z1186⟩,⟨Z2007,Z6153,Z2007,Z2007⟩,⟨(R u53 Z2735 53),Z7044,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3934 u106 106),(R (R Z7790 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1403,(R Z5313 u91 91),Z1403,Z1403⟩,⟨Z2151,Z6549,Z2151,Z2151⟩,⟨(R u57 Z2917 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4270,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1649 96),Z5535,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2360,(R (R Z6778 u64 64) u128 128),Z2360,Z2360⟩,⟨(R Z3103 u128 128),Z7298,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3577,(R (R Z7482 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R Z4583 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5842 u63 63) u127 127),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2649,Z6927,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z367 68),Z3776,(R (R Z7666 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u57 Z1245 57),(R Z5108 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2034,Z6234,Z2034,Z2034⟩,⟨(R u53 Z2756 53),Z7072,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z599,(R Z4142 u86 86),(R (R (R Z7816 u64 64) u111 111) u128 128),Z599⟩,⟨Z1469,(R (R Z5372 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2213,(R (R Z6669 u64 64) u128 128),Z2213,Z2213⟩,⟨(R (R u121 Z2945 121) u125 125),Z7191,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z811,(R (R Z4312 u63 63) u127 127),Z811,Z811⟩,⟨Z1712,(R (R Z5576 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u15 Z2410 15),Z6800,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7352 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3635,(R (R Z7521 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1100,Z4678,Z1100,Z1100⟩,⟨Z1945,(R (R Z5871 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2681,(R (R Z6958 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z427 65),Z3823,(R (R Z7722 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1311,(R Z5176 u86 86),Z1311,Z1311⟩,⟨Z2066,Z6310,Z2066,Z2066⟩,⟨(R u53 Z2807 53),Z7098,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4179 u86 86),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u14 Z662 14)⟩,⟨Z1500,(R (R Z5411 u63 63) u127 127),Z1500,Z1500⟩,⟨Z2243,Z6722,Z2243,Z2243⟩,⟨(R u121 Z2979 121),Z7229,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z888,(R Z4381 u106 106),Z888,Z888⟩,⟨(R Z1762 u106 106),Z5693,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2478 u64 64),Z6843,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3385,(R Z7380 u111 111),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3488,Z7435,(R u65 Z29 65)⟩,⟨(R Z969 u91 91),Z4489,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1816,Z5744,Z1816,Z1816⟩,⟨Z2560,(R Z6878 u111 111),Z2560,Z2560⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3696,(R Z7575 u111 111),(R (R Z279 u78 78) u86 86)⟩,⟨Z1164,(R (R Z4725 u63 63) u127 127),Z1164,Z1164⟩,⟨Z1975,Z6106,Z1975,Z1975⟩,⟨Z2714,(R Z7019 u111 111),Z2714,Z2714⟩⟩,⟨⟨(R u15 Z512 15),Z3866,(R (R Z7765 u64 64) u128 128),(R u15 Z512 15)⟩,⟨Z1343,(R (R Z5257 u63 63) u127 127),Z1343,Z1343⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6442,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2892,Z7141,Z2892,Z2892⟩⟩,⟨⟨(R u15 Z710 15),Z4242,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1570 15),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2292 u106 106),Z6755,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3078 u64 64),(R (R Z7277 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3543,Z7466,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4552 u63 63) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2611,Z6907,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z339 4),Z3730,(R (R Z7604 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),(R Z5076 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2016,Z6170,Z2016,Z2016⟩,⟨(R u117 Z2740 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z3970 u63 63) u127 127),(R (R Z7796 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1418,Z5328,Z1418,Z1418⟩,⟨Z2159,Z6594,Z2159,Z2159⟩,⟨(R u57 Z2928 57),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z726 15),Z4290,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5544 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u14 Z2364 14),Z6782,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3158,(R (R Z7306 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3585,(R (R Z7488 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4588 u63 63) u106 106) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R (R Z5852 u63 63) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2661,Z6934,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z377 68),Z3783,(R (R Z7684 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R (R Z5128 u86 86) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2047,Z6254,Z2047,Z2047⟩,⟨(R u53 Z2760 53),Z7076,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4149 u86 86) u106 106),(R Z7824 u111 111),(R u109 Z644 109)⟩,⟨Z1473,(R Z5377 u106 106),Z1473,Z1473⟩,⟨Z2223,(R (R Z6685 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u57 Z2949 57),Z7196,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4329 u91 91) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z5584,Z1723,Z1723⟩,⟨Z2455,Z6808,Z2455,Z2455⟩,⟨Z3333,Z7358,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3642,(R Z7528 u111 111),(R u65 Z206 65)⟩,⟨Z1134,(R (R Z4689 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1949,Z5970,Z1949,Z1949⟩,⟨Z2693,Z6976,Z2693,Z2693⟩⟩,⟨⟨Z436,Z3830,(R (R (R Z7731 u64 64) u111 111) u128 128),Z436⟩,⟨Z1316,(R (R (R Z5186 u63 63) u86 86) u127 127),Z1316,Z1316⟩,⟨Z2071,Z6334,Z2071,Z2071⟩,⟨(R u53 Z2819 53),Z7118,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z666 14),(R (R (R Z4187 u63 63) u86 86) u127 127),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u14 Z666 14)⟩,⟨(R u14 Z1508 14),(R (R Z5417 u63 63) u127 127),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2254,Z6733,Z2254,Z2254⟩,⟨(R u57 Z3001 57),Z7238,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z911 u86 86),Z4398,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1782,Z5699,Z1782,Z1782⟩,⟨Z2495,Z6848,Z2495,Z2495⟩,⟨Z3417,(R Z7392 u111 111),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3427,Z7401,(R u1 Z12 1)⟩,⟨Z917,Z4409,Z917,Z917⟩,⟨Z1792,(R Z5708 u106 106),Z1792,Z1792⟩,⟨(R (R Z2504 u111 111) u128 128),Z6857,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3671,(R Z7536 u111 111),(R u65 Z214 65)⟩,⟨Z1151,Z4698,Z1151,Z1151⟩,⟨Z1961,Z6006,Z1961,Z1961⟩,⟨Z2699,Z6992,Z2699,Z2699⟩⟩,⟨⟨(R u14 Z453 14),Z3839,Z7739,(R u14 Z453 14)⟩,⟨Z1328,(R (R (R Z5192 u63 63) u86 86) u127 127),Z1328,Z1328⟩,⟨Z2078,Z6354,Z2078,Z2078⟩,⟨(R u117 Z2844 117),Z7126,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4196 u91 91),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u14 Z1519 14),(R Z5425 u91 91),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2267,Z6739,Z2267,Z2267⟩,⟨(R u57 Z3015 57),Z7248,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,Z7448,(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R (R Z4510 u63 63) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),(R Z5757 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2585,Z6886,Z2585,Z2585⟩⟩,⟨⟨(R u15 Z301 15),Z3712,Z7586,(R u15 Z301 15)⟩,⟨Z1176,(R (R Z4730 u63 63) u127 127),Z1176,Z1176⟩,⟨Z1986,Z6126,Z1986,Z1986⟩,⟨(R u53 Z2722 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3876,(R (R Z7775 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨Z1358,(R (R Z5284 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2137,Z6494,Z2137,Z2137⟩,⟨Z2904,Z7148,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4252 u63 63) u127 127),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1635 96),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6768,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3093,(R (R Z7286 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,Z7472,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4566 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R (R Z5810 u63 63) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2636,(R Z6914 u111 111),Z2636,Z2636⟩⟩,⟨⟨(R u4 Z347 4),Z3758,(R Z7649 u111 111),(R u4 Z347 4)⟩,⟨Z1218,(R Z5084 u86 86),Z1218,Z1218⟩,⟨(R Z2027 u111 111),Z6198,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2747 117),Z7062,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4128 u86 86),(R (R Z7807 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u96 Z1433 96),Z5356,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2194,Z6630,Z2194,Z2194⟩,⟨(R u121 Z2934 121),Z7179,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z758,Z4302,Z758,Z758⟩,⟨(R u1 Z1668 1),Z5557,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u109 Z2376 109),Z6787,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3183,Z7334,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3594,Z7503,(R u68 Z166 68)⟩,⟨Z1087,(R (R Z4617 u63 63) u127 127),Z1087,Z1087⟩,⟨Z1929,(R (R Z5861 u63 63) u127 127),Z1929,Z1929⟩,⟨Z2667,Z6941,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z389 1),Z3793,(R (R Z7696 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),(R Z5139 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2056,Z6278,Z2056,Z2056⟩,⟨(R u117 Z2781 117),Z7085,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4165 u86 86),Z7835,(R u14 Z655 14)⟩,⟨Z1485,Z5397,Z1485,Z1485⟩,⟨(R Z2236 u111 111),(R (R Z6710 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2954 57),Z7202,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z859,(R Z4358 u91 91),Z859,Z859⟩,⟨Z1735,(R Z5665 u106 106),Z1735,Z1735⟩,⟨Z2465,(R (R Z6828 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3351,Z7364,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z7413,(R u65 Z21 65)⟩,⟨Z947,(R (R Z4417 u63 63) u127 127),Z947,Z947⟩,⟨Z1802,Z5720,Z1802,Z1802⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6861,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z228,Z3682,Z7542,Z228⟩,⟨Z1155,(R (R Z4708 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1965,(R (R Z6026 u64 64) u128 128),Z1965,Z1965⟩,⟨Z2704,Z7002,Z2704,Z2704⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3858,(R (R Z7753 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1334,Z5206,Z1334,Z1334⟩,⟨Z2082,Z6370,Z2082,Z2082⟩,⟨Z2878,Z7131,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z676 14),(R Z4214 u106 106),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1533,(R Z5455 u91 91),Z1533,Z1533⟩,⟨Z2276,Z6744,Z2276,Z2276⟩,⟨(R (R Z3050 u91 91) u127 127),Z7260,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3533,(R (R Z7452 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),Z4520,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2600,Z6897,Z2600,Z2600⟩⟩,⟨⟨Z323,Z3718,Z7590,Z323⟩,⟨Z1180,(R (R Z5058 u86 86) u91 91),Z1180,Z1180⟩,⟨Z2001,Z6149,Z2001,Z2001⟩,⟨(R u53 Z2729 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3881,(R Z7784 u111 111),(R u4 Z551 4)⟩,⟨Z1394,(R (R Z5309 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2145,Z6538,Z2145,Z2145⟩,⟨(R Z2909 u128 128),(R (R Z7157 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z719 15),Z4258,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1643 96),Z5528,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6775,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R Z3100 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3572,(R (R Z7478 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u53 Z1032 53),(R Z4577 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1887 53),(R (R Z5816 u63 63) u127 127),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2646,Z6919,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z361 68),Z3762,(R Z7657 u111 111),(R u68 Z361 68)⟩,⟨Z1235,(R (R Z5100 u86 86) u91 91),Z1235,Z1235⟩,⟨Z2031,(R Z6222 u111 111),Z2031,Z2031⟩,⟨Z2753,(R (R Z7067 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z590 68),(R Z4133 u86 86),(R Z7812 u111 111),(R u68 Z590 68)⟩,⟨Z1447,Z5366,Z1447,Z1447⟩,⟨Z2207,Z6654,Z2207,Z2207⟩,⟨(R u121 Z2942 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4309 u63 63) u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1698 65),Z5570,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6792 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7344,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3620,Z7512,(R u68 Z170 68)⟩,⟨Z1097,(R (R Z4670 u63 63) u127 127),Z1097,Z1097⟩,⟨Z1937,(R (R Z5867 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2671,Z6946,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z421 65),Z3806,Z7703,(R u65 Z421 65)⟩,⟨Z1302,(R (R (R (R Z5156 u63 63) u86 86) u106 106) u127 127),Z1302,Z1302⟩,⟨Z2062,Z6294,Z2062,Z2062⟩,⟨(R u117 Z2787 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4172 u86 86),(R (R Z7842 u64 64) u128 128),(R u14 Z659 14)⟩,⟨(R Z1497 u125 125),(R (R Z5402 u63 63) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2240 u111 111),Z6718,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2974 121),Z7220,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z879,(R (R (R Z4368 u63 63) u91 91) u127 127),Z879,Z879⟩,⟨Z1750,Z5689,Z1750,Z1750⟩,⟨(R Z2475 u64 64),(R (R Z6838 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3357,(R (R Z7369 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R (R Z7422 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z966,(R Z4473 u106 106),Z966,Z966⟩,⟨Z1813,(R (R Z5737 u63 63) u127 127),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6870,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u14 Z248 14),Z3690,(R (R (R Z7565 u64 64) u111 111) u128 128),(R u14 Z248 14)⟩,⟨Z1160,(R (R Z4720 u63 63) u127 127),Z1160,Z1160⟩,⟨Z1972,Z6078,Z1972,Z1972⟩,⟨Z2709,(R Z7006 u111 111),Z2709,Z2709⟩⟩,⟨⟨Z493,Z3862,(R Z7760 u111 111),Z493⟩,⟨Z1338,Z5229,Z1338,Z1338⟩,⟨(R u57 Z2093 57),Z6410,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2883 u64 64),Z7137,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4237,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1564,(R Z5479 u91 91),Z1564,Z1564⟩,⟨(R Z2289 u106 106),Z6748,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z7271 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3539,Z7459,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4549 u63 63) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2608,Z6902,Z2608,Z2608⟩⟩,⟨⟨(R Z333 u79 79),Z3726,Z7600,(R Z333 u79 79)⟩,⟨(R Z1203 u32 32),(R (R (R Z5072 u63 63) u86 86) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2009,Z6154,Z2009,Z2009⟩,⟨(R u53 Z2736 53),Z7046,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3935 u106 106),(R Z7791 u111 111),(R u4 Z560 4)⟩,⟨Z1404,(R (R Z5317 u91 91) u106 106),Z1404,Z1404⟩,⟨Z2154,Z6550,Z2154,Z2154⟩,⟨(R u57 Z2918 57),(R Z7167 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4273 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1653 96),Z5538,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u14 Z2361 14),Z6779,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3104 u128 128),Z7301,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3581,(R Z7483 u111 111),(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4585 u63 63) u106 106) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R (R Z5846 u63 63) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2658,Z6928,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z371 68),Z3778,(R Z7675 u111 111),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R Z5111 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2038,Z6238,Z2038,Z2038⟩,⟨(R u53 Z2757 53),Z7073,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4143 u86 86),(R (R Z7817 u64 64) u128 128),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1470,(R Z5373 u106 106),Z1470,Z1470⟩,⟨Z2215,(R (R Z6670 u64 64) u128 128),Z2215,Z2215⟩,⟨Z2946,Z7192,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z814 1),(R Z4314 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,(R (R Z5580 u63 63) u127 127),Z1717,Z1717⟩,⟨(R u15 Z2419 15),Z6801,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3209 u125 125),Z7353,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3637,Z7522,(R u68 Z174 68)⟩,⟨Z1101,Z4681,Z1101,Z1101⟩,⟨Z1946,(R (R Z5872 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2684,Z6961,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z428 65),Z3827,(R (R Z7726 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1312,(R (R (R Z5177 u63 63) u86 86) u127 127),Z1312,Z1312⟩,⟨Z2067,Z6322,Z2067,Z2067⟩,⟨(R u53 Z2809 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4184 u86 86),(R (R Z7848 u64 64) u128 128),(R u14 Z663 14)⟩,⟨Z1505,Z5413,Z1505,Z1505⟩,⟨Z2245,(R Z6728 u111 111),Z2245,Z2245⟩,⟨(R u121 Z2981 121),Z7232,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z894,(R Z4382 u106 106),Z894,Z894⟩,⟨(R Z1763 u106 106),Z5694,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2480 u64 64),Z6844,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3388,(R Z7385 u111 111),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,Z7439,(R u65 Z30 65)⟩,⟨Z970,Z4497,Z970,Z970⟩,⟨Z1818,(R (R Z5746 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2576,(R (R Z6880 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3697,Z7576,(R (R Z280 u78 78) u86 86)⟩,⟨Z1165,(R (R Z4726 u63 63) u127 127),Z1165,Z1165⟩,⟨Z1976,Z6110,Z1976,Z1976⟩,⟨Z2715,(R (R Z7021 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨Z517,Z3868,(R (R (R Z7767 u64 64) u111 111) u128 128),Z517⟩,⟨Z1346,(R Z5258 u106 106),Z1346,Z1346⟩,⟨(R u121 Z2123 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2895,(R Z7142 u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z711 15),Z4244,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1581 96),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2293,(R Z6761 u111 111),Z2293,Z2293⟩,⟨Z3086,(R Z7280 u111 111),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3547,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4553 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2613,Z6908,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z340 4),Z3732,(R (R Z7629 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),(R Z5077 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2022,Z6174,Z2022,Z2022⟩,⟨(R u117 Z2741 117),Z7053,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4122 u86 86),(R (R Z7802 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R Z1419 u32 32),Z5333,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2160,(R (R Z6598 u64 64) u128 128),Z2160,Z2160⟩,⟨(R u57 Z2929 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4291,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5545 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2365,Z6783,Z2365,Z2365⟩,⟨(R Z3179 u64 64),Z7310,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3586,Z7491,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z4596,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5855,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2662,Z6935,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z378 68),Z3784,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),(R Z5129 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2050,Z6258,Z2050,Z2050⟩,⟨(R u53 Z2761 53),Z7077,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4151 u86 86) u106 106),(R (R Z7826 u64 64) u128 128),(R u109 Z645 109)⟩,⟨Z1474,(R Z5379 u106 106),Z1474,Z1474⟩,⟨Z2224,(R (R Z6686 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z2950 57),Z7197,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4330 u91 91) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R (R Z5585 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2458,Z6809,Z2458,Z2458⟩,⟨Z3335,(R Z7359 u111 111),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3644,(R (R Z7530 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1135,(R (R Z4690 u63 63) u127 127),Z1135,Z1135⟩,⟨Z1950,Z5974,Z1950,Z1950⟩,⟨Z2694,(R (R Z6981 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨Z440,Z3832,Z7734,Z440⟩,⟨Z1319,(R Z5188 u86 86),Z1319,Z1319⟩,⟨Z2072,(R Z6338 u111 111),Z2072,Z2072⟩,⟨(R u53 Z2822 53),Z7119,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R Z4188 u63 63) u86 86) u127 127),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1509,(R Z5419 u91 91),Z1509,Z1509⟩,⟨Z2256,Z6734,Z2256,Z2256⟩,⟨(R u57 Z3002 57),Z7239,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z913 u86 86),Z4399,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1787,(R (R Z5701 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2498,Z6852,Z2498,Z2498⟩,⟨Z3420,(R (R Z7394 u64 64) u128 128),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36185 ok36185)
