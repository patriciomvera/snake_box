import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s26770 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1035940075085283404) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7896134315035445444742) (lf 1022438071759241238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 8117423166527531106340) (lf 892971) (lf 892971))) (node (node (lf 1646761) (lf 3441023) (lf 1646761) (lf 1646761)) (node (lf 3288653839) (lf 963869284357554228) (lf 3288653839) (lf 3288653839)) (node (lf 12322920481182758551566) (lf 140752723574840) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419347177) (lf 1153049060304551992) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161207443) (lf 1144014369836744758) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 125358016593996) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384969) (lf 1153006176531857422) (lf 14564384969) (lf 14564384969)) (lf 16577781943)) (node (node (lf 102815008776339) (lf 1035945571099918422) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341815) (lf 1135032458745413732) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 1153024868766679062) (lf 843875) (lf 843875)) (lf 3162383))) (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999046) (lf 16107421808) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13490512069) (lf 1022438072430329888) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 1153025969352065062) (lf 1859755) (lf 1859755))) (node (node (lf 9887797105876965343236) (lf 1294341) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 8043618185729653817398) (lf 3959857203) (lf 3959857203)) (node (lf 12396576851988690042896) (lf 1022431477776384068) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 1153029269497610302) (lf 958515) (lf 958515))) (node (node (lf 10256777044238889312262) (lf 1144016568994218042) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8120639543) (lf 119860592590926) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605901) (lf 1153022669206519822) (lf 68725718605901) (lf 68725718605901)) (lf 68727329366109)) (node (node (lf 14832378005) (lf 1135032459349426276) (lf 14832378005) (lf 14832378005)) (node (lf 1144019321196298398) (lf 1022420478901846028) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9003074085041039229124) (lf 1153042461221421082) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178785))) (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 126454441377894) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 1022413883576811558) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 8560136023695180660784) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731791) (lf 138549069406332) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 9371972910223507357750) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 140752723837016) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1153042464039993412) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 1026933973798649934) (lf 3825410069) (lf 3825410069)) (node (lf 101717040758936) (lf 139652339056726) (lf 101717040758936) (lf 101717040758936)) (node (lf 1761439) (lf 8560009907512451268628) (lf 1761439) (lf 1761439)) (lf 14093884496544902529086)) (node (node (lf 105014166282395) (lf 139646433427463) (lf 105014166282395) (lf 105014166282395)) (node (lf 1441184869865881632) (lf 1022424877082640398) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9076870068535266394278) (lf 8117396142730743578656) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375413))) (node (node (node (lf 598041) (lf 3375481) (lf 598041) (lf 598041)) (node (lf 12685025445) (lf 112162266251316) (lf 12685025445) (lf 12685025445)) (node (lf 100344827939109294114947084) (lf 1022435874480783408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114734831) (lf 7969840217733447778360) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 1135006071070359604) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 8043744288718243676218) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384919) (lf 7010591487311040937996) (lf 14564384919) (lf 14564384919)) (lf 138554908639412)) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (node (lf 2105561) (lf 1153030366190682132) (lf 2105561) (lf 2105561)) (lf 3416479)) (node (node (lf 7010483411371519295630) (lf 12215107638) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125907840311491) (lf 1022425976996937748) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751488355205353373736) (lf 8560181050895361425440) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375425)))) (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 12148088997) (lf 1144026466142371916) (lf 12148088997) (lf 12148088997)) (node (lf 8486466157489704943750) (lf 1022424877887946778) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 1153035864822644772) (lf 811051) (lf 811051))) (node (node (lf 1812045835) (lf 98965106622469) (lf 1812045835) (lf 1812045835)) (node (lf 4228210703) (lf 8855464075059188760628) (lf 4228210703) (lf 4228210703)) (node (lf 14027448519) (lf 1022431477239513148) (lf 14027448519) (lf 14027448519)) (node (lf 141303419314353) (lf 1153025970828460092) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 138552156323916) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278171) (lf 7010483402019495477262) (lf 51133398278171) (lf 51133398278171)) (lf 13872496543863466164280)) (node (node (lf 10805797013) (lf 1135024762768031830) (lf 10805797013) (lf 10805797013)) (node (lf 8523341879) (lf 9372081023002843512934) (lf 8523341879) (lf 8523341879)) (node (lf 1859747) (lf 1153042460952985622) (lf 1859747) (lf 1859747)) (lf 3178773))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 981902377114878038) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 1022413883442593828) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 1153035864956862502) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 117658348462166) (lf 13758472331) (lf 13758472331)) (node (lf 12282405043) (lf 927841586850152502) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226405969936) (lf 140752723673156) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811091) (lf 8117540274411494113342) (lf 811091) (lf 811091))) (node (node (lf 118209782210711) (lf 13690830855) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 138552290541646) (lf 3825639449) (lf 3825639449)) (node (lf 1810651) (lf 1153030365788028942) (lf 1810651) (lf 1810651)) (lf 14020088513050138345532)) (node (node (lf 12684796045) (lf 1080990363466727526) (lf 12684796045) (lf 12684796045)) (node (lf 4228358193) (lf 1022435872064864268) (lf 4228358193) (lf 4228358193)) (node (lf 9003074083391570215076) (lf 6936768493214165762080) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326241))) (node (node (node (lf 188423) (lf 3506539) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 1144046257351671920) (lf 12416589993) (lf 12416589993)) (node (lf 14698537163) (lf 1022424878693253158) (lf 14698537163) (lf 14698537163)) (node (lf 1941709) (lf 8117423173124600873008) (lf 1941709) (lf 1941709))) (node (node (lf 3288473613) (lf 819754097288069172) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 9298077849736501100602) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 5903597691702104670220) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1153049061244076102) (lf 1859763) (lf 1859763))) (node (node (lf 5973155865) (lf 113258758340686) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 138553095848026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114554583) (lf 7674638249566820237332) (lf 17114554583) (lf 17114554583)) (lf 17249067199)) (node (node (lf 10805829775) (lf 819754098831573044) (lf 10805829775) (lf 10805829775)) (node (lf 13624713411) (lf 1022435872199081998) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 7674692299359418548256) (lf 1908841) (lf 1908841)) (lf 3424567))) (node (node (node (lf 1253511) (lf 3187075) (lf 1253511) (lf 1253511)) (node (lf 15906349233) (lf 8043708256622689763380) (lf 15906349233) (lf 15906349233)) (node (lf 8707854109071898132676) (lf 140752723509296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788341966) (lf 7305766438277950718008) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1204243) (lf 927841587856785462) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9298140900131284402234) (lf 1499191) (lf 1499191)) (node (lf 14430134471) (lf 1153025967607234572) (lf 14430134471) (lf 14430134471)) (lf 8121147479)) (node (node (lf 1270064574753816586) (lf 983045) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8389107765) (lf 139654889193596) (lf 8389107765) (lf 8389107765)) (node (lf 2105505) (lf 1153009475603660822) (lf 2105505) (lf 2105505)) (lf 3178761)) (node (node (lf 1319065) (lf 1144014371514466358) (lf 1319065) (lf 1319065)) (node (lf 1026930679425286276) (lf 1022438071625023508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388489) (lf 8560262115688654241824) (lf 132506789388489) (lf 132506789388489)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3211609) (lf 286739) (lf 286739)) (node (lf 3691323431) (lf 1035941174596911182) (lf 3691323431) (lf 3691323431)) (node (lf 5973286983) (lf 1022413883174158368) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 7969786164642314584102) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 138547525812229) (lf 10403045515) (lf 10403045515)) (node (lf 11142328850567661928462) (lf 1035926878395613236) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 131405666967695) (lf 140752723607612) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107210014896) (lf 1153030368875036732) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268876947) (lf 1026922978682372154) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 9298140910026889052236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388745191309338) (lf 1153011674090078222) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1040507)) (node (node (lf 10403094669) (lf 1080983766262743130) (lf 10403094669) (lf 10403094669)) (node (lf 8523341883) (lf 124807724097604) (lf 8523341883) (lf 8523341883)) (node (lf 59930162274341) (lf 7010555466210603302938) (lf 59930162274341) (lf 59930162274341)) (lf 3293461))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 1144031963700510806) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 1022425978070679588) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 6936804530807277813808) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961593089371192508422) (lf 119857371717722) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550856883) (lf 12214796342) (lf 12550856883) (lf 12550856883)) (node (lf 14027432137) (lf 1044959921408114758) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 1153049060707205182) (lf 2023669) (lf 2023669))) (node (node (lf 7896026205551489900678) (lf 1035940073541779532) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120639513) (lf 9298140911126400680014) (lf 8120639513) (lf 8120639513)) (node (lf 2072797) (lf 1153042460416114702) (lf 2072797) (lf 2072797)) (lf 9445872513900345000124)) (node (node (lf 846764701211852940) (lf 1135033558995271782) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4228259873) (lf 1022398488803180558) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563847118798886) (lf 8117360113933724549152) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260709))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 483371) (lf 7527091336166825705524) (lf 483371) (lf 483371)) (node (lf 8043708269824413548682) (lf 1044959919260631078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 925807) (lf 1153030368069730352) (lf 925807) (lf 925807))) (node (node (lf 5436219409) (lf 12080685108) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447589) (lf 9371873833230728282170) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587159) (lf 1153002877862707212) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389599349) (lf 1153049061915164752) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563877015) (lf 14362402902) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 15301804132) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114521759) (lf 7674674278363839266836) (lf 17114521759) (lf 17114521759)) (lf 141304359002353)) (node (node (lf 10671579287) (lf 12080889908) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 140754333843470) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 1153024869437767712) (lf 66527500755017) (lf 66527500755017)) (lf 3277113))) (node (node (node (lf 1253509) (lf 3416479) (lf 1253509) (lf 1253509)) (node (lf 1062952877965000868) (lf 119858847760436) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854107422429315212) (lf 1022421581366280248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 8560145035292481929272) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812127763) (lf 981884780365135879) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 9372026955618059157562) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430036119) (lf 1153042460281896972) (lf 14430036119) (lf 14430036119)) (lf 8523800631)) (node (node (lf 10671579275) (lf 16912523388) (lf 10671579275) (lf 10671579275)) (node (lf 1548475) (lf 9298239996915272777818) (lf 1548475) (lf 1548475)) (node (lf 17248788689) (lf 1153018271696814102) (lf 17248788689) (lf 17248788689)) (lf 3293449)) (node (node (lf 11208532131) (lf 981886983952089146) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 1022405086409916438) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855486620552901755048) (lf 6789149506826970382372) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 14362591318) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028805) (lf 1022424878290599968) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 8117396146029278461990) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 102265185689658) (lf 13624369291) (lf 13624369291)) (node (lf 16174686353) (lf 1135006070466347060) (lf 16174686353) (lf 16174686353)) (node (lf 8781587041621250719886) (lf 1022431477373730878) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818463007429755056) (lf 1153040264479834172) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1237015) (lf 1135009369605242938) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8855473095452583051340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569883) (lf 1153018271159943182) (lf 14698569883) (lf 14698569883)) (lf 2089211)) (node (node (lf 14832328845) (lf 1035953267681312868) (lf 14832328845) (lf 14832328845)) (node (lf 140200551866527) (lf 1022405085738827788) (lf 140200551866527) (lf 140200551866527)) (node (lf 130307766132933) (lf 1153024869035114522) (lf 130307766132933) (lf 130307766132933)) (lf 3227927))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 1144034162723766362) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 1022435873675477028) (lf 5302231115) (lf 5302231115)) (node (lf 16980517101) (lf 8117396151526836600880) (lf 16980517101) (lf 16980517101))) (node (node (lf 927828394321764486) (lf 125354929872996) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12550824083) (lf 963870383869182006) (lf 12550824083) (lf 12550824083)) (node (lf 16174948553) (lf 1044959922079203408) (lf 16174948553) (lf 16174948553)) (node (lf 2007219) (lf 7969930296323065118788) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 13825515598) (lf 2214797335) (lf 2214797335)) (node (lf 833265998702641304) (lf 126458199326806) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2089179) (lf 6789122476433113088020) (lf 2089179) (lf 2089179)) (lf 1720444884832141422)) (node (node (lf 990895282450497676) (lf 1144046255673950320) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 3825606689) (lf 1022408384407977998) (lf 3825606689) (lf 3825606689)) (node (lf 128108608413863) (lf 7010591498306157215776) (lf 128108608413863) (lf 128108608413863)) (lf 3309863))) (node (node (node (lf 335879) (lf 3391859) (lf 335879) (lf 335879)) (node (lf 12550758563) (lf 9297978767246163886132) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1022421580829409328) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 1153042462697816112) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 1026919680013271092) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 131953878499386) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384979) (lf 1153011673955860492) (lf 14564384979) (lf 14564384979)) (lf 8389566517)) (node (node (lf 12416458905) (lf 15301910628) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 15436021862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810641) (lf 1153024868632461332) (lf 1810641) (lf 1810641)) (lf 141304291885296)) (node (node (lf 105014031999119) (lf 98966650683444) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953832472922519257092) (lf 1022413882368851988) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227497) (lf 8117423164328507850784) (lf 62129454227497) (lf 62129454227497)) (lf 3473723))) (node (node (node (lf 1384593) (lf 3539325) (lf 1384593) (lf 1384593)) (node (lf 1062952877964951692) (lf 12080578612) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 44535523106831) (lf 1022435875017654328) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312604388730732592) (lf 1153035866164822072) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013707411) (lf 100064484589622) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 927853681478058060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 6789077437138304417806) (lf 1777753) (lf 1777753)) (lf 17114783975)) (node (node (lf 14698111123) (lf 17046683655) (lf 14698111123) (lf 14698111123)) (node (lf 16980091061) (lf 1035953266674679908) (lf 16980091061) (lf 16980091061)) (node (lf 17248755873) (lf 7969822184643240591382) (lf 17248755873) (lf 17248755873)) (lf 3244301)) (node (node (lf 8338730055520019054755) (lf 13691502668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 1022424877619511318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 1153018272636338212) (lf 909421) (lf 909421)) (lf 3440975))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 1080976071359070284) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486430125394151096454) (lf 1044959918186889238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 1153025969217847332) (lf 909411) (lf 909411))) (node (node (lf 7379454317793767374980) (lf 3473791) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7449485351) (lf 9298140896832749518900) (lf 7449485351) (lf 7449485351)) (node (lf 12322920480632667160590) (lf 1022421581634715708) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057856721) (lf 7674701321951836094524) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 1144014369970962486) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 126457528238156) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 6125039686479826386958) (lf 14564384921) (lf 14564384921)) (lf 16577650871)) (node (node (lf 102815008776331) (lf 1080981567239487574) (lf 102815008776331) (lf 102815008776331)) (node (lf 516155) (lf 1144039658134372452) (lf 516155) (lf 516155)) (node (lf 1876195) (lf 1153025968278323222) (lf 1876195) (lf 1876195)) (lf 3211535))) (node (node (node (lf 1335431) (lf 3195229) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 1294456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399367) (lf 1044959918857977888) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 1153029267886997542) (lf 2056395) (lf 2056395))) (node (node (lf 1207006482449645572) (lf 1294469) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3959873587) (lf 9371783759039157452854) (lf 3959873587) (lf 3959873587)) (node (lf 101553901283135817486237712) (lf 1022435875822960708) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 8560181067388035842110) (lf 974947) (lf 974947))) (node (node (lf 100615582834835) (lf 927853682484691020) (lf 100615582834835) (lf 100615582834835)) (node (lf 66524279136297) (lf 125358150811726) (lf 66524279136297) (lf 66524279136297)) (node (lf 191323345494106) (lf 1153024868229808142) (lf 191323345494106) (lf 191323345494106)) (lf 14020088513050675347548)) (node (node (lf 12684894349) (lf 1135032459483644004) (lf 12684894349) (lf 12684894349)) (node (lf 139650796044446) (lf 1022424876948422668) (lf 139650796044446) (lf 139650796044446)) (node (lf 9003074085041039229092) (lf 1153049058291286042) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211553))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 1135033560538775654) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 1022418281623388198) (lf 14698520779) (lf 14698520779)) (node (lf 1941733) (lf 1153024870511509552) (lf 1941733) (lf 1941733))) (node (node (lf 3288473615) (lf 139648581017726) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 9298239977124063477814) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 1044959922884509788) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 1153049061109858372) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 1035941173053407310) (lf 5972893717) (lf 5972893717)) (node (lf 101716906541208) (lf 125358956118106) (lf 101716906541208) (lf 101716906541208)) (node (lf 2089167) (lf 6789194534027151147028) (lf 2089167) (lf 2089167)) (lf 17249067255)) (node (node (lf 88521357582479) (lf 139647037456504) (lf 88521357582479) (lf 88521357582479)) (node (lf 1597507) (lf 1022425976594284558) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 8560118000500578123808) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424565))) (node (node (node (lf 598057) (lf 3408249) (lf 598057) (lf 598057)) (node (lf 11879620749) (lf 8043699249423435006004) (lf 11879620749) (lf 11879620749)) (node (lf 100344827939107644646129676) (lf 1022438073504071728) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194319) (lf 8117414170323392626744) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027071633) (lf 1135006071204577332) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 963872582892437562) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1153022669072302092) (lf 135804250415303) (lf 135804250415303)) (lf 2023543)) (node (node (lf 50031738707987) (lf 16107044869) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124085) (lf 139654083887216) (lf 4094124085) (lf 4094124085)) (node (lf 1777825) (lf 1153042460818767892) (lf 1777825) (lf 1777825)) (lf 3514795)) (node (node (lf 1318945) (lf 1080963976731164726) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 936830092997951508) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404901) (lf 1153030366995988512) (lf 132506789404901) (lf 132506789404901)) (lf 3408193)))) (node (node (node (node (lf 548871) (lf 3473751) (lf 548871) (lf 548871)) (node (lf 15369412773) (lf 13825720398) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 1022438072027676698) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 1153042461892509732) (lf 614443) (lf 614443))) (node (node (lf 1812062219) (lf 113258757996549) (lf 1812062219) (lf 1812062219)) (node (lf 4228177935) (lf 1026919679140855860) (lf 4228177935) (lf 4228177935)) (node (lf 131405666967751) (lf 1022435875286089788) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789224625) (lf 8117450201319434911804) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1243006692703223812) (lf 963872583899070522) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015642742935) (lf 139651667968076) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398212635) (lf 7674566188674247294990) (lf 51133398212635) (lf 51133398212635)) (lf 13872496543863466033208)) (node (node (lf 10805797005) (lf 1135024762902249558) (lf 10805797005) (lf 10805797005)) (node (lf 1040447) (lf 1135039055815180400) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 1153049058022850582) (lf 1876069) (lf 1876069)) (lf 3195157))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 1080981568917209174) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 1022418281489170468) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 8560262118987189125158) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187981) (lf 117658348077063) (lf 1187981) (lf 1187981)) (node (lf 12550840499) (lf 119858981978166) (lf 12550840499) (lf 12550840499)) (node (lf 14027448525) (lf 1022431477910601798) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 1153040264614051902) (lf 811059) (lf 811059))) (node (node (lf 6715326495144419672198) (lf 13691314252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120639541) (lf 139651802185806) (lf 8120639541) (lf 8120639541)) (node (lf 14832853197) (lf 1153035863346249742) (lf 14832853197) (lf 14832853197)) (lf 114852565098911132447113276)) (node (node (lf 14832279693) (lf 126452763656294) (lf 14832279693) (lf 14832279693)) (node (lf 4228358177) (lf 1022438071088152588) (lf 4228358177) (lf 4228358177)) (node (lf 1892455) (lf 7010555469509138186272) (lf 1892455) (lf 1892455)) (lf 3178789))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 138549069316216) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 1022425978204897318) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 8560145030894435418160) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 837768495663366196) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593222676) (lf 113262180548666) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14698569875) (lf 7674485122781442850828) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 8560262142076933308496) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 1135020364855738446) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 139652607492186) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114554575) (lf 1153018271562596372) (lf 17114554575) (lf 17114554575)) (lf 17114783935)) (node (node (lf 12819112095) (lf 837768497341087796) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 1022438071222370318) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 7969840204539308245024) (lf 62129454243941) (lf 62129454243941)) (lf 3473719))) (node (node (node (lf 1384583) (lf 3219847) (lf 1384583) (lf 1384583)) (node (lf 15906250893) (lf 8412643138097551884340) (lf 15906250893) (lf 15906250893)) (node (lf 8117504253868195217548) (lf 140749300523056) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 7674701319752812838968) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 12214919222) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 9371927876426256826426) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134423) (lf 1153029266142167052) (lf 14430134423) (lf 14430134423)) (lf 8121147447)) (node (node (lf 1270064576834265106) (lf 1089656) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1423205656064114740) (lf 1135024762164019286) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 14832836817) (lf 1153012774138593302) (lf 14832836817) (lf 14832836817)) (lf 3211529)) (node (node (lf 1319057) (lf 918836589168787514) (lf 1319057) (lf 1319057)) (node (lf 1026932878448541828) (lf 1044959918052671508) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388457) (lf 1153040262600785952) (lf 132506789388457) (lf 132506789388457)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3227993) (lf 548883) (lf 548883)) (node (lf 6912548903) (lf 1080977170870698062) (lf 6912548903) (lf 6912548903)) (node (lf 7047028807) (lf 1022418281220735008) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 8560081975002093977638) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 139647037456389) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 9298194940028278063156) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 140754334220348) (lf 13893198023) (lf 13893198023)) (node (lf 8892402629997261095088) (lf 8117504244514963456060) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12147925139) (lf 102263507845178) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 8486529206778466173004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 7674593210272011567118) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1007707)) (node (node (lf 12684845205) (lf 119855828107354) (lf 12684845205) (lf 12684845205)) (node (lf 8523341879) (lf 1022395190134030348) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280644) (lf 1153018271965249562) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326229))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1080983767940464730) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 936838889090973732) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 7010591507102250238000) (lf 7315693645) (lf 7315693645))) (node (node (lf 711647915559436422) (lf 119857371365383) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388643) (lf 138550679928886) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579145) (lf 140750776721478) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056437) (lf 7674737355146901635140) (lf 2056437) (lf 2056437))) (node (node (lf 7896026205551422750854) (lf 112159246712908) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94300641405253634983526424) (lf 1026933972792016974) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16980353229) (lf 1153049057485979662) (lf 16980353229) (lf 16980353229)) (lf 9445872513899808129212)) (node (node (lf 990879889287708812) (lf 1144040758115811430) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4094107697) (lf 1022399588314824718) (lf 4094107697) (lf 4094107697)) (node (lf 108203214782563297027211302) (lf 8560081971703559094304) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309861))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 1400995) (lf 7600878312461798129716) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 140752723427366) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 1153035865627951152) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 12080021511) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 119859250413626) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 7674566187574735667212) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 1153042465382170712) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780629) (lf 14630469637) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 138553766936676) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114456223) (lf 7969822183543728963604) (lf 17114456223) (lf 17114456223)) (lf 17249067261)) (node (node (lf 105014032031887) (lf 963869286907691060) (lf 105014032031887) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 1022399588717477908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500754985) (lf 7305766425083811184672) (lf 66527500754985) (lf 66527500754985)) (lf 3359035))) (node (node (node (lf 1384581) (lf 3441021) (lf 1384581) (lf 1384581)) (node (lf 1062946280492531852) (lf 125356405981236) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854109071898083468) (lf 1022424879901212728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992432) (lf 1153025970560024632) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5570256915) (lf 1026920779524898870) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 1144016568390189114) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 1153049057351761932) (lf 16577650839) (lf 16577650839)) (lf 7986798679)) (node (node (lf 12550660251) (lf 16912539772) (lf 12550660251) (lf 12550660251)) (node (lf 16980091067) (lf 1135026961187274842) (lf 16980091067) (lf 16980091067)) (node (lf 14832771233) (lf 7010591492808599076886) (lf 14832771233) (lf 14832771233)) (lf 3326217)) (node (node (lf 12013838499) (lf 102265185566778) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 1022407285433204758) (lf 56630151028807) (lf 56630151028807)) (node (lf 1049465172316979368) (lf 7674593222366639472676) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 819747502366670982) (lf 14631026778) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5973352521) (lf 1022425977802244128) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 8560118003799113007142) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 112160790339660) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953274978448) (lf 9372080995515052818484) (lf 131953274978448) (lf 131953274978448)) (node (lf 1712209) (lf 1044959920871243838) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 8560280145480326545468) (lf 974965) (lf 974965))) (node (node (lf 10256632912558071889926) (lf 1135009369000722439) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1515577) (lf 1035940072535146572) (lf 1515577) (lf 1515577)) (node (lf 14698504347) (lf 7010591488410552565774) (lf 14698504347) (lf 14698504347)) (lf 2056411)) (node (node (lf 14832607387) (lf 1080989263955099748) (lf 14832607387) (lf 14832607387)) (node (lf 140200551833759) (lf 1022408384273760268) (lf 140200551833759) (lf 140200551833759)) (node (lf 134705812644037) (lf 1153025968546758682) (lf 134705812644037) (lf 134705812644037)) (lf 3277079))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 1035953269224816740) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 1022438072698765348) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 8560118009296671146032) (lf 16175177933) (lf 16175177933))) (node (node (lf 927828394254614662) (lf 131951999639664) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482805) (lf 9298140897932261146678) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 140752723771472) (lf 16174948497) (lf 16174948497)) (node (lf 2056439) (lf 8560226106682844512324) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 13825064967) (lf 3825410071) (lf 3825410071)) (node (lf 101717040857256) (lf 131955757547606) (lf 101717040857256) (lf 101717040857256)) (node (lf 1794207) (lf 7231844334202947633172) (lf 1794207) (lf 1794207)) (lf 14093884496544902529086)) (node (node (lf 990895282853150860) (lf 138547391594616) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1441185969646010416) (lf 1022413881966198798) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 131407143297191) (lf 7305739403486046912544) (lf 131407143297191) (lf 131407143297191)) (lf 3359023))) (node (node (node (lf 204817) (lf 3424627) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 102266661453876) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 1022424879364341808) (lf 51132727140365) (lf 51132727140365)) (node (lf 1040495) (lf 1153049059767681072) (lf 1040495) (lf 1040495))) (node (node (lf 10805715085) (lf 1035926879402246196) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 12483231802) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 6789194529629104635916) (lf 119311441748119) (lf 119311441748119)) (lf 16980549861)) (node (node (lf 14563942553) (lf 15301640199) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 138553901154406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2105565) (lf 8117423157731438084116) (lf 2105565) (lf 2105565)) (lf 3162371)) (node (node (lf 10671546511) (lf 1135006072748081204) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 1022418280415428628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738601) (lf 1153025968949411872) (lf 66527500738601) (lf 66527500738601)) (lf 3522875))) (node (node (node (lf 1646737) (lf 3359103) (lf 1646737) (lf 1646737)) (node (lf 3288686631) (lf 138550545711156) (lf 3288686631) (lf 3288686631)) (node (lf 43435743043599) (lf 1022438074040942648) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419363561) (lf 8560262128882793775160) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161191059) (lf 100064618807350) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 9298086866831360507980) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549287205854838808) (lf 7305586271203111387150) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 17114783959)) (node (node (lf 12550627467) (lf 17046757502) (lf 12550627467) (lf 12550627467)) (node (lf 16980091061) (lf 9298194966416557129828) (lf 16980091061) (lf 16980091061)) (node (lf 17248690337) (lf 8560117995003019984918) (lf 17248690337) (lf 17248690337)) (lf 3260685)) (node (node (lf 1351717) (lf 963882481047224396) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1022425977131155478) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 1153022670682914852) (lf 893027) (lf 893027)) (lf 3457359))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 112160790216780) (lf 12148056227) (lf 12148056227)) (node (lf 8486466154191170060422) (lf 1022405086678351898) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 7674728330355460833316) (lf 909387) (lf 909387))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 4228259855) (lf 9371927873127721943092) (lf 4228259855) (lf 4228259855)) (node (lf 14027448523) (lf 1022424880169648188) (lf 14027448523) (lf 14027448523)) (node (lf 132507057660081) (lf 7969849227131725791292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161240211) (lf 927843786880041018) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 131955086458956) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311374549144) (lf 6493974567954688507918) (lf 119311374549144) (lf 119311374549144)) (lf 66527500640313)) (node (node (lf 120409073901723) (lf 1080981567373705302) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 9298240003512342544486) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 1153030366324899862) (lf 1892579) (lf 1892579)) (lf 3244303))) (node (node (node (lf 1597575) (lf 3277149) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 16912728188) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 140752723378208) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 1153030367398641702) (lf 1663147) (lf 1663147))) (node (node (lf 1207006482650996740) (lf 1294471) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3959840803) (lf 112162400469046) (lf 3959840803) (lf 3959840803)) (node (lf 12396716465226540220432) (lf 1022438074846249028) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974931) (lf 1153030369009254462) (lf 974931) (lf 974931))) (node (node (lf 100615985504407) (lf 13690830853) (lf 100615985504407) (lf 100615985504407)) (node (lf 66524279136281) (lf 131955220676686) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567320846287716428) (lf 1153025967741452302) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 14020088513050675347516)) (node (node (lf 14832377997) (lf 1144039658604183652) (lf 14832377997) (lf 14832377997)) (node (lf 139650796011678) (lf 1022425976460066828) (lf 139650796011678) (lf 139650796011678)) (node (lf 8707908163813707907236) (lf 1153012774809681952) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244321))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 1144040759793533030) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 1022420480646676518) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 7674701315354766327856) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 139648581034110) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 1135007169977974838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 140752723869788) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 1153035867104346182) (lf 2056371) (lf 2056371))) (node (node (lf 3825475609) (lf 1080977169192976462) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 131956025983066) (lf 1531963) (lf 1531963)) (node (lf 1695903) (lf 6936768486617095995412) (lf 1695903) (lf 1695903)) (lf 141304358953151)) (node (node (lf 105014166282391) (lf 1144052852743716988) (lf 105014166282391) (lf 105014166282391)) (node (lf 4765294659) (lf 936826794463068174) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1153022670414479392) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522869))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906250917) (lf 8412634130898297126964) (lf 15906250917) (lf 15906250917)) (node (lf 130306155323589) (lf 1044959919931719728) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 8560136028093227171896) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 1144013270325116980) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 9371909862027747311674) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 7010609501709550452748) (lf 119311441649815) (lf 119311441649815)) (lf 8523817079)) (node (node (lf 50031738707979) (lf 16107217008) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 16912449656) (lf 8389107771) (lf 8389107771)) (node (lf 2105553) (lf 6789122477532624715798) (lf 2105553) (lf 2105553)) (lf 3547567)) (node (node (lf 158331889188880) (lf 100066162311222) (lf 158331889188880) (lf 158331889188880)) (node (lf 918844288368394372) (lf 1022431474555158548) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404873) (lf 7969930276531855818784) (lf 132506789404873) (lf 132506789404873)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 8412526037914533249156) (lf 981897979068366926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 1022407286104293408) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 1153049058962374692) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 125353386082309) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567661961254) (lf 9298185932829023305780) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912858267791) (lf 1130524465366270012) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419117745) (lf 1153029269363392572) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10182836929063844724740) (lf 981886982408585274) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 9298122895628379537484) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388745191374922) (lf 1153009475066789902) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 13872496543862660726840)) (node (node (lf 12684894363) (lf 1144031962157006934) (lf 12684894363) (lf 12684894363)) (node (lf 4228341815) (lf 1144046255204139120) (lf 4228341815) (lf 4228341815)) (node (lf 57731139018789) (lf 6789122479731647971354) (lf 57731139018789) (lf 57731139018789)) (lf 3227925))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 117658348355670) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 1022420480512458788) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 1153042462026727462) (lf 8389533805) (lf 8389533805))) (node (node (lf 1679501) (lf 117658348478550) (lf 1679501) (lf 1679501)) (node (lf 12148170915) (lf 125356540198966) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595533) (lf 1022435875957178438) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 8560280146579838173246) (lf 679987) (lf 679987))) (node (node (lf 7895918115861830975622) (lf 963882479503720524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 66524279119913) (lf 9298122896727891165262) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353243) (lf 8560262105793049591822) (lf 16980353243) (lf 16980353243)) (lf 9445872513900345131228)) (node (node (lf 14832607381) (lf 126452897874022) (lf 14832607381) (lf 14832607381)) (node (lf 4228325425) (lf 1044959917515800588) (lf 4228325425) (lf 4228325425)) (node (lf 57731273252903) (lf 7674638256163890004000) (lf 57731273252903) (lf 57731273252903)) (lf 3195173))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 139648580960376) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 936839988602601510) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 1153025970023153712) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 927840488345157684) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 927843785873408058) (lf 101716973740197) (lf 101716973740197)) (node (lf 981902380672499858) (lf 1152999579327774732) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056518695862450) (lf 1153040265822011472) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780631) (lf 1144027564110495822) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 126459138850916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114521807) (lf 6936804515414115024916) (lf 17114521807) (lf 17114521807)) (lf 17114718399)) (node (node (lf 87421577519247) (lf 918833290633904180) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624729795) (lf 1044959917650018318) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 8117414157129253093408) (lf 66527500755045) (lf 66527500755045)) (lf 3522871))) (node (node (node (lf 1646727) (lf 3375485) (lf 1646727) (lf 1646727)) (node (lf 12684927117) (lf 9298086853637220974644) (lf 12684927117) (lf 12684927117)) (node (lf 8707800064226900869260) (lf 140754334122032) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722499121) (lf 7969849224932702535736) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812111379) (lf 963870384875814966) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 1026922977675739194) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 1153030365653811212) (lf 118211661586583) (lf 118211661586583)) (lf 8523800679)) (node (node (lf 1270064576834265098) (lf 983047) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12685107381) (lf 1144031961552978006) (lf 12685107381) (lf 12685107381)) (node (lf 17248788697) (lf 6789194535126662774806) (lf 17248788697) (lf 17248788697)) (lf 3227913)) (node (node (lf 1335331) (lf 12483543098) (lf 1335331) (lf 1335331)) (node (lf 1026932878649892996) (lf 140752723279892) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992019110461640) (lf 1153042461624074272) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 113260301844558) (lf 6912663591) (lf 6912663591)) (node (lf 5436416069) (lf 1022420480244023328) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 1153018272770555942) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 98966650789940) (lf 13624270987) (lf 13624270987)) (node (lf 925745) (lf 9371981916323250487348) (lf 925745) (lf 925745)) (node (lf 113813078204559) (lf 1022424880303865918) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464107209818288) (lf 1153035866433257532) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147957909) (lf 102263642062906) (lf 12147957909) (lf 12147957909)) (node (lf 9076626847213796245654) (lf 8855464088253328293964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696388194831515674) (lf 1153012773601722382) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1007675)) (node (node (lf 14832328853) (lf 1135026961925505114) (lf 14832328853) (lf 14832328853)) (node (lf 105015911309471) (lf 1022399588180606988) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076773038304280612) (lf 7010591495007622332442) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162391))) (node (node (node (lf 106501) (lf 3359079) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 119857371611226) (lf 3825606697) (lf 3825606697)) (node (lf 8560262142083443769540) (lf 1022431475628900388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 7674674293757002055728) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600770206283894702214) (lf 119857371734106) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282388627) (lf 139650191573046) (lf 12282388627) (lf 12282388627)) (node (lf 16174948557) (lf 1022435876628267088) (lf 16174948557) (lf 16174948557)) (node (lf 2007267) (lf 8560181070686570725444) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 1135019265344110668) (lf 1253401) (lf 1253401)) (node (lf 101717107974313) (lf 119861129461846) (lf 101717107974313) (lf 101717107974313)) (node (lf 1794263) (lf 6493929535256949604372) (lf 1794263) (lf 1794263)) (lf 9335178535360133824700)) (node (node (lf 990895282853200020) (lf 1144040758250029158) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4094107681) (lf 1022405085873045518) (lf 4094107681) (lf 4094107681)) (node (lf 131407277777095) (lf 1153018272367902752) (lf 131407277777095) (lf 131407277777095)) (lf 3162407))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 1532075) (lf 100067638165556) (lf 1532075) (lf 1532075)) (node (lf 44535388921869) (lf 1022418282294476848) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 8560262124484747264048) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 12080701492) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 125356808634426) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788998) (lf 1153009474932572172) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131061) (lf 1153049062452035672) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393365) (lf 14630469639) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 139653278580836) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144034166482518174) (lf 7969840197942238478356) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 17249067249)) (node (node (lf 10671579279) (lf 981883685417205812) (lf 10671579279) (lf 10671579279)) (node (lf 1613893) (lf 1022405086275698708) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 7674701306558673305632) (lf 66528037642341) (lf 66528037642341)) (lf 3391803))) (node (node (node (lf 1646725) (lf 3473789) (lf 1646725) (lf 1646725)) (node (lf 1062952877965000844) (lf 126455917625396) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1695823) (lf 936849884207251512) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 1153029269094957112) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 1026920779659116598) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 9372080998813587701818) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1153002877996924942) (lf 135804116066455) (lf 135804116066455)) (lf 7986798647)) (node (node (lf 14698143899) (lf 17046683653) (lf 14698143899) (lf 14698143899)) (node (lf 16980091067) (lf 1144034160576233562) (lf 16980091067) (lf 16980091067)) (node (lf 17248755921) (lf 7305739397988488773654) (lf 17248755921) (lf 17248755921)) (lf 3178765)) (node (node (lf 11476983971) (lf 1135009371282964538) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1022413882503069718) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110232232) (lf 1153012775078117412) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 1035920284480454790) (lf 15302115428) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 1022431475360464928) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1153022670817132582) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 113260301951054) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7527109351664846848054) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 140754334236734) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 1153042463503122492) (lf 958563) (lf 958563))) (node (node (lf 10256777027746147745798) (lf 1135009369739460666) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825655861) (lf 1144026463994839116) (lf 3825655861) (lf 3825655861)) (node (lf 9224362949183415074970) (lf 7674674275065304383502) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2056379)) (node (node (lf 10805747853) (lf 125353252028516) (lf 10805747853) (lf 10805747853)) (node (lf 105015844192414) (lf 1022413881831981068) (lf 105015844192414) (lf 105015844192414)) (node (lf 134705812644005) (lf 1153030366593335322) (lf 134705812644005) (lf 134705812644005)) (lf 3326231))) (node (node (node (lf 1155205) (lf 3539303) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 125354929750116) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 1044959919126413348) (lf 6107553867) (lf 6107553867)) (node (lf 1974509) (lf 1153022671488221232) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 10604306552) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 9371927874227233570870) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855378520966094717072) (lf 1022438076188426328) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023651) (lf 1153035866970128452) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 13825531982) (lf 5972893719) (lf 5972893719)) (node (lf 101717040857240) (lf 14362280022) (lf 101717040857240) (lf 101717040857240)) (node (lf 1761487) (lf 7674566191972782178324) (lf 1761487) (lf 1761487)) (lf 1720444884832141374)) (node (node (lf 88521357615255) (lf 138547525812344) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441185969646010400) (lf 1022418280012775438) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 135805189808295) (lf 7674674284960909033504) (lf 135805189808295) (lf 135805189808295)) (lf 3408175))) (node (node (node (lf 335889) (lf 3539315) (lf 335889) (lf 335889)) (node (lf 11879669925) (lf 8043618184630142189620) (lf 11879669925) (lf 11879669925)) (node (lf 51132458639373) (lf 1022425978875985968) (lf 51132458639373) (lf 51132458639373)) (node (lf 909391) (lf 7010609525898806263864) (lf 909391) (lf 909391))) (node (node (lf 11879456909) (lf 1080962875676033076) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 138550948364346) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384967) (lf 1153018271025725452) (lf 14564384967) (lf 14564384967)) (lf 16980549813)) (node (node (lf 14564139161) (lf 15301927012) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 139653412798566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810593) (lf 1153025968144105492) (lf 1810593) (lf 1810593)) (lf 3187075)) (node (node (lf 12819095703) (lf 837769596852715574) (lf 12819095703) (lf 12819095703)) (node (lf 11953940559313576148996) (lf 1022420479438716948) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642281) (lf 7674737335355692335136) (lf 66528037642281) (lf 66528037642281)) (lf 3309885))) (node (node (node (lf 1384601) (lf 3383707) (lf 1384601) (lf 1384601)) (node (lf 3288686607) (lf 139650057355316) (lf 3288686607) (lf 3288686607)) (node (lf 12322920481182758551622) (lf 1044959920468590648) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192074449) (lf 1153040264211398712) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403111059) (lf 1135007170581987382) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 117661435084876) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601495359512) (lf 8559964868217642598414) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17114783927)) (node (node (lf 14698111115) (lf 981902375571374166) (lf 14698111115) (lf 14698111115)) (node (lf 2072765) (lf 9371981942711529554020) (lf 2072765) (lf 2072765)) (node (lf 1153042465383121056) (lf 1153022669743390742) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3293453)) (node (node (lf 10773132748219717271556) (lf 981896879556739148) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023044291) (lf 1022431474689376278) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007725) (lf 1153024869706203172) (lf 1007725) (lf 1007725)) (lf 3178833))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 90119) (lf 90119)) (node (lf 15369281699) (lf 1135019266887614540) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489772093574) (lf 1022420479841370138) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 1153030367264423972) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 2886000655) (lf 8486529193584326639668) (lf 2886000655) (lf 2886000655)) (node (lf 114912858300559) (lf 1022425979681292348) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419314385) (lf 8117423179721670639676) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7748434236364146507923) (lf 12483338298) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 13691191372) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 6789122473134578204686) (lf 1794139) (lf 1794139)) (lf 13872496543863466164312)) (node (node (lf 8043618172539877081226) (lf 117656804851798) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516151) (lf 1135033558257041510) (lf 516151) (lf 516151)) (node (lf 1859779) (lf 1153035863883120662) (lf 1859779) (lf 1859779)) (lf 3260687))) (node (node (node (lf 1204363) (lf 3342685) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 17046945918) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 1022408385884373028) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 7969930279830390702118) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155211) (lf 117658348077061) (lf 1155211) (lf 1155211)) (node (lf 3959840787) (lf 113261912113206) (lf 3959840787) (lf 3959840787)) (node (lf 12396716465226540187664) (lf 1044959921273897028) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974899) (lf 1153035866567475262) (lf 974899) (lf 974899))) (node (node (lf 100615985488019) (lf 13691297868) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639465) (lf 13825409102) (lf 3825639465) (lf 3825639465)) (node (lf 191323345494092) (lf 1153029266276384782) (lf 191323345494092) (lf 191323345494092)) (lf 14020088513050675216444)) (node (node (lf 14832607393) (lf 1144039658738401380) (lf 14832607393) (lf 14832607393)) (node (lf 4228358201) (lf 1022431474018287628) (lf 4228358201) (lf 4228358201)) (node (lf 9003056068993060733092) (lf 6789194540624220913696) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277089))) (node (node (node (lf 122887) (lf 3457387) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 1135039058096914544) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 1022421580158320678) (lf 13893198019) (lf 13893198019)) (node (lf 2072813) (lf 7969849220534656024624) (lf 2072813) (lf 2072813))) (node (node (lf 2214731789) (lf 819754097153851444) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 112162668904506) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 140753059471464) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1153042464174211142) (lf 1859795) (lf 1859795))) (node (node (lf 5972959257) (lf 1080977169327194190) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399003) (lf 14630715482) (lf 34638710399003) (lf 34638710399003)) (node (lf 2089119) (lf 7010555462912068419604) (lf 2089119) (lf 2089119)) (lf 141304358887615)) (node (node (lf 10805829783) (lf 1144052852877934716) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 1022431474152505358) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 7010609512704666730528) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408183))) (node (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 12685025421) (lf 113261777895476) (lf 12685025421) (lf 12685025421)) (node (lf 114912724033677) (lf 140749300326448) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 1153024871048380472) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252850316) (lf 1144013270459334708) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424645268) (lf 981886981401952314) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1153024868095590412) (lf 135804250415255) (lf 135804250415255)) (lf 8121147495)) (node (node (lf 1270046982567772170) (lf 16107233392) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 68723570860085) (lf 17046683768) (lf 68723570860085) (lf 68723570860085)) (node (lf 1712289) (lf 7969714098252183502870) (lf 1712289) (lf 1712289)) (lf 3383707)) (node (node (lf 1319071) (lf 1135007172259708982) (lf 1319071) (lf 1319071)) (node (lf 8412634141899923931268) (lf 1022435872601735188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404841) (lf 1153035864554209312) (lf 132506789404841) (lf 132506789404841)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3178841) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1026933975342153806) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1022408385615937568) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 6789194543922755797030) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 8926461959) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567661961230) (lf 8855473082258443518004) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 14027448463) (lf 1044959920737026108) (lf 14027448463) (lf 14027448463)) (node (lf 9445818464107210014928) (lf 8117459208518689669180) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1243022086067363844) (lf 1026922978548154426) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 7010591510958326464662) (lf 8412697194487219961932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388745191374874) (lf 7674584203072756809742) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1024123)) (node (node (lf 14832378011) (lf 1035947770123173978) (lf 14832378011) (lf 14832378011)) (node (lf 69823216705591) (lf 1144052852273938552) (lf 69823216705591) (lf 69823216705591)) (node (lf 64328745918533) (lf 6789194537325686030362) (lf 64328745918533) (lf 64328745918533)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 1135024764445753430) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 1022424878559035428) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 1153049059096592422) (lf 7584194637) (lf 7584194637))) (node (node (lf 5301739535) (lf 119857371365381) (lf 5301739535) (lf 5301739535)) (node (lf 12148170899) (lf 131953610063926) (lf 12148170899) (lf 12148170899)) (node (lf 16174948559) (lf 1022438074980466758) (lf 16174948559) (lf 16174948559)) (node (lf 111830139851395718072385586) (lf 1153042463637340222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7896026202252887867526) (lf 1026932874152804428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639529) (lf 981897976518230094) (lf 8120639529) (lf 8120639529)) (node (lf 1810637) (lf 1153040261392826382) (lf 1810637) (lf 1810637)) (lf 9445872513900345131196)) (node (node (lf 14832607373) (lf 1135033558861054054) (lf 14832607373) (lf 14832607373)) (node (lf 4228325409) (lf 140752723214348) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563847118798918) (lf 7969786161343779700768) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227941))) (node (node (node (lf 1171591) (lf 3408241) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 1144052854421438588) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 1022438072832983078) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 1153029268558086192) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 12080021509) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 9298086856935755857978) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 7674512144379207122956) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1153042464845299792) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 14362386518) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 131956697071716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14430101663) (lf 7010591491709087449108) (lf 14430101663) (lf 14430101663)) (lf 9445881521099734106302)) (node (node (lf 105014032031895) (lf 927840489888661556) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161600707) (lf 140752723230734) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 8560136014899087638560) (lf 66528037642343) (lf 66528037642343)) (lf 3227961))) (node (node (node (lf 1187973) (lf 3391869) (lf 1187973) (lf 1187973)) (node (lf 846773498378748044) (lf 117659824472116) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707854109071898132620) (lf 1022420481854636088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 8117423177522647384120) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570207763) (lf 981884780365135877) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 9371972912422530613306) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 1153035863212032012) (lf 16577650887) (lf 16577650887)) (lf 8523800663)) (node (node (lf 10671579283) (lf 1106040) (lf 10671579283) (lf 10671579283)) (node (lf 12685107381) (lf 9298185953719744233562) (lf 12685107381) (lf 12685107381)) (node (lf 14832836769) (lf 7969786155846221561878) (lf 14832836769) (lf 14832836769)) (lf 3260681)) (node (node (lf 2617548835) (lf 963872585442574394) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1022401787874983958) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 1153049058693939232) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1135020366399242318) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 1022421579755667488) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 7231952430489609371686) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 98966650806324) (lf 11476885643) (lf 11476885643)) (node (lf 16174686377) (lf 1080962874669400116) (lf 16174686377) (lf 16174686377)) (node (lf 13893165199) (lf 936853182742134846) (lf 13893165199) (lf 13893165199)) (node (lf 9445818464106941382832) (lf 8117540273311982485564) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 810731505810817156) (lf 1135009369000722437) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 1026932873280389196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853203) (lf 7674638246268285353998) (lf 14832853203) (lf 14832853203)) (lf 2072827)) (node (node (lf 12684845197) (lf 1144034161180262490) (lf 12684845197) (lf 12684845197)) (node (lf 140200551866551) (lf 1022401787203895308) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076771388835266596) (lf 1153022670011826202) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211543))) (node (node (node (lf 172037) (lf 3408231) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 1135026963469008986) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 936838890701586468) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 7969822198936891752496) (lf 16175177957) (lf 16175177957))) (node (node (lf 927820697673220230) (lf 125354929856612) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824099) (lf 8486466144289054965814) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 1022438075651555408) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 1153030369411907652) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 1144026464598868044) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974297) (lf 125358687682646) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794255) (lf 6493974571253223391252) (lf 1794255) (lf 1794255)) (lf 2089087)) (node (node (lf 990895282853200012) (lf 1135039056419192944) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4094042145) (lf 1022407284896333838) (lf 4094042145) (lf 4094042145)) (node (lf 131407277777063) (lf 6936804522011184791584) (lf 131407277777063) (lf 131407277777063)) (lf 3211559))) (node (node (node (lf 139271) (lf 3359091) (lf 139271) (lf 139271)) (node (lf 1400971) (lf 7896026217641687826484) (lf 1400971) (lf 1400971)) (node (lf 51132727140421) (lf 1022420481317765168) (lf 51132727140421) (lf 51132727140421)) (node (lf 909415) (lf 1153040263674527792) (lf 909415) (lf 909415))) (node (node (lf 11879456911) (lf 963869285364187188) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 126456320278586) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 7674584201973245181964) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 1153049062720471132) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563877013) (lf 14630838362) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 131956831289446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810649) (lf 8117414150532183326740) (lf 1810649) (lf 1810649)) (lf 17249050865)) (node (node (lf 12819095707) (lf 1035926880945750068) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 1022407285298987028) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454227529) (lf 7969849211738563002400) (lf 62129454227529) (lf 62129454227529)) (lf 3440955))) (node (node (node (lf 1253521) (lf 3506557) (lf 1253521) (lf 1253521)) (node (lf 1062952877562298508) (lf 131953475846196) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 44535523139599) (lf 1022431476971077688) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488242360368) (lf 1153030368606601272) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403094675) (lf 1035927978913873974) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 113263388508236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 6124994650483552600078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986667575)) (node (node (lf 12550627475) (lf 17046741118) (lf 12550627475) (lf 12550627475)) (node (lf 1548469) (lf 9372081016405773746266) (lf 1548469) (lf 1548469)) (node (lf 14564335777) (lf 7674674279463350894614) (lf 14564335777) (lf 14564335777)) (lf 3195149)) (node (node (lf 12013854883) (lf 1144016570537721914) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1022420479572934678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992018976014504) (lf 7674638258362913259556) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 15436333158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047159881) (lf 1022435873407041568) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 1153024869840420902) (lf 1859787) (lf 1859787))) (node (node (lf 1206973497100812292) (lf 113260301967438) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3691421747) (lf 102266795671606) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540220488) (lf 1022425980218163268) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 958547) (lf 1153049060572987452) (lf 958547) (lf 958547))) (node (node (lf 84023517546404981246148614) (lf 1144016568860000314) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136309) (lf 117661569302606) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 8117396132835138928654) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 12684894357) (lf 125353386246244) (lf 12684894357) (lf 12684894357)) (node (lf 139650796044470) (lf 1022418279878557708) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108474179749) (lf 1153035864151556122) (lf 128108474179749) (lf 128108474179749)) (lf 3162395))) (node (node (node (lf 1220741) (lf 3228009) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 1080990365010231398) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 140752723410980) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 8117414165925346115632) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 138549069389948) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 8855464076158700388406) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 1044959922616074328) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 8560262135479863541828) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 981897977524863054) (lf 2214797333) (lf 2214797333)) (node (lf 833265998702641304) (lf 138552827412566) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2089175) (lf 7969714097152671875092) (lf 2089175) (lf 2089175)) (lf 1720444884832075838)) (node (node (lf 88521357615247) (lf 139646433427461) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441185969645944864) (lf 1022420479036063758) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9076870068535266394310) (lf 7969822190140798730272) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457327))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 11879669901) (lf 9371783757939645825076) (lf 11879669901) (lf 11879669901)) (node (lf 100344827939109294114947140) (lf 1022431476434206768) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 7674692312553558081592) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 98964972961844) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 139650460008506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577667287) (lf 6936804511016068513804) (lf 16577667287) (lf 16577667287)) (lf 16443547829)) (node (node (lf 7969822190145161576596) (lf 15436128358) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 16107110512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777873) (lf 7674728321559367811092) (lf 1777873) (lf 1777873)) (lf 3195139)) (node (node (lf 12819095695) (lf 918834390145531958) (lf 12819095695) (lf 12819095695)) (node (lf 11953940561512800755716) (lf 1022424877485293588) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807751456828358694338600) (lf 7969885240535582031904) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3350935))) (node (node (node (lf 1646745) (lf 3408255) (lf 1646745) (lf 1646745)) (node (lf 4228259879) (lf 8043744285419708792884) (lf 4228259879) (lf 4228259879)) (node (lf 100949364581849158054887438) (lf 140749837197368) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507191877809) (lf 1153042463234687032) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 1135007170716205110) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 119860458373196) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248486395928) (lf 1153003977508569102) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 16577781975)) (node (node (lf 14698373275) (lf 1026938371845161046) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 9298240002412830916708) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 8117414151631694954518) (lf 827491) (lf 827491)) (lf 3326221)) (node (node (lf 10773348921001831055364) (lf 1026932875830526028) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 1022435872735952918) (lf 127008023109831) (lf 127008023109831)) (node (lf 893003) (lf 7674701308757696561188) (lf 893003) (lf 893003)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p26770 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd4801500184a20e448005003842a16c2800c65b0fa71c3c3e94fff8dae18c4392c70f0e493ff66fe8d590582399a76dc03d008612d42394df19db60ef241ec79f02cd1f361c3829f063a15fc32b86f5042a37c417a85c90f9a16c43f3883c9ff7094479c47278e1e1c9a774c2511dd13cce1cb8fe28a1f130428747d38e4a3ccc3e947fb90aa1fea7fcc8790eca0eea7b7c70f1ede1c92711ce230b5a3ada7fbcf3f1fe53f9601e80411fc93fd6155836f05c93fce14f831d05e93fc630e86949fdf1efc3ec4fed873622fa7f5c22718a13f267e480649fd301947e480a49fcf198c257868e9fcb09547ee4fe38cc21d3a70bc03d00821a4430e82729be301040218df11c36163470b4fe18cbe1702740ce811bf6163473a48399dee1f823fcc83910ce1fe27efc2b106213f761b8827690672154419475d808e1d727edc6530b5d1db642f876d00c93f6640281e50fbe1ea27d5c4a71f5601927d8c0651f6207f27ebc6d70c6215fc17182e103f60d842ca87251fab20c443388729fa7053c0414fd1901e1e5643487949f9f20ec40e4fcd82b23eda178c2f110b321c442c86ae8edf1dbc0324fbf83ca3efc3cc478b90d61e2a7e5c41709fd3f267dd876a9f8f03ac08e477782a204aa0b5c16b0eed3f1625d80829f870bdc44087c990ce1f2242dc86710b61aba409c85f10251e0643487809f83204c7dfc85f0f493d0637984d51e8216ba7dec7ff1f7721ac3bb4fb982b63ede07080829f6b0d8c10588e29f67038c0414fb18f5a1daa3b7c76f0216212c3c74faf89fe3cae0328f2b10293eae7d5876c9f5b204c7d5c85f10013ea614c80828f5f217c3d74fa78e321c741d14fa59db60eea7d1c15d01053e860b98ee186e23b827cfc2b9056e3d8a7cec7190df219943a7480990ce20227cdc0e501051f6e3f387da9e7f1f2c41dc855107521ee3068f3f0fb11f4e43d87d30e771c4439d86a706913e6640084a69f2f21b47cac87d10f61ce27c9cef710d93ce638a83811e7116ce2c085b29f231bb432987389f1f187c363851c9f1b0fd42d74f8b84920d0a7c4c4ad09313e1e2168082889f1c7412d835d09960adc15c844e8f3f21a43cf44c99e56019212dc71d0c4a096412d84c88f9f217c3e74f598cb63d627c2c5b90be53e0e31d868e90df193439c4847908e18323b0c76110dd3e0624e86749eff18f425a846e9e9f1c4c21d86351e9d3df638f87589ee705cc7b94f798c923de27bdc25506e23de60568274903321f440c473f8e221cfa7bbc6590e7d3dd607e81329e7b1c741588f3c9ee71c74158839506b11eee79987ba9ee3196c225c7110de20e4c39d44478896111c0194f6f9e8e3db638886ed0ca61cea421c2410476168a3b3c767108618327b5c60d10da21f44214f1d8c7a3c7410e481f8b0a162410e47638ec6207a7b4c6350a421c447b387230fcb21b43b3881910f61f927b3c43d0cb21c4434d869f0e723bcc2864f6590e2206a227c44f089a00ca7b1c445088200ca779cef310353d8604c83d1020a00ca7afc3730c8e09c27aecf4511013d6e2c3858900653d66388838b0e7d3d5e37787388fef21543fb4f558ce63d4e4378871109d1d763ae878101613d4676c884c9e9f21fc3b0881b10f61d9c43685210e461a7c2864f4d8c9a3d2e388873a9e93160c3218f1a9e8f3ccc43d4f4590ce20e27a1c25105190cf619e860c8b670fd42d94f41907621544054f3181ba0a6a3a0c7411e620a3279fc855108d3cf61ca83569e7702b413b4f3985460d2239cc7110e713cde0ae83429e6b2064799c87d10d91efe42a87be9e631efc42a88829e5f02ec05c802700ee04b2796c0f5022d086e029821a9e57212c3b74f29856a1b3408083128b6f014c2db821c85cf010411d81f104190b7616e86b905cd3c9e029823d043505b63c5816b90d61e8a07dc16d001a05aa07cc0fb01f21b326f2c2ab06ad377e154831289bf15a42b3869489b3136426f86cc9bbb37746ef840f1bc93776208841b1bb93c9601f815501053c8e2dc84271e2516ee2c285bb0c4d3c8602a83cd087e100278fc05304a6087278ec23d047609c2249c493079a10022f7c5ef1e3a101c2028489078e11a278ec421084611a22f7c4930bdd3c6e38e82550c4d3c66007800107b13c4e0298f129e2f014c11f80828a37146c3134f158886189a789c21f00621012788c055084e020a787cdef0cde379a786c189031a0b92785c19d03460b92784c689068201fc2fa4f0788621a1c2fa47ad90d61eb2782c23b00a607c410f4f0380a608f411047f190d21fc2780c4b101053bfe38b863f0db61cba77ec43101053bee2fd872b1df321b43b387d310ae0d2430486ae8bf717ec30086af0692216c43387d69def21f43e94ef58e220a8c378834f1dd61cea779c76110fd3bc638883910cb6094439f8eeb069916862c185a08fcb1c4432c843d0e721a9428647658eca1f92777c7290c020d22776c7110e7a1cfc34d85f90e493b9e1a586a11dcd3bae43f87d590e21f52774c2a106913b9e1a686010e493b9621685f49dc71c4440c881b0ece1d84436887f0e4617e439c4ee184aa0d6a422c2b107490cf6438884486770cf403e833a9dbf1b4431a87249dbb1b54195870a9db71f8476cc87d10f5132e28e86cb06b9132628e84c9099600ca2f7c3cd081117b62f680810bdd) (q (ReplayFast.packedGroup 6 0x18d439450ad81fa04b2855c25506e20d5a854c88510ee1cfc39e85f90d361c8a853c6fd072e1d3a434c36510d1429615886cca1471b9484347418cb61d02850c1fb0b290ffe33386ff07fe16fa84fc4330bed0d3e305834ea13b0d9c429509b8cb61cfa84cc6dd0e5d425e159821ca12b031c0525083872e0ac437e90830e9d424e10582e4a1230dbc6f2507786de41da847c24305354236190870aa117111c31350898c6a421a80ec6df2039421e3918f470e79421637f86cca10718741af819b06ad420604680328e5718d4395507f829604aa83ec20b0b4541ee37f85c0a0f31bd410a90031e7f3cfc17a507785560d6283ac65d0ecd41ce36c8726a0e31b445af47718ee221b23c2c76d0f0941be3128274844308fc11045119e6a1442836c159068141ae15582e0a0d30dc481150678f161da2832c20b0c8616a2831c17f089d41862218f96a0bf05fc82d505d8c8e0df439a505b888614ac28e505985561b3282bc763110a1cf282ac6e50da23b8a829c87f0ec21c8a828c6310dae1c8a827c2551bc93e5e32480ad08dd3b8e771850d0bfe18147cb8722a09b3b6428686050e71412e2e483ef0b7d411e73b84d31af9210e2df85c50c1e210c823821aa0933d1c392504783e2168a822c3c70801410e3928f930695410633286f9084a10cc2df503f8cca1be42e385bf048217da81ec1eb0af940ee298872ca073379c6f184791a1940de120821aa06b3d94286503387b21fbc0324deb8c7e1b6c396482b905621826b4cdeb1bc6134c6b4503190b221fa817c31b05bd40b604880b2a0571d844315029829e04aa813c24d0be1409636985cd0e11408e12a835ca0430dbc1ae501f812202ea80ec20b05bd1cae79a872aa03714bc2be5019847208ac42b50138a5611a2803c11f0f2a1d7a7f4c09101693f6e31a87229faf1b447e6c6350a423ed479a87229f8f036405c4fb5898214847d5c43b0a193e3612585f09e8310f42864f3b84a20d3a799c4d31b153cbe12585f49e3b202426a4f0981ae02e277dc3c708093bd60268faa9ddf00d47f44ee98e1e3f5a3a0c7110e813b9e3878efa90fb1c3c7774871809e404a435c5811e8117f60298f1c8bf717f42fd48698e1e3b9a433c6f31f1921961b28fb48bdf01542f7485f84923c22265c71d099521761c78ef490af160480348558e323cca429c7151dd1212e0248fc6909316047ed484784923f32287c7110a1d20fe0288f2e906b192479d434d8e2a0d322c9c57f0b2516be2c085ae83ff00e40ff4201807208020fec03903f90f6e01d83da87b300ec1ec43dd80760f72051c0350145027e01a809e814300d405040a5806a029208fc049023d0476024811c82430124090411b8092046a086c037021902c602380b0842f012c10b410f806e043a1efc03b07bd042e01b810a87f301341fc43f7809a0fda39ec7110e7916c62c085b0905f21c4417477190fa1dc2415c87d10691fb642587ec8f63212c3d8477b90961dea3c3c84b0f0d200e42588028fe7212c3f947eb90be20fa3f3c85f0fd51e6642f87988f1b217c3c647c58fce1f12406c82b1019210642a884690632154429482990ce21923e1c8670f85209e43388308fbf1f7c41347ef8fbe1fba40bc7df102d20163ef88048feb1f7c3fa4823905221023eec8290fb91ee641487b88f6720a43d9401590d600523f4c86b10451ed643587e88eb721a43ad477390d21ed2357c85d0d5d1dc642b86ae8c1b212430640658ee601923b5c77100c91da63b580648ebf1da403240158ebe00522cbc1fb0b2d206e43f8871103614527bbc7111eed0d2638a8348869f1c541a7434b8e2a0d2a391c70f0e451cae387872a8e531c3c3944edf8e1e3b7a288c7130a21145638985148a1b1c4c28645138e26144a2cac57f0b29165e2bf859687a7161c1e9477780a21dda7f1c7191fc53f862c28fe09ef719247bd4edb8c763b6a770c71d1dc13e8638e8fa08b6f08f42db423b8476086a421c58310853cb601f8f2c9ebf09547af4f7580a23dd280bc6591ead379638e8de4892701542494f2384823c8a783c24d1e0d0876029821c843f014c10f422380a6088a202c0550809102602a840888070154201440180aa1002203c055080d1d3e38c874e8443014c110435f8e3a0d7a28ec71b0a391cc638b873083f316240fc40b7809e02da05dc04f0175171e2c285c6825b0144096412f80a204ba099c051026504c602881308173013c05c40b3809e02ca05ac04f0169045e01f81168257014409545a38b06168a2d3c5830b4d17162c285c48b8716142e145c18b0a17022dfc5850b7d0836020820c87cf010c1f343e580860f921f5c04307d50fa602183e887db010c1f643578e3a0d5a1acc71d06b10d6e38e835a86bb1c741ae45a58b0616922d4c5830b511cd638b87348e671c5c399472f8e2e1cba396c7170e593b0e3878ec29ba701046e94f8f8e363e3a40fc053103d1d6e3ad80149f5703447d5501588ea129a7d5c40f1f55404e059809320230254313500f880a161c1e786cc898f1b34083900c898b13142638032a01b188430f809b1eb5402e18881dd062940266e88e670772390a1e8c3d108a2009c26650078ca616c2761c7130e222dda711ce231d850f4e212842b07a5374e0358023041934266e98d0908f23752802c05100a60c62801c5810cae) (ReplayFast.packedGroup 6 0x2ce62c185851672173459b519b8d7a1b1c2c2858709ee12242015199998e33043828c80a32f10cc2f94a65865629928cac5830b12091c10650e3891e442283ec2990d29400e2c1858707d13fde37a8387200608547fb4fb785de2fc27c2c5cb16b90d2e43f87d506953cae63e83b918c93c8e122820c9e27309464083b918d12f4611e821c92b711e477a488f86fa05f636d873482f305f40bc80328b7b19343728f4a89db1b7c83e40ff809203fc67f42d79e5613ea0fbc6430b4103fe0258d15009a34a407f82d70606348444781f71a5e16f421384ec8b7b1b7c0258d15009a34a42de84ec911f0134694888f03ee34ba447cf2d19ea012c68a82d70606348407f804b1a2a234c1608d1105ce1674276c4ed1a651d7e3c9881709f516f61208f848b4f0f1c1f442d7809a34a427882d687f71fb440a42d7809634540268d291e4634cc1fd8d2f05ae01fc040896d0e0a0d0469042d787f634bc0268d29009634547918d3305ae04bc0a785a685af03fc01785bd0dbe0fa4693896d12b61c142c68d2105ae34422dec04b1a2a1d7c2d3cd2109db1c144b643fb809a34a4184c151026503fe0268d2901fe07de0a884e50267109428240ff826634340a68d2f009634540268d2900a22f445e7830901fe16e42de8d33229604bc09583fb038a34942d3906d1a420eb43828d19111e3eda07fc04b1a2a01346948bd1179e07dc017802d01fe087c2768081080907de0a6804b1a2a01346948bd1179e04bc09584ed038a07dc692821f0b4f08f411f8d19075a3482184c1331a1a05340258d15009a34a45e88bcf06160c3418483031e5213b40e3812c89eb198c14d4133809634540268d2917a22f3c78984ed0b4e16f48a586cd079e1334099830b060634941d78d20826701346948bcf1e262f440258d150b7a452c276853b026513b627684f50d993c4e0258d151e260c240fb919521c634828cac3b91e4e3462789c23d047e34641dc8d209df71e8c3c5810c8b4f012c68a804d1a522f445e78efb1a4e3c4c7828f231a22169c699858d12b53c4e789830b061a0c241818f290d9a04b41e7911d8a8a1022789c07f00fa101478983cf061a44728c9c23f043d3cb60a58f2ca32308f412585c4a31f0adc12c8356a06f171c81b85bea31b19041f085a8a317192413b515b8da6456a8c4c0d52059461e342867f0c4d461626085149f2b1bc47a548619f2a2182817c6310b9a40ba395cfb50a421caa34cd0490e711a5e34c860f0d2d460e31d84b50d1d219e2c08866a30305340964f359e6a144a8bfc02d043536b66d68dd5075a36f28bec5810b9e1c244158866a2f71d84392444f8a32113a8bcc5d50e0d429638e90a4a2ef22044148706a2eb1c1c41585aea2e73d2c3038348a2e31c248b7c82910a145b61588356a2d7178c32f868ea2d3434c7a55167885a0fb28b2c3f5202e220c8b1c7fb08f921ae1fa886a907320e41dd51618e321bf48afc2a90d99453e32686e50baa453c7a5502f9106220441988290b2a1c240fd902ea2bb1b0416f5155a2aa220a417c82f109d43e687c8880a2b717542c95159905e218a850c8332141455e157811305c145564188672a2a71b641b387248b2f0f542cb51518b5a3b5a83ec64320f9453e7a88670a29b04b41cd812ea247448c1f2514b820203fc3665149838602ca8a3c0eb021911ce239861308d545160678fd90941450e15b825906b9450620683c5021644bc1ec475f829e08fc181833e8b3300d4065875e88cb166423283e6a27f031c01a804901d61dba89ec6150c4a11ba89dc2d5022d1fd62b6856b0d291e763fa879ca2730f141ec4aa387160e0c1c38aa2a26f0f643f7c7ef0efd44d604090d4a16b01f485a50618a564182899c427080d44c6307861b08dd44be3f78792a25b104c3b6512b81020a6a894c62d0db20da439251278c8e0c5e36e8734861f0c5c360830ea24b0094041512389561002081c1030d994486075810a83e707cc10647918b3a0832030c06100be018c0fe87b30f221df4006c10d001a027a88fc30705fa1b3288ec3090d99446e3d9877ca23342e408551178b3e0fa288ac0ed0215024e04980b6a22712242788400a2231e5c3c5810aa21f0034050510d81d6042c3c487951095442e10b87730f551e0e7dd8782a18b0434862811ca213023406980b48e773b6477b873aa20f1b2435e8314a20b1a8c35591039e9644067758348a187090c1064f87888e430a162c29f063a0b12032c0431f0d004e26480650f361fd408f801307ed43fe2cf83eca1fb10fc87dc52f1f2d43e64148708a1ef13045a450f58bf23d2a879cfd50b2543c63538348a1df03c408d50ed818603046d650eb82aa0b4c1a14d05811602c2252c0cf018a341224fc49f00be1292874c65b04a21f4a873c15505c9208e18081308bc31dac41185e0a1cb13045a550e3829e0d02870c0770165437e5b386d514f943763768f6d1eba212286dc107006543662978468a1af094414750d580fe0d0277dc4211df5434e4148880a1a307bc0fe435b84aa0d6a867c6b906b943360a68130a197035405c50c98cce08642e350c7821a43163c58796a187199c31350c185620c4a85fc233099142f63688726a1770d641ad86c10c3a1d3a85cc77b0f1d42de1508363069542d603b829aa1671b9439e50b1819612a47de80a0a15f))) (q (q (ReplayFast.packedGroup 6 0x91c94f446588621192245c42709154a361bd928c8f23091c3c852278296489a90ec42d2439434611390d0a2b718ac8ad488f8c7e223a8f1c61123c547d60ea91f4a277055489d48678caa219a8b5c63722d5444e2119112a1931c0486450ed818a43b2252c0d10949208e0a78822a0331bb480c48578dda215a425c13710952126376884890ab1bf442a40ff808e03fa2d3c4210b4d46de06991b6a0cb1b7c83250458842411211dc1f1047540de37c9036a57b0d8c14a92b69ff30da414a8ff922514aee1cb916ca0a7414c7ca4f9f9ec63e7c0bb835ca5730c8438452b7870620e490952b58fb621e439352b39dee0d228c6c6df041620d48c6825704a600cc157811305c942661bc9098a56348ec2df52af8bf2180488152ad8e02171a7d1c2491f454aae273812ea553450c10d52a7885e1412924c4230912101a009c42d2491001637f85c4800701342698013000a000c3cd811ea023076c7e347ef810201fc10d802d025d07fe0f781fe8127035c05b809320210176031805d014a1fbc1ed52a58b72100a951c0d9091e4a860ea8fe8a1ff10b487f529f8b3e0832892c4b5097644941f2529d81da050c085529b847205243b652998c7a1a4a92cc14924b1002e01d87e70eda002c1ec529781ae40b294ac001000605a281fd03f0bd94a4e01283e4a523036405b4efd84963bf22dac099012e189a245c5b50916100a22fc6350876148422f4fb3829a3eca1fdc3fb07b11bee37d8fe2a0b31c7482c528f86d20cac7ff902b20494a362998316a51741a478d928982f605dc7ad487181ae21c2943cf530ce94a1614a8672a507108c20152818ca20a3a93fc39520ed05f631f817ca4fb42ac32386b90e6949ee443873ea4f3081c0fc446b88d611bc32085a6a4ef03547f452758c76092c345806508d149ce368869890bb094442e500581d64012890c137224149c6278812ca4df053c180812aa4db3eec91a4b378b1a2cda935c401243e1012081c105020549a622d9267810e02fc050526580761054264526388ea3412930c4250105497e0679250a437022c90d525d82d6028292dc1db21c5496638284fea4af108c2468400a4ab125c0e4910888cf10a423383e4a4a70124928c4c9249f1e9c0f2427988a60f92137c26f0c2a09e2926c4cf0a09492e2b08694a493167c2f943fb87f613ea77dcefb03c9491e0ae9224a48b10b41f4524383ee0832920c42b0a0948fe0ae923d8866141291dc3c708420f9291cc0cb08b2028291bc0cb08b6028291ac089014148ae09f922aa46704e47df811ca22309340415005826e44448025231837a42b2058c087017e02c2917c15d068148b62128400a45703ac8f8522988ae0f62913c0f503b204b2462cfbb0f6a488a461c8c51186020a912c24d0685488e22e83d9001e0282896c04d2259488600b801f010548560e89214801b3eec00643e788ba02821e4c3c907cd0b6612685f2859f045c16782d90d99487e33385c0a42b138490a521d8b3e0f9a88bc42d222d486e23c80b0a4330c2c793476f806e1dba90bc0370286106c3b7507d8c7a41f290ac1512159124624384910c4d484e1b1838310a548461cd821aa41f1b44392520d8de20e2418e8fa51e95449e1bc9126a41703b48a0520983a242b288dc4d30239028e051911b21a1481e07682c102193f060f28fc109f516762ce82e6a40b0544270812ca407012c20985ad0ed61ee410b5201806200b41f4807f022d47fe018820ca17f00e409e8049083e42fa8fec13901e23efc08d51fb81da1d7e0a1875f02150406275810102591dde07e8776a3f3125c2004201844e07bc10051f7849a09142d151f5892e3fa23f9c13722190fde03b807b0a0900163f984c9000a0fda8f9c63b08e147c60f2816d021547be210849720893bf60728efca3db00ec20b84c899cb1b7436d820c99bf337c1da83af19c9337e66f83ab19c147ae2698c0298af0ec41d58c5698df47ac62b83b918dd47ae1da83b718a947a60488f5aa3c718848f151e780a2014c8834bdd80ce0a6a5edcbdd185631bc1618bdaa3cb03045e351e384ee471c13a51e197aa050c60f51df8c8e1ad41be91dd8a621cd28edc5cf1699476622c80cb0149475e2c1858512de25742e68960a3830afc0a0810ca35f04dc802c0eb02352d5e35e86c906324014093900c9517161454591ae9637172c58d4a8b8baa2a262e68b56950f160c2c28a871516173c5444feba382329c20a8cb8987b470c7f58c3ca3ab0b0c86851d38d1217b28e8c147027e2f9a8e7c0d3011a02ca8e6c041007a09da8e5c0c72393022404f51c78b0616248614a9781a2030c5e34a91952e2a428e2c2c314e52f768e28bdd057a2f5a8e2c2bf058230b2873c33b21ce0d028e1c233045a309a8e0c41d083232828dfc1ef1f6146f606380cf174d00363c5800c96732ce459e51bb81ae0a6a8dcc2d5234946de04680b6a36b46d4632822918a146d611b822d188146ce345902697c32f842698bd2a36301fc0408342a29f18ac8a751af8b0616145af8b5996a2172c5ac51ad960e2c0c2e68b009fa304747e884fa952f172c54b51ab817e13228d4c0c70112027c0b5c16b03c9469e2c18585049a17cc03f8342a34b160c2c48f228f833bdc3e051a398ee31cc22c8b9ea3431234201519f8b1a30628cec13902392fee026804917f5) (ReplayFast.packedGroup 6 0x214e1b38852a7730a843b89152a76f035405a42b582fe41a2159c2b305694ed61d18eaea76736bc73653b18c4a14729d7c6e525614eb6020803f05c94bce0a592f2a5bf1cdc96f52b187161cf243bc8771fb51d6e32f85e325621682153c2a7054a1d6c3d581fca757092483646098e22182295ad2af2591415e1ba8f728a1f415c28751738c9a18b482446af9de63d02304c6030d5e216c3ed888122e5180e304860290a74ad4429527f82e649fa9d4c16f020d44ae03d912aa74f0dbc966425b82fe096a1cdc39b274b1bf43a753278dfa0e6c7f144ad8c7612b499353a3895a10fc23653a186ee0aac12a928b106a08147cf535f88520fb28fbc0eb026e4d7a873d1f721cd4aee12a92baa73f0aa408a833705c14e7633285bea6270a54989539b88560fb29ccc2950ca219d29cbc043008216a29c1c39927054e561cc8fa0a11b1bac8465393896a41829c8c2a926f94e3e221846ea66b14bc056913d26694e363c68800a71741a4855817307494e260a78f8aa70f13b4344934ca70b0584780538382e641da9c0c3bd0776033477cc23724a112c625884708bf70d94387838105461bdc2fd8ef90e494dfe77b9378a5df14bc1bb92eea6fb0ddc80e537b828e46a29bcc6090d560d2271ccdb11c7140861559020a6ef10743b642918096011c14852dfa5be3e029bac43910814dce32e8840a6af34140a29356a6e3014c02a85c6a6df18941394ac58c962b12230c43b08c14db60ab8132a6d705fc7804db19b6239227decfbd09414da61b892c6a6cf0dbc9635365872e3e029b1c6430b49497604480c724b94d861d683b91bb14d7e863811aa6bb03b40864efb81da04fc77d416d82da07929adc5cf0dce1c229acc32b1ff14d5e20e8784901b193c339460d8de6160421e83f5101a18326d8c3af1b614d561c1825106994d4e092815ea6a30ddc056913d1ef14d3e1959284a69b0ddc36f906509da082c849901d23ee10b413780ab1e490ad615a8032a57b0cac95e534b8e0217129a1c64f26854d263748708a68f0fa4239528d8c8a4a329a2c3b30772373a9a1c49d0ce120be4178670a683083c18d8310a31714bc056933323154cfe1c1883984a20a5441c8348a67b14bc97752e1855a4b8299dc6650df2170299cc0f7022d4cde21583e4a66b0ddc324852f015a20d48e681b70372082c102857b022643ec23984411ec601b41f4533386ee07a408a904ea317192430e91312316473410484b6a5c3094c97053318c26189413b5305a60a061a997c041007a09ba996c18701ee06ea995c6650b8112c625883e8a6534194276842d07c94c9e21f846ea64b00bc0c353238206061a849c6df21253c5631d8f14a6431bfc7f0531f832209da98ec20504ed49be07e926ea6070ac4855504f8a5e02b40dd4f8186da413a5c5c64f1f0116c619082150b612e1603c807706812b162e7867295332e1454c831d15892e16190930296ff2e2c5bf85cd17092e1e2ea8b86a63714c48934e339cba38cc1db8db8a633183c98bc61b08d14c561248340a62719443395311874a0d62987c5c903f6168a71bc157022d0ff602a83fd006536be71b83ad075e36ba986c5cf16f938de71b83b11b7d4c2e1ba93098a6205f24f3c38713cd16c6373864b0b9e16c44158708a60f11cc23780431ec54c1601584cca6070cac52c4ee58b463b942d453018c8609842d185a9085a3cba97fc17325fd203640684d6a5ff0ac41ca835ea5fb1b943778b3ca5f70e247ca50359eae130481a887ea1431754369862b22aa16f41498883214209c297cc63d0d291f2e12882a3042a0bd414687bf0f954576358915ca5ef053c09652f5852a4552979c0f5025945be36b92f122de4b9a978c5d524654bbe05681e7036d4bb63788ed91dee3d2c3038f38a5d71b943788ab0a5d318c436b8594a5cf175495c50f58dca1b443f187e10ec23b6487a8724a467194491952e58c7a14bc25a80ad106a11bc1028f62a5c7110c056864908e14ae637592b8a06f0104039803f00e20d0416e4511887614842889050879f00c41e79036a5c308140fc52df874a0e7c96ec1731e030aac8344597896a02b489e84730b2e20d225bc4b71e014b6e8aa86e507664b5296cc63d25af095413852d58baa4b4e87c85bca5a31b4c36b8b64a59f09342fb51558c9a18ac2de85d522a94b36853861d25754b2e1b282511ffe3e4c79c52c986ca1c944368ef7070a1bc479c860720914ace4368607256543f62138400895712ac87e52c78a52418a861c6492316430c13a5171a2e219ca962ca7108762982824d0491e953f1625c8fc4a13b454c7c9909ca3b717548ed52b7863e1bac384529b856241a27c3c5851f0d414e3169052800710440015125808644921fdc41707f53f060a38fc08147089c0515203845a480a167c155059d2f760358bdca3e304fc8f851238846448a807c055201d4a161b192b6a31b0ddc8c65273883e4a6a919c62d250945960789232a27f1b9493948c5818e2312882c139227d145e32c9164889f145c22746038c06441281bc665206d3e563268f94a4b3107c92c4fb380a23eca93ec37d24f9481e0a09206a437031490d511b827a446a8eac22723a94b0e09c91a8a58304fc0855139882244e295fc13d228d40963739024a55705449554013848e004a808c48f20214a9621392a4a53f)) (q (ReplayFast.packedGroup 6 0x21b4a038ad5280a2d54a04c547143950161c1863516021b94958887f0faa501443454078dbe3e041ca8a1ca6cb3b64a038ad526ca4ebc5aa54079dee18d4580836526aa50160b092ef1439500e1b28ef0a31719248c55401884e091c2fb53ff86ca1c9a8c5d18b27414fc635c82b4a61f0ecc339483d907a1e228aac52f015a19248aa52f1a7da1c928edd0f5077943e621e930e9ea71b7436f8b5296b305849774b4f8dca43e49e54b258cd61d62565c54715952a265a78a8916bd2c8e8ed8b5895971d5451086df143a2b2c2ea8a229597150c3aa86df0dba4bc45948b251646282c2a193831ea62b2a9f6c875246720c491952f18a8e4bc27a9c36524663d4c7ff52f18eaa14e49f586df14361974387843d1446288450e92f10c5a15fc427833d049e094484889eca7d71b745124b818b9e172c5c053d3884a10129e4c29510854c8e2da9322a7470cac1dd539d8a7a4bca9cbc4b508e544462189110a6530cac36a8708a61f196481a53098dca1ce297ac295077d4b1676c92b0a37f1d8439441f5847a07d410d4871844e46fa27ac0d710e213d405c520383de480a873c6d50f8620a4162930f27ed3f561d88e728a5b18ec25a8692899714c4386425b899614b412d48778ec621da7a0c4c11e813f269748fd520a1117e20b841b08bd39767e491ca907318ec87347e18fc21b441748345073e03cc15186eb07020c841b28f39211a1f1c3f1886311a60bdc17a83bd07764ae409c80cd0452172420f90df1cba20e419d4e5d9cba353c0d4819319c24b0c6ca483989da20e286fc0eb0edd20e69658b548fc31f8407992c521bd1f86190838101e60a8c3758b6925ea20e47fd915d16c61f5c77b8b5d0c7220a43f0865f25720eec2e482930eae1a4297ac0f316d20d8c98d8a7c9e730d9479c52c581e64c6c5b4508d8da242344318f398faa1d8479c86010e494ade2c193c89e2b1c6c78a527587164bd28bcc6ef2569130e38d84c2971718ec9d144cb8a5a0dd40bf835d0d722e2c265502f8dae40ba18fc5cd063e40928acd1592049457615193d31ff521ee128887b1ff5456e37c939ca2ab12d42378473226211049229182a1cf12d434a50c58c761a3c93a8694a16f14c46f5463f8c7e4e5a821c5e30b492e2e3098734919f18b4821485d826e03ac862485b84a20d22421c62f17151c361be86470e6514ce31c87570a621cca1a7c41f05ad0c7e8ac93f481e71bac079884282c718e43ab873281e70c7c98d831f0c8e4fac07986cf23b903ce386888110524ae43e4838f05461bac19082f5045a0bdc846813d083e0d3c283831f11a6221c3b2887f0faa1f0c44181630a6603cc53992c527fa2982079c363216e0eec1de8609058e03cc066876e82c70c7c32393eb0e661d5c0b188cf14ed058e15186eb071e22043e4832105ee20a40b1434f869e220441492b90f920e3c15186eb06420bd411682f7211a04f420f88d3110e1d94538895306c6456c1dd93ed07791c3618f93eb26110d3e1c7832105d20cec18f864727d61cdc1a2852d02fa1ccc29d8757074239741b18a7325ea29da0b1d15b02c50c7e18f836527e10c7e43f8f65110220a43e493eb071e1cdc37582a322aa217418f832105ee046459f84c1069e25cc512816103ce4cf4584843b0a1a147c0da81b7022a02ac42d86d316a613b483285c900ca48ec386824d0bd61d64823485b90521bac15187152572216c2e4857f09da2d4a18fc88110521f241c786eb05460c8417b831f22b629ea1a7c7d51eca0d3a42ec2a30dd60e3c44087c910524fac19082f705ea0464107885d06421bac174897112e645e436786d316a6082c276918d20ca190c2e4932924761c341e584f909ee1b04873915ca2f30c8495c85c909da2d4c973902516c24c845ad485d899e0c7e8aa8a7b02c7220441487c9071e1bac151831f0daa4adc17b870b083e04f427d880f0f2a21740b1811ca2ab45545a4515b871e1bac15186d506c642342688608a2ab14ec5124b6f8b9213b45b7514f8cc61262845c66321153f4609e8fd091a7012c02482f8919f29cc46788d3071e16f44408829110620cc37582a30e2a15fc369915525aa453c8ad917910b603441928323082e130416b434f869e14529bac63526e94ff62bf863327f14fee30d8470a7f31c5432d825110811cc636e8730a7ef1b5495b51798da645e298bc63b096a10cc215931723051abe35792b4a7eb1b4c3198594a7e70c8417b53f18dd61b4413253ef8b9e219a9f6c0cd05ad4fae1b086eb0546440a95ac6591e950996151838f2569097612e82650c4d4fa616a81baa7cf197c2e1485d8cb621729f2c0a9088a11ba9f1c5cf10914f860a5812ea7bf4abc82444c38b0a130a088c11102bd4f6601093d8a7bb18f4348532b8b92083c99553db8c5a1c8a9ecc069022d4f5e1248f248ee315fc3b89050a7ab014402781e0a10b010c01e847090870e4c39e45a18b4248ec42144c3898642129e9c2150fae1f2417a504b887219c4825847ca7a3053c09750538c9a414a9e7c2510ecd4f362e785aea7971b9443753c98b0a17b466347c18f820b229e3c2a1278b1b94881c3910cb60944881431786f60c5a3b3c65d08721d9a9b9c43d26e53c7678e8880a787187413a53c18cb644fa9dfc6370b414ef62e68856a77718f413a52e387221cf2295c52b25c5) (ReplayFast.packedGroup 6 0x218c3b08a4482cb2d340c286dd16d218c4387897912ea05d43c282bb0d9e29245a086e90e12291443a886d106620649fa859305ea0f5c513853b1696439421d85210ee2144c95c8ab524fe2b7c0b282a694932d340c286dd16d218c438781750f0a15fc36792b9148a2ad4436853d16561eec3b38adf049e0db479e8a26948b061436e8b690f0a1b3c35c8fdb1dbe14841b28b4b056a2b7a3ddc715279d175e32885d7008e1eea0bacb4d21e229140ba8185209a141c52490e515e32d042a08a2694931484828843b10da20642864a4582ea41345a690f10c6206143c2857f0d6e2d2c38793f10a6e2b7c5958365241e4f3c43649c186ca2b7a2d3c62508d105d65a687850baa06140ba8b62888708f414d4175888606145138175030a172432f8b4b0dbe1ac42df85a7096a18ec9b890f1169a18c4387857f149221d443688190a822d0487290d9086e10fc59589c1148929264bb933d1ffd2916780940d15bd110e5a687850b9a06145ae41758f0a2d342e6818502ea14ec52241758d6e416c0b081850f0a2d342ea86b10b9205d42df865f21e218c435b905f280a2bc20bac785169a17540c286b70886416c0ba8a4888871b7c2d384430c7612d480950f18dba06145b441bf837e49da826c1851e2b2c2c778c54713f1377e9c189f8909317344244b5986ca0e1482449718b9a45d2451c64d0dca21d4439886d106220a476c86730e120eb42de47398dca4b120facf69141506163c286e5169a1b3c0fa863121e21e1437292b103ea0d845a681850e7218c44418833281d1ce60c28b4d03ea18c43c286cf0cb644fc1b286e50e72220c4198631227e18c445185d525b60e9c5a748a3a2ba2b62296c831261d0bd62ed823125d107d63c286e525620614826863b0f0a228c3728b4d0dba1ad435986b11106220443f88870f7e1f247b2876512e217242e68b5b0cbe3f84296820f052608f45ac8ab303ea03cc1c483211e2a189c56e82f507762d2421b86ad06c214540b092a896b3196c1c58f4324fe2b724b8c8811052220c3c288a30dca1b7436786b90d624ae43848ab30636402c36e88a3063625c41ca8add0716196c3df8185041e3d0c1d98b591de125c60c2904d0dba25cc4b888a30d721ac49a083111bbe2d6c09382191ec64ef2826c785169a1b7493a8b608c67206482641858c664e140c288a30dba49fc5594633a82a1e149c286e5169a15fc36e8b0915ba2d24319843b28270e1439e93f911054e16451853b0f0a06143729417270a504c5525385a70a49fc4515417a70a0614451927f15554e165a6878525c62b4c9c28ac6a5c71b9497153858dca504a0c2c7850dca1cdc5a686cf05d203cc0c28631282a4e145638ad3154614848435385a5ba228a0c2c78501e6228c3728b4d0dba1b3c3588add07120c8485992d5110221fc5b087c910523d9495c90250b922d6c7f0820f05ea1ab49c281851e014e160798add16122d2421d9384a82b14ec45154139e9e4ac29c2d3850a29149628a8524a81f503c5a654118d6e4fc29a0cf9126822202a07c6cf0b2d4fc629493b0a77b12d487d53b182fe4ec4810534190523d143c28b4d0d721ac49de934120494d9e1c288812165228e3c286e5169a4fac45192e386ca3ffc4368ed925c5228e4f686dd144a1e143728b4d11464144962d2c510d945761b78255106a165c02089672315228e1b788a3114a4d9c50d8521231627e2878c65b0d3140061b28ffe9eb30e143034f479e8e1cfa3c2cb4d27e218c43c286cf20023d64441887f10661d847ff905106c2165ca034f599eb243c2800cb472002457429d89f2a2bb25bc4b59366a1e3502c8008af3149a502c8ae5001a8162d9c9f88365169a18c436790008c0f1cfc39e860721e150361289372a817151c51154078a422c1a2cbc52f0b2d406e25a901aa67b0d84972c0ad096a4cf4297913d02de4b92863c0eb026e431a9f8c6dd16c94cae3d887d08f0b4cac3c28b5f168e1934a0393f1281614d497e540b95b62d3436e8b650c6225ac4b786cf1e96412443f83610ec2414428f9062a7e3501c3c28b4d0dba4fc45b254098b962902a03c38b0f094d961b28ad6a6571b745b2878526562d7c3269365160e148421d90350a7a2cf29b2c4ab26571b745a6878526ca4caa9f8c6cf0c6243a29b2c38516ca2c9c1b28f771e8e3ffa995c7850dba2d945118b2715b63da4583817325dd435e1c58f76971f193439f47858f0a288a3ddc25106ca0a547ff87bb051d2e362e588669383058428a49bfa256039425e47858a8e2e3436e8b8f169a27044df85d726562bca2ebc2950ca21c3c315857f06ca0e0c1288fff10ea21b443c87bf1062210477b87651e86435c9cc931326aa0eec1df822d018a11dc2eb8d05028a1e12995c54722bb1ae47c0839527153d4e76c8f7084cb1bc41324b4d8dbe2d447a986df0d9e1ac49b28aad0dd60c841c3940716aa4fc456a82a31e720d948ae87c710c62d3417a932b25714fc636f93f1280f1b7c9b28aad0d721cdc079938b15a94d9636f940715aa4d949f8cb55270628729b2c38b0dbe196c37293f11686501c56a936512ba25647a986cf20923d2c1b0887f0ec21c8c290918b16014fc636f940727e22b52a03d3650dbe3d4c367940716aa0e44874c36521d1501e36f9408a80b0d949aa8f93241d4d9636f8f5326ca)))) (q (q (q (ReplayFast.packedGroup 6 0x269447349a786d20d9452f49a58b0616144d3824d234e17cc03689a4934f185c30889a704921a4c2b28690934f055431086c921d60d0c6478365134a24840c8835c934b00f405381131eb5239e4d288e706c204a418d89a691cf137c01e937f1706185c36486110d6a323c1b4836511ce0b9413186910d2631942bd83b71845239e30b861f0d92184452f88e725152696094831b134a0d844d3c5830b0a402a4d2c12926fe0c6c36485830b0a1ad48d382e503f62d545ae8fc916cd137e09486210c2216144d383351fba0b4413a84df002631ba26fcc9b0252137c4d38fdd05a207ec18d937f0b0a323c1b289a515ae3f245794c6f8b0631ba64dc12909be269c7ee82d505764dfc2c28af50706326c009915899370ba45f58c9b060247dc60151598b0604a44d383351fba0b44308862104ea31be2c2923323a631ba86dcba1190a1164644500b96aa2d745b3900b1ffd31be30f861108da32ec5d78c6f19513f764d386210c220ddc13b49a782524dfc17486210c2246948d3827704e609247c590eb029e2fac8028c0289bf188430884df00823f7226fc4df03c604a49bf86210b06184486d836d1e0209dc0fd82d5134e4a227e4d15925d1269e4d389c70376147c7e450db86e2478a805d02b204931be22c8b0a89bf0dc463781290d9218841ae937f1706187c308817f031e09dc8e684df2512330c7bf89c7132e148449b4c6f8d9218841ae812926fe1844611827709bf160c2c28041251201b416c41298252137c8058c6f23ce4acc01e85890b0e436c0538033024e289a947c6e7251d4ace094900b253718843088272a1b71b1c31086c90c2216242c382730352029c0cb90daa017137c9bf8b8320164a6c611868918494a6e95983b518fa1a24640500b86e21b2435e8b830252099c99e831120160e8a26fc5850b12137c5e8929aa567323c3448c90a537137c9a091e70d7a185c30f86210d92184418881c525360e8c8e6928aa5374d040e2818d25360e8a26fcb830c2e184426f522784820872795c231046a30a2094d37f170604a48e391951e5504a602091e70d7a185c30f86c90c224acc9a08243103e0c44913812925914ace36486b506ee0b84310861125653cae7958c23270b185c30886910af61a4a7d4c04104863ea2272c5850b0e139420252278b0a16245e8934123ce1af436486b5238e098413182e101ea4bcc913904d20194e0e2c2858917a1400e2149002a6ff160c9bf8b54934b160c4d389a50c2e187c364861106ca4a2c577537f8b0a2d742e68b66a69b4a241ae53418b0a16245e89106a33f467c606533d8c4218441398297103d05e62c4858702f148160ed9204a61f184435a903a97072d8c5c191df0eb14c3630886b50346069439a4f8f987e32041608bec9f0b090440f4b83a56e16145c1417982f23e3a5c1cf850b0616149868b82a61319bc63452c9a5160e8a959c275033a31be6378c1518260ecc608460d89821832954cc81076a309293bc36f05bd498623783ea9cbb30645d18c09018e04fc72e51e981fa47a2919c4312001483e30a861d0d2145d61c58ff8a2e30d943945055898241527c4c66300aa013c21f8f88a2df1964984515d8cca1be49b848a380d201b428244858cc6184c242868e8a5b1b44316864d0dca228c29683a7075245c2296c8a30da218b432686e50b7a4b4c2968882914718b436888a3241d251e37883891fe525164a389450065442e1db83b11d1141fe07a907ea203015493050858c4a185484250f18c8e1cd27e7cfcf0b6543960a79208a1b3204c27f47d38cb61f4a867c3951f4142360b9905f8c8e0dcc12a90cf0e69416e2908fdaa09b0c440e7831490af3db47ae88569ed7108c20245b38de616ca10cc21925593b9e1bd87308d571c54392887510da4dfca0646a98afe18c47b58ffe8d471aa434e86a30d563b9a809c363220540062c285830be5118631a852108c13d4e7a9886c9f2b1b5c96447d38fa63e5435091009f2b3d2c34d87d2871f0e3c7ca4f838526210a79ec62d0e4920863b1888510421f6c7ac4ee38b8e17041e690fc97bb093419f45b38caa16ca5c5c4c10dde3b8a5a6c3871ff12cd6047803295971ab4352869f06ca29261c28a45a55e4f7c959872492e305cc81048718c864d323c2c0ad08e50f5e190862b0baa0f5a3b8c1ef2216434236fc04b10e1164e3aa8fe28a5719847c1451186ca42320bac8630ec240020b2c17502ca151c29c8a1a82eb05d45a6878502ca144429585930dbb151c4f645938c621c3c2bf8365241e503443a452b82ca150c2a38a0a8a2305942a393ea87af0a54328917085eb1ab428a41858dd20fd432a897082eb50440ba8b4d0f0a05941eb839705ea0614828836f206e45bc55588eb231614846ef43d782ca2b2c1eb42f582ca0bd49c18a2087af05949d3836f206e0bd40ba8785169a3c040b083d71bbe14445a2916f155514462888b4c87af0dbc8c58bdd1ef50bd60b293830eaa1b7c3c2817505ea286c7eb91551bbd0bd65a6816502ea14fc3aa86df166a3c048aa81610a22377a0c2c5d527d905d636e8165270628920b2c18502ca2c2c5a686dd16d218c438781750afe1b3c056837705ea21d4419923325d2164c5b181fb07aa20d42958b8b049e2d2c9b98b2a85eb0ddc4bd89771ffe0d948c58ade854f05cc513416582ca) (ReplayFast.packedGroup 6 0x2e8c076878b0fa204321cec27f1f76302416c8ba30f0e0e7462d47d180b647223c3c0c923910e761ce8c1905761dde0ac8f8a873b302416c8ba304fe3eec8e542d9981203b417581d304fe1e2c3bb8c19027e043415d91a5185e0e7416c822f0466316c6378ca6873b074c2c285870816017c52f8ca72512104c1ce8c9f0f36100c3c38475091a34145e042eb80960bac86a8c488eef1ddc5be80ed04fe1e2c08682bb05864694617477782b2074c06f803d04fe1eb40a1813719462fe42178f171f663124122884b185d0b6660480ed04fe1e2c60c813f021a0aec8d28c2f0586321416c826718b50b6601b8c19027e033492841d382121b1c36485890b0e1ddc62487d118b6402c60c83b1192a0a045e0804f03a60b6401e80d3011a00cc54a80b285b3074c805877718921f4462d822900960b6401b8e5c83a71f4462d8777189200dc025827f0f5a1edc114900b183204fc65082d9076232541408bc110be1db440081d3202a407a810c45b0149402e13f87ad0eee31243db878b1f7640845d1818b18124a748055021813a47240528c0911ce063c65249e9810e027a3e8c9e917821f445d1808704fe1eb43bb8c490f6e3eec04f47d184ce098c6178777189209fc3d687d093d309fc3d6877718921edc3c5804f171230bc4f48c19027e408401e808d1eb603a41338c8505860432810c0370eee312413f87ad0f6e2e24617822705b2012c4f48c191f762e8c8ea8c851cba42547dbc8e7033632925c4c04f04fe3eec02091a504c60aec5d1800d239204dc60491e917f127a613f87ad0eee3124617884b0fa22e8c13f87ad0eee31243db8fbb031a069c6048ca511ce48d2425c1a30fa3475464247b79942034406580cf18b62e8c60c81a304c632148ea8c2e8eef08fc40f42d988160b6213fc79704fe2e2486a427f8f2e00dc624804b0f6e09fc5fc81371f6e0e743b48777109632823bbc27f17f203ac3e88797085e108c3bb8ca2909703440678c5b275630623e8c27f17f21e5c07586bd0d921b0c2c286b50abe328c8cd900f0eef446c64f439d97f216142c3840b05b2297c6538413193e1014267884a85b3160c2c282d884ff09fc3e88c5a84ff09fc64a839d017a032406680c3174630645e0808d038a02ca1cecc49045209fc64a87b71892012c01b85830b0a0e743b4840b23b90e76310813f0286306465181c50eee0e74810833a85b30b647f5427f829e1edc624827f262a316a42fc5830b0a19ac33785ed194d1f466548249029e1edc624804b006e161442f89e9194e0ce4917822d1946050c3b480bd0fa23284910c68d05351f4636486b5019e032c60c8ba304c63c2a3dbcc490f6e1f42813c0cf03c91ede3db813f0286402c60c47b78602325417487b7006e409c7db9221194e4a242e592b303de30bc02091a505a23e0464292c91782030c05f928aa59301442c2858723d230241a38ad70b5a327c24b84f108114ace1458217178216b40ed80b9092e327a910d027060232540a7804b049a0a2c5e0827f03b602cc62d8017011a48845d1840b25661da2945cba304c6316a7dbc229045a316c7db8ca6a04f053c02885830b0a01ec9458227045208b46178c5b194e3ea4813528b817a01ec02585830b0a1da48eed28905b2329a3e8c2e90f2e1f425c4c30305d21f468d78bf88b97012c116876885d7012c0248c4906062fe20e1c5cb05d20bbc1758bf9192a05340e181310a7e0e922e5d1dd0fa1070e0e281c3192a172c5e047d18fa230bc0f7822b17120ccc99581fc8fa308ac025824304c6471c5d182bb06661f449458ca8a567032c05f8ca11782013c77e528b806a038414d86890d1a32847f580cb099127a62c1858508164a244f48ca6a513102c8ac84132467139464f51e78d921ad413082e1238d2e2615d91c7185e0b045c451dd9f6e329c382900b994615e46544fb78b0616148e98ca898e33064623c57b19512e2615e8bdf033e32125bec1a3190927a612586890be124061dc8c5a82e305c47ad45cb8b0a1624145822318910d7e30886b523b9070606080cd177506062e685cb16bd04a60948387038104a60948901120607041bf86210d922a8c1af818113d1070609481c11569087e2c28589047a087a3e5c7cb18252d7601f85890b0e024407b8032952b076408349b38b0a1624120821e8f973edc60741c1825216142c4822303820e7c62382150f9626cc641836523be2e224d9c5850b1204a411181c1073e311c10a8b5d18e20c7454a89b306f62e224d9c5850252162411181c1073e311c2c1821516fa4b2c3e541c18d9241a42c285890252088c5ae89b31886311c1d28351038231141da8c0e936704a42c2900b042a26cc94447cb842a2b5a37ac6f50cae0e343e551b38a8241fa8c9cc1b181e16b461151598832107c65150d58b0a16248c94b83993e16346184b5da6fe43545c1823f16b943565c181290b0a162410f8b5d98a204a42c28b5ca017240c10a89b49fbb331c654858d187d060e8cf8c22830306040c18f5a9f931884364934c9937075c1ae4b5d96ba085455a4c6f8b06161421891b297071614094824d0b0643542f9412982522e0c3ab8c6e991f10cc4d24c6fa61e04a2579c6170c221a4434a8f1314bf093491949a584964002473cba308b63282094c12916d1137e1b18af48253137c094937f1706)) (q (ReplayFast.packedGroup 6 0x2e549518b9701e22de41fc879d23392de65fc8ba509a6157c5d44a919202031c0608b93202246f2480c0cf152207044808267191202f447683ab193123b604688ec952316240e0858517a20304548855f18122f0c00681c10f5a2f341318bb70b1a02f45dc85ad16f209249108bce96f32f245e685830b0a2ef43828b78843f014c10f8fa3268130262448bde97f312345efc5850b0e4a0a3d6c4310f592a4604680bd091e02da0e0c0cd03822a440678c5f17be438c027803d011a3d6c5fc81df18b12fe662b8bf903522f625fcc1190d8e1b2408493a897bf496c5fa4bc1a17248d25d1c0ed23e12e4620784c89713104c2644b7da36a098c61e4b5d81da1dba59ac24d00c908ce11c823318ee46e461a4ac38b0616142ea85cf1331074e02881d2957f106c2508fad09f52a561138c40952303340638b9c951f051c09c8bfe950f134c16b4a41809a012c6254127804e049c05947838f0632ba4d9c5470a8644224d2c14518f1240606791e491db077c05948e7997e47ac658485f811a02440dc47d18b0a2a1c3e881810baa2a3a425c0f11fa1207e1268f2485b70b6c8ca47d18b0a2a4454346a98c2e160c30885850bda269434a45f1997211e4658400d801a400c2f8417182de05c22f8c00d0d5202b42f846a98d5217c23dbc13721bd1eb62c185850d163e323c3c30321a91e0e65e84d318011aa6297861f0b0618442c392608be3160c2c383ea89cb18c436b8f6e898f331c9848cba88170bbc476439d8ad232ea1afc14d24610b8e02880fd05c505ae3c1809e801b00342b08ca8801b05ac00642eb83b611520b5c56519510036651839d1832051c1758ca5001a2f7c65080cf06be3024030819117822e8c473816b24cd0d7e1ce8c191942033c17586110c3e11a465181470d8e32940068bdf0b0a161c0b0851d081606a41af81e50f421e0422a85410a8a102464f921b1782076c5fc84d322c911564fc8a250a42286a205c39d05d630646518147194a2e8c473925c873b15a465442eb801a2f7c0d08c1905d6051c651856d19510bae0068bdf034230640d58ba3032a46a460442d98d7a1b1c141c05100aa13da13fc06b00da40020fec04f210107be5208a2d07ea28520e9c0f51eb5070e07a920480c3013c5ae40118b0a161c7b5400d802200346398109046a08c462d91e7185d00460308ca1001a31cc0a0801117f203ac0e98ba303de04343c781c30f6203443db8c5b18924d0410f41ef801a31cc16082bf185e09b464241d380222fe4075804900c232840068c73028204245c886170b06184406581c3021a0aec16082bf185e479c173919518b631248838ca71fd61a4c8ef82ef0cde3bbc55f8ac308aa0a0c13d86a8838703ac0248ca1001a31cc0a080370b0a161c3c4878f0f2a13242058feb081e327c20284cf023e0ba417789b3189100460308ca1001a31cc0a080370386074c3c781ef04fe2f0402387690f5a0b6461782c1021a00440fe42e38b12161c01e8b3485b3018465081ef006e070c0068c73028209fc5e080470ed23eec0e9878f00a2042436485890b0e1ad402082d905760b8408680e901da00cc604808f17463edc93342d9801a04248f38c5b0b060b9c1408c4884ff018465081ef03a61e3c0e18051001a31cc0a080370b0609fc62d82d9185e01048f48c0901da043415d82bf05ce46546428c49194e09b42e58ba31f761e1a16cc1d30f1e018465081ef038600346398141006e0b04086800900223ec213fc00d18e604248f38c2f240e30240e6929683df02f406280cb019e2f045d18c19011a45220e9c06119421ec40e980d10f6e316c9c18c4883a7018465081c3001a31cc0a080370992012c62481d30102207a0e9c03700c232840e1800d18e60504264804d193e00242c28587080a1394267875f1945070e205841b081e48cc6514061801a042436486b500c20b8c8f38c5b18e60ee46384061801a31cc0e18c191202018460480ed001a31cc0a081d3021a1e3c3d8810923ce30bc2c2858917a2434462441c3801a31cc0a085850b1207bc0e18bd1189107be0308c0901da0034639814103a604343c7877b18b607bc3c38ba283df316c0068c7303460ecc64241d380c230240068c7303a6050408480370d7a1b1c36486c30b0616142c485870d6a0b0415f8c2f190a01048f3820d232a374c173826d18b602046538c491746032402591c90ef21db48969289193e46842634061801a042436486b503de0184171827f23c501860308c1903de003408486210c22479c0c6827484ff018442541ef80c2062c60c406180c203041ce4061801a31cc0a080370b0a16241da83b9190a316c130819717a230bc5d18c49058207bc03086de83a7160c2c28225047208d46538c5b0d1610c42f8400d9952003462d827f1832033409f82eb03a600dc2c28f070aea329c651823722b2437c16b876f17f2133c1d880e9029e04bc1808c9484ff311c0e9400d85b209fc3c5800d174600f40478263032e30bc64282c30316306409f810d01d203ac7ad805117f1003613f8fbb10be00344f48bc0801b217c3e882d904fe2e2454a8c19027e003254ac6c90d6a05647868f8a90bf074c16c80bf07391f4616c82bb234a30bc1618c850fa2031c425c18d18311f460e982d904fe3eec04f8087073b4a8c5e042d9873a09fc7dd8c0905b2) (ReplayFast.packedGroup 6 0x156473f401d865614743aa853f073a010c0388019003a010403a8ba90b52141420286b11cfa3f8c8a69047129d147601e80430c7618dc3408683125e39d454b8ce2899701cc038834306f2006c02080430996268431b8ba90b4a16a410e89af0b921ac435c8ff70c7e3fb418844cb86f226ec195863d174a24643aa84cb1c2e0a4c94244cb86f226ec039807106862e9448c92130fae1d542e4851d13121544265451d90521b541959348899715342a482510e2a0104021857f112a22c444e92130656197421e87d91cea37ec2c88840873b151c45b4379838a132c3a98976838b232c1bc806f00e6071414d88c70fa6010493a839d1ebe1f2a1cec37924ea231c28e87d301e64af431f839d11b10de60e28b5f07162e3c463806f00e6071414d804106f23d7c4894379838a231c43f87d524260de446f48cb838a2592463c7d3038a26dc14a88c7120e1f4c4dd807100e64cbc465891906da23841a1832b1c79241e0e2806f00e60a6a463c1c50e6e1d62397c2a1220507163e9890f12d618e40e291cd04aa241a18cc2a10dca404a0e2c7d3121e25ac3ab890f265e0a4c1c8865b0fa625ac18c8bb111be1b9495888830f7e3d0c10780f3118e01c401e8f8b068a18e439b803f0e5e1ac435c831506220e8c82681c503612ec61c8865b24261f6e3ed927a92d726ec997863d0526473418c825511c24d3c48c490f8fa60df44dd863d06c21f4c01e80410dca232c48c825506da09cc470838b25620a4c1958fa491971b941b087d322060a841bb88e086f301bc039837911951f4e1c587d30c5a19343358bb112d61b94487904897631b444b54b9b86ca257e1c88bb092b31d8479e490f86c201bc03988cb85364cba3e9c965007e010446581651fea232c02190650c7a256431a895f0fa6243c32d838b0dae412437289128fa7256431a838b06ee473412787d292bf0d9448348cb92b218d41c5895f21d218f45cd8361239a09541b488ca9737257c32d838b12b218d482486e5174a244a4afc6d911a125665d98965124e0e2c31e804100862ed431888d10db225642d28b9b12d617244af86e51eda2204414832b0e112ed646886d9176a1cf443f87610e46147c76d4bb58dca25aa5d9c37706312ec612887d2975318dc5cd4ba58c7a3f925cdc0410086410a5cbc215128d2e561b4904897270dc49974b839f4a1cfa5bcc64d0ce51ede02487b6966f3d4497d4ac98c6e169254bc4591cf12a4621d852120692406024900691fb18d48df48f38c5a1ca218cc319206d23b60a28d528f97243c28e89188c7f23cc47e851d8db618fa1cec37b0633059415493ac843f014c02886cb0d7e0c620fed26708f23ef20c1c035008e46aa05ec0c524c900460e0800d0d8e1b242c186b5073a00445f8819d0316068c5e9810717ee07f45d980c3017a2fd4601826317e63c2c54840bd802203140618bfd0f5a2fd202dc0f314b500461ce81c1017a00341ea861f0c421b2430886b5002206740c881ab035230146108735182a0d7402d8c1d08d2031422b8bb503fa044c0c18ac9068e23b460b4183982a0da4530405b873a00440ce81c10aca3092008c39d038200440c5819700b6304406180d1176a4a8c60e405b838230545ea839d001a0f5436485830d6a098c5bc8c0d05ca2e4c5da401180220e740e0800d07aa1b1c364810703fa016c5da80c501863074608842f04c61eb40c180bd073a00f410f81c117aa160c4ae90051f461f2a02dc6c70d92041c008839d034a4c3402d80c50aee147202dc1fd1762016c1318bbb0aee2a5a02dc1fd03462efc01e86c90b12161c35a8f0b166d00461ce803d0d8e1b242c485870d6a24041318b79172a041c02d81a31e1600445d88bbf166f2edc16188d5014e00ca008c6c9073a24045bc8b9500b6068c0d286b50b06098c785930d001a031428e87ad002232fc5f38c3919162a462c691c48a3b1b1c30f851d001a0f543088469196e11c60f3845480230e742c18263001a11c400887ad15222f5c5f08b3717d52a4600683d50b062a446588c8718622e0c8e24a9181d62a4202dc1c100b6307c5ea8bb501d603140858c1d0f1211c400887952236306a5cac58304c600341ea86b503821b240c5819717aa30345da8c1505ca2e4e16180c514e630743d6818296f30e7401e80bd0d8e1b2402781fd020e05c48164901838224046088c1f17aa030c06880eb176a30745fc8c1b1523134c5bc4901873a1b1c364818b020e07f44808b931792134c5484b93899e03140618c5f18c200442698c5c95232eec5e18a91152d240602f890101862ec40758b79179107f601e85890b0e07f25bcc05f0ebd24066308bd9101f03ac3af44718d7a1b1c48084f6873b11c41ce855f0196070460e857919750e7623880cb03821af4363880f09ee14f45ef839d1839203e23881c116f22e4c5ca880f0ace2fc25cac567183d203e06481c100b6017c00685671822306c3d69383078a134c8c983f90fe2203c27d4b9396f211c406581c1001a0f5430f861108da30745fe8cab196a134c2ae800d196e117457e4b7988e202fc06585850b0e00442048497178d11c60e08b99001a0f5430f86110aba159c2388bab174e115c0628b93039227e2548c0111203108c8cd41c180be003406380c1038224048de8b930f5a4e0c5d68b9b17f22e941e285ad1522))) (q (q (ReplayFast.packedGroup 6 0x20a606cd931b3e19bc6d1472188764ff234fc5ff0d3e1c8428642658db20d9c1324c058dca4ca25fcc6390eae42625fbc39110a52fd636893fe869b09441c8834c97e70a841b1834897c7458c40e4bdf8da6209c41485950e1207ec18d82de8fa70e24378836505461f4c957886d22e12f66129927897af0924122826e97ab18e433087510d1d2f4e01a80c909912f3e065923497930d748a186c905722a5a341c3670d052f1e91c8459226d05a60788168978b0aa416f4bbf838e4bca5dec24305bd05ae1c1816a977710ec82d85211e692ee63a98a248d571a8479e416b86ca1aaa058c0b1010e05aa351c36d1e02095415590930c86082c98f428d8d460944387862d0ca20a54394887510da21e43df883110823bdc3b29281051a4e649899355077e0eec0628477045a4d5a5dbc0ad26623e5a231c63508c52ed67068e070b5a37d219cc24506712ece25d903c90fb0d941c28f4b10fe1f543b087270d4221f2497c36f125d219e4338f5d202d249e1c9892688c700d401d843b0a42118a5d4c531111d1f061b28039006e1b6490982a10f8105c68ea82c30f621e3c4704017802e05c20e9c01703a52e9600b91e882f3005c0bc4b93802e44025c8c01720c52d5e00b92e49593005c8c5425b802e096a54bc01721150ace00b82b2950f005c9b44a49802e4e821fec01707f912de00b84b6938b005c96349bb802e3f124dcc0171f6526de00b8f9e935f005c8c649ab802e3e8a4d0c0171df9267600b8b56889f005c2274991802e3e1a262c0170989262600b900c9307005c7b04977802e3ee2423c017108d111e00b844692d7005c7b14965802e3d6a4a7c0171e2100ce00b80328107005c0414939827a2a1a493c215124d026604c8450925f005c7e488d0856f005c36282b9056e095484549278b663d748bc491f9e8e3cf248cc017085e3e6a2ebc3830bad183632a860c8f9701343e546df80721b7a0c2c6d30309244e37593f2921f1c4ca0640bd808e02f2483c6311f2923e630d8ee28ee3089c3b847f98da61fe2472c1651e19238609b914681b303b48e040b581b202d213ec2ab04f9237e0b2939e91b3059483548d182ca4162465c16522ad1e460b2916085bf059416f42e582ca0b92170c16505c11b860b286e08d6f05943c846b38d661ad435b86b1059d231e0b2902e8c6f18dc9c348bf818e488a45bc1651dd122c60b28f0a91531c3c9ba48538db2214a44ec71326e51d6e31b875a912b4d846d8484d8da64b6a421c6e525a51fe637292d48faf1b4c97347d387124bb2001c13d0005007625c9124801f0f1c891400b802e10cc1258fb8800f116400587790142001c007801c8b3b05942ce47cd860640a23e5c0cf17211d9e6e883af1ccd1a0e3b087d50542454c30083488d033d4c7ed463f8dde29222f2c6ff26e116fe1ba817c8b53183c30984988b4b03ac09b91408b231ac435b84f68aa3051c0a2870a8a930774096412b829e040488f812b026213cc8a5451d802e4442265c0c117450f761e2840d07b912361e29228816b123405a44b18656043a249c157248111fe374864f07ea173c2d787f908f911161879097062509ce89e913108e609cc2cf9298873b1b445a343798da21b6453c42af882a107475a42898c9e20c43fd849d209509f60b2927684f709ec6ed83ad1b8909ee1dc8fd4838b073c937407582ca0abc1724073837a4622038c13d023901be00b84b71f2d010e6de8d0708f236ea020c01700a23f4a01fc02b088a12c49f2403d8bca1a3a00ec03b08b2105481940198c1e187413b40179766005c493806f00e6006414d803d00821924139852f2109006e6998eb1051638ba00bc39d1272071400e801906f2005c4db86d90a7e14e44c18fcd1321005e037807500320e7422984bd038a005c05b837900360104039849d008600fc6198c371a1e22fc0388dff242237cc14d82811bed01c631782850512210c3b3884c807f0064038806f007e01cc14d82951a9101c600e801900de01cc160807105360a5471a407180e201cc1a14043893a18bc037807500320e7422984bd003a00fc02080430e1e1b6413d87250e4609f422e8e050586357a13ec03f007a010466782c319ad09ee24e862f0cba10e4037807500320e7422984bd038a005c05b801d003601cc43a886d0ff620c433a86710b9209f423f8bc507de1d9c8ad827b043a344a13ec49d0c5e00fc00d804100e60a1413e82810ece313464b8be31866086c17f82c118e9101636c93da873b150c0e2c1c5003226e400e806f00e60a6c0e28379138a44a44368ef724262e4c48f401d912a07142a388e48033234400c81c512ed0066020804300322b2403980710686132c00e8019073a26ac00d821d133a18c43e688f9080a244c1c1909c880b1bf41cb8fde873b0da4330801b00e601d42c28ba90df23f842df899d04363ffc4368ef72426244c31e8f1b072e0ac424984f10625006603980710686132c00e85c900320e744ce401980e2006400d8041008601cc31b8ba90b5208744d586b10d723fdc47c8315062214fc8a6439d803a0da431e8fff10da3bdc9098fe5122500761b486d9065600747ff887310520e742e487090dd214fc2a388a8873b0074195804100861d54740401d8082010c00e8ac9003a0cac330803d00861d548c18e7519c624bc22c845d1cf2) (ReplayFast.packedGroup 6 0x150c29c81850a8e00a40478719088a097c61e845111f237fc01883971e4d11160fe923f030a00a42b081970ac607da0fec185005206640fe80ad005107f62b085470a72157c3868a0e83df11546988ed71d9e3b1c23c81ef0b9e2842014c1850052150c6e7402993d606142b0866b0a8e14bc0148e0f0ac63e740dd83510abe383c37c86650b0a1c6423981fd1abe150c82241fd88e619042cd938f264500a64f5852f0abe15844f584530a8e00a42b184730a8641148ad8cc9199628ec7688cf31a6607f476443cd885611ca014c54713d6061490a85610c82381429c85430ac6157c2ab83cd037644c423985ef085614140ae844506a200a410e866b216a1e12222c66b0e9e11143588ee51e0a4c043c2cda91c3631cc01a87849abf10cc81f49eb8ac6155c0dd8547030a380429c8d5f0abe158499b8377189a27aa700c5570ac637ae1b881ba9b9f0fdc9504cd599aa37b422d8de686a71d2c1a94da58182031c6664ceb85de361228cc5192609334e1e784cc994b36d468682811b491e166528ccb19a6343c928418599d6155c2af818502ae1414215878499d7061405685570ac606ca669c139028a35f2667c60f27f512962528cce981b394c71482811a55285617982ef1ce506162b081850abe14e42a385630aae06d40ab870d0ac214142198a0f9b9e19ac700474d876a39fa370c74d0c4d07de6758cd2830b285470b81570a0a13e42b0855f0a86151c2ab9041086610ac0d4826126c61c341bb86e103ee283c6268184942b385c0ab923d0aae158470e8deb1c2e151c97985630abe3034702939b21d606a450a4e1d9c2e055c91e8e1c93d728144e692bd13d538762a385570a72157c2b08dce942b386c6d48a15189a497270dccdd19e619bc6774e178aae385c2b18b86904b033c9328457104a149a70bc5390a8e385c2b0870c9c2f158422a82951cb1373e22a8ecf1cb219bc76b4cd799ae394a6d4cf0f1b6911a6308861f08d10eb61d68da89b9337246e743cda2b60f3482285a692cb1b2436389649c2703d49f04d4186ca296a55bc6e90dd61b9c55b4ca580923292157c2af1a824942702c0811c09383e21985f51c0b01f42824e01a25642d42824df39c7222541d88e6e9a9b0ec41dc8ce09a17342c1dc83b71a9935b61258c189a7334e46b64def8c22188413b4dd59bde39941db8e3a9b9336a43378dc89b5b184c8374b138c1e4f0a2ddc5d50b9e2c4a1e6d0410e324cec8ad83cd0b75126622384989af70e5c8604d4f8c264dba6a0c41908263aca69ccd7b1cd60eac72f4d139b5a34e41dc83b11cd52e1e0d9826703692e066a78d1296f72e045c38b7a96bb04fc5ae4029805235020f9d24303e637ca6bdc3af076a3a0a652c04d1949345e68b83b1077239c26b6cdd51b7a0e9c6e44a15942a04e40a28d6d0cde35ea6ffc4511abf00ac992435386a61b3251dcd5f147a173c51d4d5f8baa50226a0c02d030d33de01b803b1abd169e30a85a6942b04e40a28d76888b1bf42224965820e2592500c0cf009204e4932924e93f7012467b42af819e07943d287a70eda1f2c1574185940a28044ff818513f5283e50b8a11142a273c9478a0e894b03342524d3d9a8234f2667cccf094937ee06780c11a39353e1dc83b11a9d333e0688cce9bef1e4c6fac7df0a4d37ce2c486cc9a8334dc3378d409b87369c3378dc29bdf4d141da8e40879b0f342004db180963bba6c7c17b006533de025804719ed356e029823d01051f9e9048d92800f116491c80070ef217643f383de9aa7032c05f8d2a9a9339e41d78ea691db30dc4764d478196033c66a4d0f819e343a5e3c415178d351667789e91a55350e8ec809f010e349a685cd43076a351260cc04f1831334e6da8e43076a38f2665cccb1da2104c7624ccb883a103c76442dd8486092416e4cc99996334c06580c51991334e66980bf1a15332e06380cf0182332a689cd131a8534e671a83af1c89345e71d83af1c95344e1d78d4681a7013c06980829a1f030469544a5a1da129468b4d0783d207ac0414679875e363a33bc6790bf219da681ce3d1b6a0ebc72644cb9a3236d46a584cb1b2533ee7ff86d721e533ae1499009076e0ecc6e24cd79cf20ee46f34ccf8186342a654c0550842020a653c14f060604ba652c04719f5328e075811e994304fc0b6810e9273012449c4c9f819a030c6864c979bde0edc74f4b89809a2e2264ac03b20650e4e1c883931541321e22b920a990b10541e28bc688db184430f846c98eb012c0238d0298e731cc63a82370452386a63acc731c1e08b471d4c73845608e411a8e1298e338741148e3c98df0c049e84c5f810e2f1a62ed12f07b90c9611c937685ef0c9417b813d0e15316e0a0876e989b313462d8cf108ae33aa62dc45908b63b02626cebd19de11747674c4b9a3211e47284c4999ea11e46b04c47846208d46fc486b882a001a32ac65510d531060ac80e30a3930f62c186430c4d0f9e22b84150196128440087ff0fce3eec78c83e6987308e401b8141225930de0a18147029234e24b5c6190c4612622dbc61f0c2e12621e4c0e50d1610c425e425d83e216dc029842d0b3e09744b583c8986b03f497b4c338e1e4ee231fc2a106c61b6431f4c319c0239bc1608d5a985f18443964c1981ae020a21fc43f0cce126260bc05100a60c3a120c0530482)) (q (ReplayFast.packedGroup 6 0x187a34ac5830b0a2c8c544461f8c2e160c30885850d2a31440f9c5ed03e64a6a263c1af035606642ad8de71c56131c364858904c60b942c280a712ca4e245ed92a917a22fc2263c6170b0618442c286950bda131c30f4bed984a32845f641d3a706074a609c44516292fc660a81c117e1187e30f8a898b061614544461f8b0a160c30b86110d2a17b464b8c6483a7003465d8baf182621aa04dc61f0c42074c04d80d703b64e7405c4c55849243aa628c6170b0618442c286950bda131c8cc8b5e9887314411c822d1885314663e822b18a130fe61f8c2498a7005c22a4a41a70629020f9c00d07aa1af436386c30b061ad412282d103e530fe61f8c68988b315c1db8c82987f0edc6484c11838230740688c10985b07744114c2b85a64f62603cd3b00192e8600683d5182a436c5d0925d180d307e8d98e12982730fc1138c5297e330b436f8c4497873154795822f18552a3e5478bf0934b304c4d28c1e808f01340238bc29c5f0ddc8ca4e2b801a105420b8cb49bcf47448f04dad848e0b7a609c149028e304a62acf2b18a92fc660f813d17e1309e1178229184d31c60ee92f298b74afc89791388e37379c56e451b8e36146a370cc5b18e10d5638e83550dc10836589826f1b5a3d2410649d98a32272419089d89c3b123c7e34d679d5a3aa43828e6e9a77103420b8cac8d8b34ec3628d671b7d386638183148e171b948b4870a9c2f08b45c44e0d870e2ad26e4c2310472383264dc1dd04f50d5e64d83568fa34adc7c787d09a3f347c70c828b1cdd355630a8ff09a9b0a046984d3d8836107473d45b98b72489a66dcd4d19b530de0a481411aa92f760aa8bdc974f2e9c70b8a7888a3372422882bf1a79106661b8e1d1d96106475c4d7981d6240269fc4a1186f106c71548ed91da30dc69f4d3b828e35e2685c0370076342c69d4d3f9b7e05040a28d3e9c57105420e8ebe9c23384472a82291c55384611682371c21387620b841f1d75386e131844303f1112e1c486f11f86112a540d1df1501385e1908a54950309543238b131b5a189a52bca5706422a025d3c31d06562ac255cc31d06562ae237cc32b0dca2e9a144c6650df20a222ddc62b0b7519e633c8d8c8b63173c19083870b621a8483c45158a2a3bcc7bb4e0f968e03cc555472d8c721d5c3964ac98b022b22415c82b26b538063ab8b6285eb10f417a4b7fa16a26825bdcb7b16fd17ee1c085fa9bff1b443834ae38dca1bbc5714df38da22b6a2fdc6d10bf50bd641082f5069537c632d887c9bcf2d940798ab2953f2b6c54f86d10d01375e14993dc869b0e441a64dcf8fb229226e5c2151f9d17ee15185fb0a211eee77b838326f21eea6e3c6d715a917ee2fd8f3909a21f1c4894dc3851220722d9c6f7042a0e1c79f85b2969b0c745a6428d87060a32619c6d917150a2631782888e7f1b64619434b870a0d2c39f434d869a45e26e0c7671d110d36775834c8c27184c30d868e890b12148a74db7806e419c06c4c5b845608d470a49e59b4a02fc68640c3846a030c62d446d801a0f54236451986560c744f24105820a14624edce491d0e0ecc73743ed93b60d941b489ca874f0fb46e58dd7074e36fa2f5c5eb0bd2020a6c8c0890116333233ccd91076219e26c8cd91077236526d7c6130c361a4a6d5d0451e4247ca1d6d3b31b5e375c1dc8e46816b02d4015925687530ea46e383ad1b6d36a68858e43075639321f6c3ed1d0a0ebc73043ed87560ed473643eb87da0fac04091fe9af304f40a48d648d8b051409c8d788d773b4c6c484d31d8d0c4e35d86c50625369e078911a9af705948af4d678276359a6b5cb29167e2acc4938b5a9abf1b4c4304d498daa2182681c6d12145218637288610e1127d6369870893b727d41b189da99f70e141d18e86875333ec1d483a71b4d33ee71983b31b5533ce7ec84a6903710f440d92b48c130e143044aeb8c26186c34a4abd957a1f845754ceb9e123f1c34a4ccb8dca1d025d3c38b1be24ac244ac8951be6370258bc00d08ba115c5d34a6594ca2c5a354c6170c221aa43474ca382ba3e2a61ecd851b1616b46b54c2f886610bc34b41ef885607ba5e0c00d083210346584ba58daa29ea58dcec722a238b214cc38310a50a5e14b829901052b2638886ed20623e42524c38310b51f967b387e50e4d11be524846e94db35246f34a4988824d1a479c62d1eaa23ca508c62d250e23ca48fc3c5081a0fe208ec7a10f461e547dd910f02390ade36482b690d7032c43540a98c9a247a01fc0a9007d1c4e1bb8ac88c1b1c4c306422381964082110c221044523b609f88ec941f032405249eb8c6233ea246c40d0919277609b8ca2936f1bf46bd41ff844e07fa463c04f174920be37388c684e7190c13947858c9229223a7c625136d1cc61c3838313b9190635a8c2e85db39346b882ed1c7909ee13d8d0282d3022c0b445ef81962f022efc41d0bbd16ee4178594888b16ec222459b9e9a3d445bc44519b8636f2111c23b04460ab416f444596362c5a1e6cacf06c629b20fec0c501a234620c2c0c90196394a047cceb1c4900a60c280290322023c0c28029032a055c28292a7079907be2178472811f00a40c280f702ae045c2828433208215840ca81930e62151c2a183f71fd214e4099855f03dd00a601480ad0cd607f470786f90cca15847ce8e05213e) (ReplayFast.packedGroup 6 0x2e1a023c1c1010a00341ea8469008e018422b8bfd24562f92030c5830b0a46b2023c1c117d648ac6014017810a00341ea8469045e026c1ec87550cd6185c2c18611002e011c3498435020e01846118c1d233e115c5804107a38e04547d44061801a0f5404d83d90cd61d541178085002e011c21a86110c2e1a4c2348179020e307c9c184030d7a1b240308c7125e60c440ed899d01ba4f5a083ca411c561af43638a8f09ee0d3c0e0800d00760f540f282af0f4e08cc401808d88ae12a2023ce2b001a160c2c291d318220bac60885c91c56041c0a3808d008e074e2678fc0808f31c497981d303b60b6c023410798c20edc1dc8c8b03e631e2046c6c70d7a13dc5478e2b025202340834061810a05e40304107810a00341ea84690b06161465a8c6108ae0edc1d883fa811b04a497e8bfb1822003401d81e524a21e8c3d287b5118a204c7e5832f011a315c1d881a91739023600681070e7a0f74440882913e9005e042800d07aa11a411785830b0a023400b8c23183a115c8d64017801a0f5404686110c2e0f64349822f010a11a404d81790eaa1024201808502f2185c2c4801704e9102600686bd0d8e13dc1a78b39081232d45f38cad17fe115c2d24409810a05e400683d508d22f8462981c123e248ac0768bee811b38ac11783d90cd6026c00685830b0a474c608808d05d7306c60e848d08ae1ed43ff84a8811b16142c1809b23a608bc6f38085001a0f5423483d902f238ac3aa808d05d6100e2a0845487f72c2458084e516050bae04281790c2e16241758017802e03f446384990aa90bae6088085001a0f5423481b5036609b41758047801a00ec0238f850c3e4942046cde7010a00341ea846902f238ac35e86c709ee314c0464107810a00341ea84690b0a32ac86e8457160502365fd8c11010a05e4006803b0c2e1b1c36485830b0a16240da81b3020e2594136808d0932155492881e1044a2f0c30f85f305fe44d2117c09b0aca02146108cbd028e003420b83d90cd6185c30885850b0e32dc11782e300fe109c34983fb0806300407a84f1223a49c2201c1c1010a00342c28587080610242679165181606445d58459023a0792201c1c108ea33ca1fdc085184207045f48275002e48ac60080fd24e10b8e35e86c90d8616142c386b5201e14f4201422f810a308465e8147001a105c0e0809b07b21d5401d83d50c2e1844657822f05c6052c60f8f2d05d20aec1fd8cc30d2610d47d493831876480c62743fb838202142c1858523a6318c1dc8c7b23721e1c61d86df189d0b8e042817903821af43638c010f0613dc8b28c0b00c3018400b85b70aa908be0068085195e0f1465b8cbd082e026c1ec866b0c2e18445f4822f0d260fec13a88c705c62f2c62f8baa84eb02145c3422f810a32f40068be9195e013465b8c21028e105c01d85830b0a474c63183fb045e231c171827517963e147178c2712b508be0428be9184207040da8c0b1c5e2d741178c3a87f7021465e800d082e30043c1880e87b3026c2b286a90b0a160c2f68085001a0f5423483d907de1a546118cb908ae2c245808b03160a2c1c36886310dce192c2d788371e8a1d844288725076e2b121ecc00d0d5216142c185ed0d2a308c65f8cb919620d3c0a38457078a133c1fd434f801a0f547f5808508d216146118cb91962070422b83c516062bf41ec83f50f6a1ffc69f409b810a026c0bc85e1010a151c2be8621096a115204dc0850afa05e431084af18121af430b86c70d9218441a7846d0aaa13dc0a58c1f1e5a26ec19a809b0f5a0b7c12186908137064c0d4809b15e511b61a780850afa188425c8bb30cd6302460386170c22005c3e881b70f5a1a4452093d704c611b23d6c7ad14be07da3e8c0850afa19ac6048c070c2e18443e8869114823154130846c8fa302143e8857c869f02142be81790c4212bc60486bd0d8e1fd42aa84cf09ee0d3c0da82e303750d3e6f3866b180e185c30887d10d222904130800d007630946608cc708da07041a7878723851fd6042857d0c42185c30880170fa22e1c34847d18f5a2bca354c5850b0617b40428695198517860428cc4898f014402a827f05b2254447385830bc2131a042c08504fe0154028806d0b06156c2ab85590d520b64263895111ce17865618a8b133d131e16c827f00aa01442c18585130a266c4d4818111cd11b68cc89a5001a00ec1ea8c251902331c7ee81c11b9217820f9c24d21d5074e62b8c4518b102162ac81d308da185c042856d001a160c308858503e6323c3478cc719762ebc5458459182507ce0e98617010a15b42b786110fea30fc78985850b0607ca0e9c1ab010a15b430b8611035e074c13186c905ca323c3478ca30fa1074e042856d035e15bc61f40858aba2a540e98195035a131c715800d17da2f444d293831886021460e8b99181e032c22c8db0810b131c0e981ad032a2a545e889a51c562e842c4858723c637bc089824300662624042800d07aa46ec1da866b18ee468c8588b9e97db160c2c291d317a226949548ba097a346e46f74a9583a606b426382748c3f309c54a8c2883a7131c0e986c90c3e0b848f1461f898e074c0d8801704ea187c2ad86170c222a2634786218d2a4ada30fc5830b0a474c8d382bb252e33245f642758c42184413a41d38c3e131c2ad82611bce074a30fc4c70ab6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29bc7e68a608b6b0da452845878a52112e2a38a1a85ef1cac50c409b8a62026c5b4809b0a62289404d853105ee4b7438d42f7813614c455985291692147c53d829f063a1c6c5b2833b02e605d42ad85451b2e39f4594865921f22184225841f1095026e04d83d90a5e2c2c31a851f0e460bdc43688190be2289a1a9c0c71f810bde04d85291695026e1c5809b0a5e147c51189f902f318d4681409b85ee05cc1a980850a5e147c0bc809a89b3107c7e041798da23c04094817914c22bdc1b487e4813705cc31e825506e23c0404d837909b23da458344d995f21a0455443538a3e14bc294839d15fe1a0455542f78a5214bc28f835309b20e2c3728df10da2161c54e82f720b5161e368868109c9136655887d315b50bde4368ed9216508ce31a8631161d05e67b48681154d04a60bc938a810b08cc2a385290a5e14c404282f702522ddc5748b7116220e1431784d916e61b9495e92750b362dbc54144f7840a0b7a1c7c53116d10cbe58690f915f50bde04285290a6208cc297812916ee2c4417b90cf15750bde5b892fb110620c49e48545166104a6042853116c2147c298852f046602145b4864d161210ec81a8541167d021609480850a522d12042c1290a52147c27b85e1025208cc294851f05ee0cbc326858727b621b476c85b5071e23bc47880848b6b4bec550435395561f4c56942f78a52147c0b98b4b15564bec43f87611e020d4a094c52f05ee04a45b18b050c6a2e6c56c412985ee14bc28f85b502520bdc28f86108be315047da8b4085ef0bdc2f0d0cf04650bde17b852f0a3e2d8c8388aaf0d022c1217bc52f0a3e0bdc308864d09ca4bac43e85e085ef17c40948b0705ee2a922f8c3d927b621cc4148b67156a383419087d71ff217c2308cadf12ea25e404245f194fa1a8c5aa45e1953e2b7a2d2c7bb10d913de4aa8953010a2b4a119c2330a52286a119c4f70b4a14c4523852f0a62147c1198a4a8b6f0dbc46c45a589ee14bc2d245b5958e249449480848b4b14fc2c4c9f90b0728647eb8a2289ef14c429484f70b0628da2c2c1771b1d160e27b85291466160c27b85848b0f1a6c43e8ad28b0b14a428f839d27b621b476c93af1469160e27b8529147113de2978a2713f214c427b8a2485ef0e2417b451b8db2274227bc129144113d67078ad289cb2b1c58387e11549136614a8b70898f2bbc3f08ac0801b003428d4355801a0d52258c00d1af50976006825c8257003409544ad801a13d224cc00d152d124600685b481270034049448d801a234223fc00d0921040e0068102859f0034167446d801a461a234c00d21491116006879081f3003407c4435801a3ca2213c00d09b110260068f1a880b00343134403801a1b321fdc2a91c310fe632688f287df0f141fc43d98da22d9a1a9c40514e10d3e30a861d0d1d0cbe55e8b7485ef1b4482942eb9006129a171c00d0e320d4a16dd0bd215e2c1a16cc6e7065e174c38442b78c7a095404d42af84fe1cf2144ca4f055e28e2119ca070876150c29f8a1704660a24517428d90561b9c14642899e8211fc40e828914850abe5268a091fae28c2146c64b279909fe37286ef145909d637287088467285c24e8a06845f2ae452b41f3895a36aa0e0c7531c0106063458b7e813b02744f240b1817e02c20bcc63d056d05d63688ba4825314847a7886f0d3610ec35288770a19001e20a8006820f1bac17b409b8e3a2f22042c365051901be09f84b080c314bc037404786ee2d5a008c1e31ba900360088563008e041c042812901360044006817500c104a62e4801103d21b242c18585033a068c34a938504c622c47c58bdb14ea29cc2e68a78810b041c04d801103ce00340428129175a11744fc4129820e00340428011261a067409484570ace32e2042c085020e026c0bc801103ce160c2c286b50bda1cb422a417588ba2c5c2bd8bae8253026c35e86c70d92160c2c28b0316022c1c58486e70da64a3c53088b7125e0c6c56381750e11041e00885690bc1026e0088085001a0f54234857b096a188200bc58d1331004600b80110abe011e13f805500a20b644a891d711cd004600b827f0c2e1844023868f0ac2021400683d508d209fc02a8bc100a20044029803b05b225443c1809b162e115c5be8cb5195624e45fe409b80aa014413f82d912a201844734047802e021400683d508d2131c028801104fe015402980450076011c04d8107162e115c5be8c1d17fa04e4157409b809e01542db8085001a0f54234827f19722f3422b85f11245005e04280170c82159400b80850c821584042800d07aa11a400b86410ea604a42c285830d6a1cb42f6871f0d521a546118cbf1972051c22b8b07125220945828b010da60cbc5a740178136157c00b41078b0a160c2228b1503022c6204dc09b0c2e184400b85611511026e00b86170b0618442c28c8f249617b2023c0850ac2331200bc09b0aca08bc04d83d90eaa04a4042800d07aa11a400b82e300fe109c02381f307de021400683d508d2041c0308b1708ae06a41198c8903820eac07a84f10a9232620e0c1c11c56003401d8a8f24a62ff2083c085001a0f5423485830b0a32e422b8b0716122c0458186e50da218c432990dd07561a62023c6110c2e021417184270d2600341ea8469020e011c0f9cc23183a115c0304107810a0b8c03f84f12412) (ReplayFast.packedGroup 6 0x6546c9407d800e36d46a580eb019e47c2003c55d0ace046472c85631cae01f46a580071ca6106c4258d92800f394c20d813d1b26133c2698e51033a33740c2808908b602843ba877f0f0220140b484a10952393c23a8bc7000e0f0c87e8e5a85db020411284010786325203ec1191b26396409b80f10ace394c08587890f1e1e043bd85631cae106c3af84cf09a639440b48e4f08ae2f3c66e80db24aa07f403e83de82d347bc8228d1903fa498a08cc1190312352a08cc55d1cb2159c72981691a3204dc075811882d3159c729818b037e337423a8189030a352c09b80eb02d2394420782ed031e3962176c45b09424e340854169831606fc24a81691c9e10842b3818f08d648ea0c3c5631cad05a60c48d4b01d604dc2b38e5302d2062c66e83e70aba39620b4c475037e34642ae8e59023303ec88c926881f7062c66e40f39b6a03cc2af80fb1cae393c0c3800f0d3239446a584d3051103ce079857c81f700ec6da8139009239642af8e57082e03ec68c80c1245607947e092511a961e8c3d284d3044a1a744098e5119ba3f2c02a842301be06447928d931c7a0c8c8fe40fb8abe395c6da92a3091e364c27591b719b903ce6da81391cb2394c81387a10f461e547dd878b01e6364c07d8d1924d233740c881971a96390c07588e1235e470415d82c305d238f46fc815d067103ee09c8e59204e1e8c7dd81d501f644241118cdc81f713740ea81391cb2409c3d38803019e11d4250845b0b1103ce6da81391cb2394c06781610bbe47f40798cdd0a16142408c8d1901f6473a08cc0cf22ca47f437b84cf01e204e481387a30f6a1e843cf878109f231ac633921b0116341472884d502ce19741288475084a4114200880b100e0a8c72783c31082216422b84150b1e0f6a07dc2e90232077c72682ed05e6057470a823f068103ce6da81391cb2157c72990270f421e7c6c980cf23fa177c66e87a7009204640b4929501f6346426e84c9044a0d4c2a285370a8628d40798a3886a70ba488481df245e0bb20c3c5410a7a14d42678c6d0ace36d40a3835300be107c208830703ca396c7288d710f4201541e384ef09d20a248b28795254a122c2328d4b1b26048470a849101ee0ba417781871c7a24bc5ee43538ace36d41a98cdd221234640608fc086a7159c1a98db48d331a6466e81911b26003c72884110d3f134c4254699828e031c27581e51b261e8c9518fbb09e727a468c44eb9cb2051c06381e50f461a74727878b0f421e5401a929d24ba352c22984eb1ae203c48b2911b099e003c72844eb98da307c07a814b060e1a7c27584f30d311a7e0a580f5028e07943d28c71025a39340ed80ff1a3249441458e15194e38f49398c4721fe396a34ec41711891a662588116841b0aec10644dd8836103c20a8e571ca2393c24b84dd20891a5606780c70182394c66e925b1a310c1e20b84111c9e39441e3911285fb31b40a38145027204fc72b8e3d1ae2352c83f80f525e60c1c17e86b309b6100a2edcb430a422d4a03ec06900fa01fc68343df826e03ac3db810b044a1e3c3c9894f19521fb440b8e5b1c9e0f7c2ed8fca8b0b354c6a28d531a850f861f0825506e205dc7bd8835040e02b42978585209e045c9008473096a42d22c2c37104aa20d41f082070b0a15a48aa458583d60dc412a8835211e3dea15ccd531ddd05de15c817720d10f86056837104aa430c1b8874f1e92095441a8f7b048602b4030852f03d2333c0db83e10b091a4625d907c8c9701b494945df88b649722d7cd1505de33fa2a8c55106620ef21f9c3f30ba24372240d069108a3b8223ecef71db20d947ac416b86ca09440b5869d0d4222746e743338e2a21ea17cc0c1019e1202152c14507720e147bb887f0d061f54440882911061fec3df843d06ca208432c8f690c0607943d087a50ee61f3c17c847d27f23fec5248f430d3e1a9c152822b042e0ccc1fa83f30b5a3f0438342f9828a07943d388030f4a1fac3e787a10ee60ee41c28f7710fe1a0c3b087d511021f24441883110761efca01865906ca180c17c93f91ff629247a1862d0d4e0a941158217095216bc2e8833285f305141dc8fff081e12a43168f3d101a189c34d86a10472177c19983f50b5a459417c41638c96058c9858b0724ea2c020b1c64b160a14c41ba81628c972b1c98d8a6115fa0d8c377872e8c830f4424646278da21b948b94621863a0da436c920d077617e48bd87e28c3f1f543b086ab149113de154901c855b0ab427b461d8dde3d5c2608f1c8c2f1c0490f46158daa0cac38545a583fa032c2c4d1cf19b90a2609e910c84ff162413f90830a5214bc2a1851f14460a2430a89f8851327c44fe8a0d06ca2fd431a85a484ff147c29785290c2e09fc1b4828907160abc43f87610c3a3d3c57e9055160d18761ce8723046718d411986a314c50a261ec8b4b0c3a2db47e68b1c84ff14a4297871f0a3e0b6c4368ed9051209fc958461d96823f5c58546178e3e187430b83651be62b7c5638ae32111187638f82db10da3b6477b828907161cf43038ae28c2f0e2c14441b1a5e606c22c4c5570b1117861b48d40813716242f0809a8b13026c29f85290a5e151c2c48a1a8c2b3f5c50c461187a217c631e840885ef026c17b85e18a62161e2a38a2485ef026c2c385470a7e14bc2f0837906d20bdc4fc45e186f2)) (q (ReplayFast.packedGroup 6 0x33fc09c809d014234446e9858b01b233346d293d919ea03ec69383c501fa08b402e8d3308b203cc69540fd80aa34a4693840d00a2441467f40fb80aa34a40298d1501fe167c699822d08263bbc229864a81b302846888263076e001a050c0a119ea02749ec40a180a63454028817119fd02760298d1500a233fc04e8cf501423694066800704c605c468840a18576014467f809d19ea23843c7877b0f1600dc09c80551a52014c68a802501fe385c69980a11a2203643b4911700a63454114800704c63334079858481b301546948025081a059a050c2bb00a233fc04e8cf511c21e3c3d8805321a2345204ec2bb00a233fc09c801d1a42015469480531a2a009403682d51a2202740508ccd21a21b7c3d7840d0ef2349c13c80a4814302740298d15003a348416a8d11044e00e40288cff02720154694802501fe0364695846701410366207925081430284693409d803a348416a8d110576015469480531a2a014467f8da51a1e064468080f121a21eac3ca911b0abe34ba00ec05300a233fc2d7813102d2007407d8cf4803b06146668035026201546948069004a01ac036811f1a1a027406c8413081a103c6998d271a560f9488b924508a634442c5801d01f90366098805300a2345467f813b01b203c41da8d010326348a08fcccd0262014c02885af1a2a08ac67f813b01fe062468080f1023e1e542b385631a5634bc20d8598830b06740d481851a1905a60b48d11030e09b41318d2303370ecc00341878576008c0b48d110262014c02885af1a2a08ac67f813b00aa34a407f8ccd006a061c67a89dd057e1e6c6918261000e03245e98b89081a34cc94f8d26830f0aec9ec4185876a348a0b4c13100a233fc16082bd19ea348c0cf81a9032634346d291651a01059e88b8d268263014467f80551a52134c69784cf114503f60298d1500a233fc033806b0b5e03f467a93d9057608043d78779141e046614d800681fb0b0407dd0c713b903ce1128229000e0394345829a81b308ac1778900817b02f415180d9076a3d0c7f7885a81b30bbc05ec13921dd02ce0f6821c8143013401d840d24a1012e0a3841f24a1001e0038d710096028472b81431a9603d40a48e3d028e36d489d819d033e09ba050c04b000e35c463685631b6a051409f8e3d1a9603d4050804b0ac636d40a28e3d000e35c409f8d4b01ea31bc79682d31b510286273807d89b60b3a025c0071ae2012c72b807d242a364a03ec04b1cae157c03e80a11b6a012c72b8e59000e35c472980cf0bbe409c2708cdd0f461e9c3da8803016611d406c81dd03b6393468c8c4b245a411414580310786393c70a8457017a10541ed85b90952176472d40d988ea05440969109005e48b462540b380fa02846da8e591ca6409c3d087810bbe337406780071ae2341468c81db239d02860c3804b800e35c40258d4b014206246c9807d1cb22efc2b384cf1ca6106c0ce84fb19ba204422d818524d9028627c807d000e35c46da857d0d2a0c1c0e980071ae2012c6a58c1f029603d4979854903b6393468c828b1c2a0c0c13d409188620902025c4f900fa001c6b880a1029e012c6da857d0d2a0c1c8f88fc101da0242025c0071ae202840a7803718da159c0e3812b1ca6106c0598d93253a03b48fd878b099e4604098802d0606385402585a50ede172c1138e5b0d6e37e2059c5671ca6001c6b881c7014230d406c853d01f5028671e80a1253a364c07980b281f706fc0fe40f3821e0afc0c68e4281b3001c6b8835f099e06f40a680fd00fa39642b392710a7a394c0df8c4b157e116c07d40b3814238f403e803709f2001c6b88db50afa4b0434a8307021e00240f292510f4a0cb486c40a1800e35c43c587a3014236d434a81e4814338f40508cdd0f26205c92c8e5b0f1e1ec40038d71029a036c0598431137209041238e151bf20b0486840b38166001c6b8814d1c7a028466e8793102e496472d878f100600dc6368e530836071c27d84cf06be46040988d93005e036407f84c90dc2311c185859d061a10d206cc0071ae2071c03e8e59221249540d184751ca2390c250804d190e36dc2298e4f243a311a059c0a119ba001c6b885671ca607f40e391ce81431e2c3d180a101b2031c05940d983ca02ce2b38db481431e4c40b878f0ef613e403e8e59000e35c4729857d0836116c0a684fb179e024626787e680fb14c403e8db50ae615bc0c781e7034a06840d38e5719ba352c0c281431b26390c66e80910f1a4d7406c82bb058638f41f68df9048a450c10640918ef2472203ec07d05fa02846c9819919ba031c0f287a31f7613cc03e80a11b26001c6b8809121c242b429e80ba814301f417e91a919ba02ac05380a101663462050c07d05fa46a466e81ab1a9602ac07681af1c86001c6b880510182022c77d81e5057e0b0c3d08e3d1bf21e7c0a7824502ce020c1a38e4d10460c04280809a80fb001c6b8807d039a364c0508d4b027e03cc0d791a919b903ce0038d7100fa07646d440a1800e35c403e81d9035a36a203ec07d1b2602840d5855719ba4dec72b40a180fa078c265407d800e35c40cd81cf1b51001e00380f300fa1564729407d80fa001c07981ab19ba01f40038db5019e04e40f287a10f461e547dd81192472028472784532476394400380f3032a155c6c98da71cad046600380f30112) (ReplayFast.packedGroup 6 0x3e4444088290ab6015402780430a8a16a44608317030d010e08d81bd02fa046c00f80231f22220441488830ff6194c37685690ab601a402a8045009e01ac0c388911296238c36a834305b20cac99481a71dba010c2e8813d1182494429d82f9087a26520c3c75711ba0cac812888f133505f608d801f00463e444408829110620ec37685610ab605f40d785cf037a06fc0c38867265223320c3c05500a24ca40c388d6837f173c7c888811052220c41d805300a2252c47193ef0daa4fdc4c58b4f11fe0c6c70c87030d960a0a0dec55b224e25ca0d7c949137a06bc447899e835f01540288b8d030e261a0bec545117a14f42a2853708ea01ac00f85ab004601b433585f502363e4444188311076194c2b0855b27c6173c14a8ac50cee17fc317862b02fa262c447897e82fb103c0be80c509421ffc3f48527206a22d20bec04f00a233f42698d2c8237008c38f8737164a007c0118f91023605f449e85370a7a26144be8f891e9e24b20bec11b003e008c329817d152224f429b8545116905f608d817d0a6e4184491417d8236156c0be8437035e3e5c49141af80aa013c8a7896682fb133c011873702fa155445d8f89113505f608d801f00463e4443f8f650ad201142a2888b1292248c49f86d1098246145648161053a4f54834837f25de24140b388cc8237007c0118f9110fe3d94440880911061fec32986ed02fa3da421e81af10ce13041fa8517230a135c30e8483083a03c409e80c5095220043cc8927023506be4b7817d087a1b4400f802300a601440d788d5037a0c6c190895107f623aa0decf91110220a4329902510c21724276895c835f01a403582bb06861b4400f80231f22220441487c311061fec32986ed0ad20154022804f05b20da41959329034e3b7402185d1027a0be416b87b700720b2a0bec9570a762292011c02312f61d4c2a388c08047007c011856902fa1d242a185470a7e25bc03585ab00da17d44b386d100aa173c456889f07ea0a346f083af1d4505f638f875900471d544bd401f835e007c3aa897b0eae01540298023030a4f9c2e4817d1292252c47486d11ee2434c95c417d8a8a2292011c943135a26c429b853d1f121b444c789811f9a24c200fc1af0ab60154029804f00d601b40de915d003e25344e185370a7a10fc3338997131a24dc95685c30bee3f5c48189c70b7e1f84490401f8ab6015402981cd003e25244de8667037e170a00fc021003e008c012817d128a151445d417d8dca156c02a8053009e4f2c4408829039e10fc4a58645251a233499485c90baa4d2c2e2894111d21ac40be836121cd073e9e588831062156c0e7894b124618bc98985d5111e25020e7d3cb110620c402a80530a7a199c2e185c9039e058c49a41cf8c5e0a545bc41cda2ba3df20dec55b00aa013c4a189a9135a150c2d489b50dca4f2c4408829037a3df44d841bd837a0c5c99488da835f06bc4b041bd8eae26a42ea888f133106be2b485610ab60154029915d035e07342e481bd0eae061432f85e30b8e1b040e786e312f61b4432c916f10c2220443f832b06421d8447a88c91ffe18c41b08bde839f271c47f89a30cb20c846af41bd8ab615842b481af039a4574035806d037a1d620e6d15d00d2019c02a8053009e01ac9a585c50b864f9c1a0829b0d62183c3ac873506ea2a8c1cf8d13075a342468b87051cd211e468d41af8ab6015402981af137a1d5c0df85c50d6241720dfc06b00da06f644785f6835f45744e1805500a61c7c3ac818527ce23ec2f18f71133e21fc36b8631120e1d843928915117a0da496e8a78835b1b444b941a780d20154027805100d60aec19583431aee35d423c8cf8830f164482e418580aa014c32f92ac823319ac033806b052a04620b8c6e522ee16f2050c2a30dea028483c416986420c7453c416786561b4437483650d061f8c431855107760ef49948edd019a107c77c413186ca4cfc1dd86a112b21f8a097c56d05ed047e29d83ec81fb269c26f40fb934e2a6a079c7d91106181a06cd3110741028e11a82390ce502862e48dd6813b18c45cd407d864e0ca492f405d81ea04bc955807c803b0174691801d1a4202746158cf4813b014467f801d1a4201a4035809d05d247dc15d8342813b0074690806900d60d0202ec0a306ca028402e8d0d013a062c780890881470174686809d01420694773897281430174686809d0316067467a81a506c2007469080531a2a014467f806902e234446e9870d0142028c432891c81470d6c83482fb067102861b488d4813b02749ec8ccd00ba343404e81a11a620284693845d031234046c8801d1a42014c68a82bb05aa028c68840a180ba343404e81891a023644666801d1a42014c68a802500da028415d82d51a220f9422980a281434f6404ec361003a348402a8d2900a634540288cff00d2008c67a81711a2202740508dd3253e3bfc69985ad06724d2c46d836913610286012806d07d233d40288cff00a634540b88d11003a34841668361212502760288cff00a634540b8805d1a1a027415d80a0813b014467f80531a2a05c4688809d1ba5028602a8d291a4e10340288cff026e333400e88e10f121e3c3c987f10ef61fb440b85850aee34bc2698c5b09fa0fbc18f83dc813b349c0288cff026e03ac02a8d290b163174085405d80aa34a40298d1500a2))) (q (q (ReplayFast.packedGroup 6 0xc08c8966802f0a540034003803e005c0478003003a008422980231fc61bec37e8043008a152c08d404591d20e3448240439fc6009636090aa804701a4033806b00da008c7d0838b1185008e0278055004a453c22480430046248432d88990a9e2a444854023804a01a4033806b00da0e1446189c30a9e3f5c4c64021803a023c0108023004b0e2c4a640239f120e2c49b402180423e242a9889a8043023c49e401d811e005c335801f00aa0094027806d003a3a9c752840f008a3574011845300420f947504045808a0aec00b801f1d4e0154752840f009e007406280511b06023c33588e105d61e3a022c017003e3a9c04793d91aba0154752840f009e0074062866b1f3201446c1878d2241008e06284a30ffa1ffc3c08fbb1a0a499c6cd819119d1008622b84591d5e06ac6744003811e005c00f806900aa014c0228021009e014400e80030c72426485b81171ba6008c6c18ea71c423a946ae8e03018a103c0758137015d008e0018023071604ea001c0bd1296013c02a848512d6007475380c500aa3a940298e2100a2360c035818711fe061460b89b10426000c7559247232e05f483283770552424c3818492830f014c71080511b0601a403582e90682285209dc06900ce01ac03683870706240c4909057118502f61c3838b138e06b4460408f802e007c0c3804f003a01541458ea708f23a92011d0b700d601b48ae85f317a9005e00f806b00da023c011813b034e457400b894b17aa42dc2f94017811e008c09d81a7003e005c46089bd264e02f447f41ada64e23fa0d3c9c7002e25320c3c04f003a01540298e2508f238a209dc08f027601a4033806b00da230c04780230276072c0eb8541009e007c4a680552072343c4e186d111261c3c0298051131a1ba429d89971fae130449b901b09f2061c6598d851c4a367426a91fd05e2201a0c3c04f003e343c00e8053008a014423c83f11b0e38a46cf813923fa0844928413b8a8e229205ec04f003a01a402a806b05d20d0419081ae8047023c00f8055009e3e248a78449017a008c2a6811b8aa6046a011cf8900d2019c035806d138624dc4cb8fd70046263205ec04f00aa1214035806d017a42dc4bd915d0be502f64e385531181023e00f808f06fe3e240278055229e112405e896f216625cc4958f4f12ad02f60278055090a198c2d4805300d601b485b85f30b8e1ac481d408f811e24f400bc01f0c72426485b8dd300da00941f4802100d2045c027801d00aa014c0228051002e031423c8c491b0a389475b8e07026e03ac20a80af844e1dba00bc0af004a01b41f48dd31d7a005c70440af809e0074034805500d601b40c2865f0bca0cfc28281af039a3b3200bc0551d8a013c00e805300d601b42f98ed1037a005a047c01f009e00741bf805300a201ac036893d1eee220c440887f107620a405e8187015e04ec4d1808f08f2361c71482ef11fe06142f981ad1361023e02a805300a2023c42488ff030a26c209dc6e50cb21c4400f804f003a0dfc02a805300a201ac036813b034e17242f98dff030a197c2f281cd08f232cc04788f50c6206fa0e6c05500a601447628d871c52134c20541a78cb21c44027801d00aa014c9f389990afe18c40df8ec51c5211ec0d341bf809e007402a805308f211dc71281a7850e0cf209dc83b003e013c00e805500a60114028806b00da16ac1f990190be630f409d81ad111a069c0de8ec5018a0c943b587790f66007c027801d00aa3b1406280531c4a1a5c0ff8bb504c627a467641bd88f216b471441a7834e43720d6c5cd1092069e23c8ed0815f007c05e818706fe3ddc43f8761110620cc4de899f1ffe069c05789ac834f0d8418d805500a64f9c32f85c70b921b0497481fb057a0b7c53c418786fe3ddc43f8761110220a432c804f003a01a402a806b035e061c4de81a7135a06141a041a7933e1b5c318806900d601b42d586ed0be61a5c98a8b59122a0e5445e418786fe01a402a80530dca069c36888610b921a5c30993e705264c545c182fb06ca061c8128911072a22e20c3c99915ae414415a851f1f2e061a0d3c05500a6268c4fa90250b924f9c4d840bd803e02f44de81bd035a069a0dec31b06420cac47f939111c502f600f916b017a26b436881a706360c8419588f72722236a0d3c659009e0074034805510c206bc2e4869709da3e2a05ec37f1eee221c3b28659003e013c00e80550dda02f405781af117a01a4035834306fe0d041ca891506ca21f44af83bb0a3e18d41499351126502be00f804f00aa007445e81cb2072075c05786ed0cb20dfc1da81a72092257c36c89151e0229e20d3c3b9117a1bb41bf86010c6a1d04499821520c223ec4c98395054a245205ec37f1eee22044148883003e013c00e806900aa01ac0d385c90d2e13b41498343017a06be73c84791ced02f6027801d015e015402880530b9230f42e9837f07e61964022813b06420cac44b88891192072c1ca84c9207224243cd80bd2805069e00f83f30da21bb42c0883b0cb2013c00e870921ba37fc42b9019029211e4994801f009e00740298045015e0a1c60686df1152382415c826319dd061e4c78521126105f6034806b06820d0c10f84b0823722b445e889b1fae22d2021c99707222432011c54f1185007e08d817d003e2d7c3ab89bc803f046c0be801f0046) (ReplayFast.packedGroup 6 0x1a4a0090c8800b14c44478039043a0704335817704aa045c05580a706fa49f487886b10d72417c0b9938b025a3d7c17381fb205a06b40c8818b06fe1b3c0db8121062a155411681ed09e2193400285c9171e220c4408833106220a42ca8671049e29949a18b33180a29aa0f6c2e7045a07b42e484f10b8907b60fd8b790b36214437288270b2a28f2090c3eb05ce07ec2d582e906fe19ac18d91b1048a0d0c1808f371e464b3c25e813513f600c40f685c50832129493584cf171e220c41982170242096c1368e111f8236ca136c5dd0bb22d42090cd37024234d212dc0371af213246b7881509f5085e20c824f19ee096c11b84c90ed620543dc821709f6389a12dc64d108616ec5a8424f8cda19bc421859516a104b685a8e1b1e62110c7c59191062a0ff40964117807205dc0e0866b06fa1c5c54090b5022e44ac12a864704ee090c00f80e10a6206ea116c62f0139089e20c8c73094a23b4685801118ea0b5c6f441b7807214c4153905e813319a404c840881e74cb40db4039807203cc56f81098a621d4c38640f380720704298870d0ea629f495e8b668073089c56d8227070a29e41b1837d0a6243c436782a1038219343238b8f069603cc440887f110e058441887c30faa1d945f9824f0c0200e408481b503ce288a01cc2c705920c9c19481fb007209c414986730cea0efc20e80cf12da4942113c1c124ea07045d48ad5257a29ca0e0c22716be14c4893870d0382096c298908d0459096e53b831915b108b6510822786fa14ca105c2b108d20c540f8805484130cd41048bc4837f1c0c258409d813a2b1c0508b0906e609543238ef116160e2c02181bf1602428458341bf813a2b1c050930b16110276778809d1615028602181bf14c20da47788b0b0716189c5834043960a010c330820b16061d541138ac7070608b455280a106422c1a116c7550cc20e6c4fc4227960a010c3aa8855154a18f41138ddf14c1089e0218b050a7e2bf43aa820b16060a7c18e8ff70b6617247f38af68087082c581865716161bb41c582271612010c7a58ac711021f2412d8a61172e08b4552425b84162c2c1138b0900862b1c58186570dda0e2c7a582ab0d460db4580882f160d089e585838b04162c0c04e8ac71eda22043e4825b14c22e5c1138aa484b72c2c04e8ac725ba27e2105cb05037e096c585809d158e2c1c372820b14c2197c958838b11021f2441493290b9241ec10789f91fe6433c552425b8a7e082e78a8a6102c62c2457e863f158e082c116d0cf13f1082e530816316122bf431f8ac70cbe17c431e8737154a0e24310829306e24b5c9c5812904761b0447c403d8cbe12e401e41bf93f206fc2a38b0a837f027496e8ac6813b0274581820b1612010e5cd862d0c62010a04ec1bf013a2c1c2e685cf00872c040218b0484172c1c1c2820b0c0606fc04e85c90dca1cbc958910314c2220c356829d02ca058c1bd84c307fe04bc57b86af121e147c314873484170d8c98d8a60837f4d9c583409d960e1b94414932914c206fc0218b0104160274584420b960e20a4372932914c22fe40dfcb07160a14b498d8b0880870e140df86cf02ca1b6c5308b09160e0d8c02141bf868a1cdc0df8b03045a1d6a0dfc385068a1cdc37686531eda21fc3ea876104b62c24341887d10d227e4530851f02c2079c1bb84ed041606dc0da85e909ca02ac0df8bc484b721fc3ea8bf924262982116c70109c9089e82b89f8825f089c0978b48844f0df410f8ad3045a04bc5a4912714e22d1c1b182a1044e4f145a54227825e2d2411686470e662d1c8938a71043e2b4c3a892bd168904be10f812f089613d45a5412f88962d2c0978a7104b618d41138afe84b7087c5cd8ad284830d9430f422d968e112c5a5821f15a6147c32d86e510fa14c45a4420d9aaa083490742298cc217c210fc21f219e286a10fca1b08962d2c10f84f4844f06bc569871509562c84056852f224e0ddc0478b49168608a42bf8631044e2d147bf8597086e20b41289074844f14bc89381af15a62d2431689530706175c84e822684531b5c36c82279686023c53841af835e087210fc25515564e544b881731f4208745a58a7120d20dfc57f86f10d72196c10f8b490a62417210fc6d90c6a2e52097c3690db2286c8678ad3070a0a8452286e5168d048609c8fbf0241000e001812e843b000c1f0409b8006026a094c0030251084e001827e8423000c15b420d800631020c0c0030301080600185ea83ff000c9eb41fd80060a5a0ecc003260d074e0018d06839f000c59a4061800601820e6c0031231002e001800a8397000c28e41bf8006207a0dec0031721011e0018046835f000c38941ad8006096a0d5c0032189069e0018498830f000c1594185800618da0bec003150d04ee00187848237000c25b4119800621c205ec003138902be00189ba811f000c4d74083800626aa036c003134101ae001844e80cb000c032406980062642033c00309890156001898280a7000c4bb40518006211a027c003088d01160018f248067000c019401f8006020a00ec0030cc21e12001c00312a2150445240038006157c2b28559003a229429d8045009e25cc00f8956809f000c25a89670006159408c4045800615642b2870c80870a84011c6e514890086377850e803f1484495401d80aa014435d4003803e)) (q (ReplayFast.packedGroup 6 0x3a4401d83c501f6385c00a85ab0166387a039c0271b0204f4022805f1d2a038c0a982811c3e024474f841f046e060c017405f811201140d0805f1d32106c67380cb1d3a116c24d80731b3248d43bf8805094211d40138d810ef21e64078806f22363a448228473013902262b1804480df01142b1806e80e70624022407183123662037c0271b0201140c48d9901e2017c6738e99099e01c43cb8fbb0112159c2ae8e95246e3a7202fc19d0089015e0078e8c808b009c6c08dd10272012402b8e9900be3664026916523fa079426784d305d21e8c3d287a71d2201a47dd87b510263a742be800f08463a3420b8fcb117e47b41918ce7044a399c06f804480bf06546e8804d00ae009c6c081390afa4a8c69181e50f463eec0c889e919cd015e02b8e8d085637440268157004e360402f81171b31017e02b8e8d0856055c282855f1d2a155c74e819119ce116c6e8804d099e017a02bcdd1009a009c6c08057099e45946cc819100dd015e2af8e950aae3a7422b84151ba201340ab80271b0204e403781e5228a28043d187a7044a1ed4401936d011a3a441e2847907b6348c2ec805680df157c74a8dd1009a339c0138d81027207943d18fbb23b1017e0138d81027207948b2811d1b3206446734059884a04249e9405781a610cc74f404d819e3a5406680c70182390c67382171a4500be0ce8ce6804f01642b18059009a009c0e08ce6804f013401780271d2100be02c814d038e49549388d23005e0314113402780ae3a3402c80271cce01cc0d2819d1b32356474c8e9d0292321c05a405780b2071c0138e6700e601340d2819d1b3235640768e9900ae390c94e8793102e05342b38e95018a49646918e9f085a35b202bcd5900ae017c06180d11a463a5442f848f276d013674c805900de339c0ce80731b32356407680271cce052406b8e91009a10443b782350462390c1318dfc81af01cc6cc80ed00b2036c0138e670292053492a81ad01fe1dbc1128239129e3a7a037c0271cce3a640a480731b3201640a681c700de3a4427881ad24e22efc01780e91ab2444c74a817108b23a340f681210edd01be0398d99006a009c7338e99029201640a681c70202324c026841100de13243c780d7253a356206bd2f3045a41fa037c0731b3202240138e6700b2053411a82390242390c74f806f00da3a52039c02700b20d7c90a8189099e13c4748818b19ce01cc6918087017e3a64208804d1ab200dc7338c370ace0b5c74a812100dd009e02c81c7192604ac35c80d71c3e03640138e8881b3071c4118301038a14fc06c40d7860608fc8bf87cc804f009c12940d5818a02d62b38e94804f01640e380d5004e460409390cc80df3214746402780b201cc0e38c9302561ac40a681010aba14f488493b70372009c167405984b601648728c2d1d12035c748806f1a460a141458e431c3e0924181917f194d01be24b81db221206c202cc0d71d22096c6e8823d1cce051407a8e99035a054424b81db23de02d488492f31d1a3a54673806f00b221aa0a8c0d71d2203d474c81ad1ba2096c11e80ff00de31c46e040f581ae3a4412d830881af070c73381f1242a366407a8d591ba204fc0a8823d1df607947fe87a10f4a1e0461c855f1d3e3a5421982472436007c1dc8d2301ae390a0e1c1f1242a366407a8d591ba204fc01b815104b608f40f287a10f4e1e042af923f1d2a3a7c90d87cb1c2e08dc69182251c3e390c60c83030fdd03d612d80f518e2070c7448d230ece329c12741f184b607c49798c711c26076c7448d230516387c181876683e33a642088dd1009a096c11e8d5900de43945d18d9880df35640378e988243399c118812080df374401b8e670772390c0a381f109923ebc3c7806e83e3399c11582311c3e37f40f892191b8104860908dfc84b7138474c84f11d2210446e884cf047a3f02129c28b1a45093e1458e1e847b033c06380c11d2a339c92d8d22845b06fc79641ad883606b4113d1131d29085e649825f04d611fc8db41219cce324c11582350472387c72181211d3d07b602680ff23de3a420e0c0cb017e3a5469181b7839238720d6c411082e3a441e38e8c82e317bc88a4163825e14845ad412d8e0a31fa090d117005e097208bd24d22c9042637f850481f7446c3ce80fa81fb4a9401885b881f7134c48f406584960192029c23d00a503be1b4932920563b7a055c0fd01f5029e07780ed0a2502660028b6881030dc496c40698aae026a01cc2532639001698d800480230bfc5e24005821207040db8039043a0df43238531111e49f41bf800500224b5c149822d171e220c4188b2316f10046002803906fa14c4878905f022e08740c5927d06fe1b3c0e0888f036e07ec008866b0bda2c8c29e81630c5e2e3c4418881106620c4414859516f22d4437293450e11004601c853120be05cc44781c1000a28ec1be86470a62223c0e0866b000a17b401c81ad043a045c05590f120be02640188ce5010212f40c582631e46064493e837f0d9e06dc03484f902e229e4008845080d300e429881c10c8e0df410e811720be062c33580ab21e206b400280990062339404084bd111e3c8c1f5817303220b9c2aa84cf04c617b48168226800b00e41be853121e21ae49c5905f02e61ac44478647022e029c055825502ee07043358717025a3d7c17380050c2e) (ReplayFast.packedGroup 6 0x4bc51193351fae0272013c43d07ea2f8c8c240098a8e009c004831b136e14fc97985b700b9009e01380091f022e9a004c5690a7e151c2b285610056025c01387550ab601ec02a80b924121b1401a800922560dc408b4035a41226dc6fd8079006a06440c981e5231e34e466f87a304363eec1118d1e806b00d406e8dea806b039c0cb81168013482436289b71bf6007c1128035016a344c1d68b81083600dc8f8800924a102d600f82251ab6092c4fd86c51bf6079405a87a51a7a22843b640358d8a37ec0c88193231e34e41d3811719be3c9c20d803513f6494205cd0b5022e02e40c9815e817314fc2a380b880ab151c013807b0a7e02e404b8547004e01546dc8753136e279c06089e1169a274205cd3031ee901ee0138ee08057025c013855b0ac215942a385430a7e26cc41f901f017602e478486c5005601ec8fc8d13112a19e407b810a822f0ea471983ab076238c2085cd8d1aca36ec6ee869f1b7d03de2ef8cda81831d54510409780aa0cec15880272155015607b8055004e42443a1848d097e059438c81030a7215940b0855b012e096401983cb0b4e030207bc17300ab41dc013c0f707320e5c3a38f0102fa009c1b8805481ef0d440bf816107320e5c3a287470eaa1d4c0138055091a12fc351821f013a03c45b28b6115662d4c36986eb07ad03c65dd92d10da22d42060c753144a288c05086d11776087a05acdbd1aee354401d8d1c80ab0cec2ad875313b201543a98a2500d70da44e8405588aa398a027c4db037d00be96e821c803b3e5c0568d4e801b00740178c2f0556003434b81650e3a013c1708427247d013e0ab84270a0900be08582ab005e0654811402f823a05ec155801d0e3a0594213810b023a03dc0278031005e01ac266402f82160074155871d02ca0034213811d009e00c408b825506ae3794078815708060b8c02a802f037a453c2aa405582ae48f4309404f855609541ab8de50e3a059421380f7006602d42268055009e0b8c2aa40b58556003408b825506ae3794078871d02ca109c249815707ee007c5c980c107a6453c35f863d01690476155902282170aac172807780da098c0dd401d811200361558077003a4b74085867f0d0a09541ae800d024d042e09092dd0aca007408e920f1bca07dc25d84b902160e9208ec565024207dc96e801d00ee047421884bb0216026c093806b276104862b282ab0972074c08b812106ba483c1068dac824f12bc2aa401d803a1d2c7c0401d8e3a0594155840300d6059400e871d0556100c03b8661095e184203bc53f25ba049c155825506ba01dc38e81bf002202bc101813080231c740df82ab06ba379400881f9026305ec033412784aa049a090c18911ca0914170407784aa01dc03f82ab02ca1c746f2835d026204842a083a502161c0c00888d90416064423693ba824325c4155807f00ee04c4090812682630aac1ae8de5038a052c46c4127874a379208ec2ab023a0b840ae82e5048a02ba08ec157015e0aac0ab811d024e15d4907824d1b59049e0ab842f024e14fc2824127a5ba0aac1ae8de5031201e40ab811d085e0e94085857503ed04860858e18823b073408bc2491779042e19a8337003d042627681cf20c904066ae82c31c0503ee0a1813d1ac64bcc6c440f599a20b0466c40f19f4e46ec31e84ac81d7148404e40e982b20ce2071c521025d037e1b48759001d03665eb834081af05a42da8a9881ab055499c40d38e362da2061c4570b1a3b42060d319035502fe042857c816b05fc2aa8fe306aa0f4417140b38c7a09da046c1fd27b90226036857c80e71bbc260863310da1ca42fc85ff206901c63aa883880df092c80d81d3015a10b49cb406d8a6201bc2c3806f00da0e3a037c06d0ab601c41ec806f0a5e02747e68af080e3151c29f821280df14a4097406d8a5204bc298855b00da14f42a2821300de1b943778b6a80df01b429e855b0a8a084c2988a2f00de147c2608fab0ec62214958406f80da14f42ad8545042614c42978a0680db14c40368a2500da14c429785410a3e0cbc59f843b0a3e196c81a406d8a5e147c031854101423da458f9055164d018e0fa80a080bf171c87e85c080bb274402cc32b1445015e8b3935f0d2d013614a8130808b052c02e403b818248aa017c4e300b1009e09d821c802b39cc75587051d61003e00a800f009a3742007c02f1d32009c6c0800f09a63a440228d230392495401d404581aa005201dc01519ce032c70e8e94802b0054007c0271b02003c3f98d58802b00bc74c80271b02003c6ac80eb026e012426784d31d22042c3c78015242e47b402b8e94802b009c6c0800f1ab203ac09b810b0f26205c0178e9900c613fc00a8dd1200a0894174832320da399a017c0271b02003c6ac80eb0ac6374402691f0802b009c6c0800f24563562007c04500e2009c6c080f1002a003c0178e8c801f017c74a806f008a009c6c085771d32446c0078e90805f011400a80271b0203c402f8e95005e017c74a8045033a339c0d08e9d08ba038c0378153004e3604024813d2236105c74884230912007c0e082ec802b017c74a8045002a00be2bb8e98802b0054691805f1d2a06dc0224015808a005405f802e802b022c0138d81027a1e6c3cb80f1008a017c74a80e302a601240398e4300da3a7c85f8dfd0486007c21484231d1a)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc015836906c23dcc158838b020e00141198021073a0044157887f0ec20724391401184aa1c740df8011040a019a028c6350a42340a002c0050043009c1b08f7300d50016013836100721cdc7b9848102c20e2c0d7871d0d4603ac01080a1000a023450c4039804e0d8401c92bb035e3dcc240816100a20f640158b4b0e3a28245dd84bf098206fc5a04039804e0da401c8a7d25ba289a028c36914f900e601381af00560da4109805f00124e542a1806d0a7e08a4320833b13aa00e473f8521139900e61b48a7901ae3f5c117403586fe0e248b689c88057009c1b080bc805305fc240402780a200a401385e106ca0d8401a803900aa0184015808a80c30d841b285e1004e00a4028803500720154030852f0115018602a8061017e022e045809c817f082446f80ad023603c45db408b95b618d46818ade80c3079c1d185691d5d01560b2851f010a02b4999802b17ae015403081130c46413c0dc81e702061c0c2aa403986ca12ac04e802900a2009c6f9807510da3b6456f90b315b500d61b28adb006a00e41b2805100521784045808f008e2b544268ad88117027404281788073009c4e0403580da00d401485e106c200e401f80850e9a37b201fc08f0c9202b401f80f28073009c01a85e100a200a401c8085276900e61b088cb0c9202b401c856703b100d62f08361119600a4036808b06c2009c01a806d076a01440148365010a025c1d189db1bb21a242bc8d6713e500d62f08361119601440148027012e00d4042806d074639ba01ac63d015a12d429780348117023c32480ad007e00e4079857b03b10216075812e80eb416c0974051804e0d941c58ade80530d9429d89ec804f0d9436e401b86ca196c00d887d10da1a6c39340258d0621fc1b386071f263bb200dc2510722196c39d401980323b546c5884b1b4500667648f331da900562a380091f3a005433093a50b26009408e8a1f1e061cc4710821513c10056510854700be006400485430a7e00a403a8f9d024e009c07d81eb03d244ac14d82611ab60144134824b1446006c00a8a3b0e62168c37e80f8804f049c00c80090a7e00a4042857d011606cc072912b25e607fc07290b50302356c511830f017d0066013818b003103ee00490bb001e07ac0ed80090a7e00a47ce8a23023a0a6c8958f2f0412092405fc731002900660048f9d0a7e150c013805f03d6063400781db00324e9411087310211022e004853f0052042c05f818b001214fc014810b017e021429c854300ea017c0d1819d001e076c15d80ad03923abc6988ed31b42358c1a3808b01f607e2085c5390a8600247ce86510a7e159c924802702160d8402f81a9143204bc505811713da287c26086f3087a0fd431682510b021cfc1998d6123ee1832085c0090a7e3e749248567010a00a40da92f3015a021429c80091432072435d4027801214fc01480850afa126c2a185470a723e743288161025e282c50f8027143103e60b286b92256356c7c58310803300645894075810a042a02fc547144200242a3821300ea1994853853f03ea150c29c805f035e0dc4007836913a627344e789d51b863ed203ac53f03ea00242a1854700ea00a41b892cd06e206bc0078369052a001c89589bf017e074c0288243144609f455b86d113a6275c4ec820b139d01d62a38a3f0012150c2a38a130a7228cc29f8a2b03ea06bc1b88a03259a3ed46e589e280bf199410985430a721c640b2836f091a0f3c669805f01f208ec03a42138e960092006c36f001907ee18e82c5077607ec1498080841b0ac41ac420b8c9e45f2101d407025d07e6076883d26b903c616893e8800b001407840d3800a034a06fc00501bd035e00280d683ef001423841f5800a161a0b1c00502c502ae00280aa823f001408f41f1800a176a0f6c0051ad5076e00283ec82eb00140ba41cd800a0f320e4c00508a9071e00289e6838b001487b41c3800a3b0a04bc005012d07060028ace837b001459641b7800a246a0d8c005122d06b60028b728357001457441a1800a2bd20cbc0051661064e0028a588307001454d417b800a2a0a0b8c005152505a60028a8c82bf00145b24153800a2aca0a8c00516a505360028b60829700145ad4149800a2cfa09ec00514f504ee0028adc826f0014594405b80b604c653e854713a1016e53c805b14a9047608e8a21024f002400b4121811e287208ec1170cc201c429f8a231432028429c8fd7025d045e0028a2482173f1c865857c820b00140824109821244ac2038f2f09da042a084c00706c236a41d98ddb1ce6056489a840702162e14084410b800a17b47108eb11d4a2dec2d69364820f05ec834408d897e06fa00fc65f003e179c04641058cd6025a07bc4c114dd039e6be8dc523fa365a06cce7f1cf2116c67140c18012289a05dc00916cd02e61958d48816b3e9439e409780121d6203dc377001d01e61b8800e8033423c00c405d8cb20bd2015c0ad06760ddc99980d8801300242a389ed0a8e00ac4f0940b0a8e1d543a98a2507020a8c37583210da20d942fd85111e721f1c3f188631226041c46983bb077a4ae411b80cd083e0b5c42588cf12c501561bb820926661924056811b006b00e40ec402b8012151c4f6853f0a8e00240158035020a1112015c02b006b151c0608a23257a2742015c5390a7e15942a38bb91432) (ReplayFast.packedGroup 6 0xb600486e50dd227dc29f89ee8017002c00ac00913d9002e9b5805106de288c08b806710da3b64002800f275e0302004c1170016002428f801b018100260048055005a00542aa402d80f2002a00ac01509560ddc004800b00aa0d1408b80050182072467d402386ee0aa4018802d055a081497082e5060a133416740158012002c02a8023002a030408b83851596009403b89d4804712ac505800b00aa0d1408b80c1070a00d401289d4802b045c504801113990026004800b8046045c002800f00aa0ddc0bc801506fe002c4ea88af116628a40b38a348017008c0bc801502fe0dfc08b8853213a1f0428f85210c5218b406e85430282048401b80ff001628140b38afc8017045c0058071018e012402c8e7882ff045c002800f06ee27420bcc53f004500ae01581168047289c08b8005001e0ddc511802313a1015608b805502f244a44368ef72425008e15086d9000a0e14011405580aa05e6283806082db045c0028fff1dbe27fa02ac9d1022e00141bb805482b7030400741598a36045a03cc1170056030202fc66b00bd015633580788017002c02a4037806e0152030c06100a901260248054801b003402a414d83f6015200fc01f00a9037e33580de80e301c402a4143869e0152037c06f00a900f601e80548103020402a41418d220152094c12900a904fe0f98054825736bc02a412795d60152090cceb00a904760fe805482374be402a411384e60152087d3bf00a9011e0238054821b406c02a410b834e0152084d32100a9041e98b80548207061402a4101a3060152057c0af00a903ee94c805481f33f9c02a40f39fc20152078c5fd00a903b6344805481d71a1c02a40e98cfa0152072c67b00a90386331805481bb198402a40db8cbe015206bc63d00a9035631d805481971a3402a40c7896a015205fc4af00a902f625d8054816712cc02a40b18d260152053c68f00a9028634b8054813f0cc41948a78812f00245aa408d80122d02045c00914f9021e0048b2a809b0e0c026408580120262041c005039901c6330807080f3025c00740778a4242a43b18faa80ab288404b814d000a003c1bb837114ee2b6402a8541167501560a6863f0a8e2d8a00cc019001d012625a852f0afa4c5c04140418e562d0201dca5d14fe29a41a68a848033006400281168033006402a8ddb076a39cc124804905760584149800506c200ec0c8819505aa33a47578e03018e075469280870162027c32e87790efa1dfc3d787dd0fbe43441b58e2100823d0c0ff87bd01ca3d943ea8ea71e76116c23b86ad0a490106895863d016600f478f403b80f201546ed803b033233a40638d5d027e012415d816d11c100ee6ae801900aa376c1da8e7304920d840dd80dd00ee020c0208eab1b060a24269803b1d4a47d46924077809201546ed82bb00ee01e60e88d8280ef04fc470885d0f161e8c8138ea7085e108c75584d31d49015602a8361003201240c482dd1aba062c0c78eaf057600140e981f71d5e114c0f78eab028637dc0874055809206246ae818f1d5e0aec00285070ac63aac0a1810f0f261f7c291404980aa062402440559bb60ed473980d50093357400c8049057e39cc3bb83610032012403b80548093001409e4019803233a41b08da91bb6001403685671d5e3a9c22d82231bea1dfa00cc08502ca0aec1b08da91bb601e4003800503ce036c2b18eab02b232740ce8d5d034a062c0a18eaf1b364d7407687930fbe149c09585671b063a9c02480d10836115c90b8ea1044a08dc0e78ca900310216002813d00f20d846d48ddb000a0d8c0ce8055031603a4106813a80f3066c7394067800a42f202bcd83200a3572029c38307160682021c5210006398a01bc66b00c200dc2978583008500de24d800b0afa13e4030866b144628642608fd7008600dc2a1852b1416172432a8a1f22d6455201bc66b0086018428384ab0aa9002e0308507001600dc002800f0346014c7bf81c880a7186c41c81c8806f014c67885631da600dc005800701920014007818d033e36846b1923502861de43c6911480a7068c03540378016114c035803702b615dc34b81a3189a07ac1008056806f0d840cf80610a423b4c290843b215e21b440c8d63014e21d43fb845f1f6a1d7a005c1e300c20a4c002800f033e01e40338521215e10ec6b1887510da21e43fb88190eca029c1e0814114460cac0058ed308be3f5c3af400b833e358c01b800b0aee068c76b8ecf189a33c420e842b01960434029878b0b9638b203cc005001e12d407081e903463dfc9cb80650c25019e335804280c7002403c4061822e01845118085141604bc03186350cb2019a042c537025d01ae002800e80cf001489f406180c204ba031c539144d01869c9809c80ab04040074039872e0052015c53d0056141c002803914161f94028c1af039100e650580358a0e00143f281c913da0e1423e802510da27447ff8120805714d4097402790f2221c776402186fe0052008c3850049001601c8369002229e43688055000a009c0d7802b06c202140108ee104220dfc52a905314ed00861b4801114f2008401c8027035e09541b08173006a01444e64055804200e401381af00aa4b740314055804e06bc04e836914f2008400280391ed2294c36885210d010086015821f004d0046013800525be00e2002c039004e)) (q (ReplayFast.packedGroup 6 0x2bb204bc00101d6189487d40958c7e03bc573409182ea057a046d0b3165d021e08f836302f5013e368827510c2218c2fc917a8097072c048830e808f000c0224023865600c437281b703620e2c32d86f9256218540a38881110e20a43b280231809011609d800b027a2ec40184023883e4e02005c12f007e002a00bc43d0a29002e0048541001600242a2802280170024005839d002e49fc047803f008a006c5734045800a00fc39c8726802f00fc002800b0006023c1c98377012a0174743400b800a00fc00580bb217a21b440c8545010e3d042a0808c80170ddc0008005007e1f94023809d05b621d43fb804b00e6079c2ad8001013a0aec6468e931b9a033c6508d57002e3a5c04b84a7100a1ea40f281450272398c6bf800b009e011204bc415081e3a2c91d8e8e8097000423181e7093602fc07580cb0ae215d42308e9b1c7e373474b80c9046e24ec02540958ada026a042c001018e035405380ad226101de08681e700c5014628381c5029101360918110807f00d4000803f009a000c02882a9020607c4071808508a6009c097813b070a42cc390888280a3038c040404d800202740238008807f008428f8035007e0274071800100121514028800306ee009c018813b010204dc03b88df041245bc05788830afa15049fe800b009900fe001800106ee011c01f404191fa00d4071402980520102029c02900a500ee014803a811f00a45a540818052034a03ec029098d01e601480aa80ef00a43f0407580522a8a038c02915c9019e0148b7480c700a42aa406180522b7a02fc02916810176014839e80b31514004400b8ac2002a011c085026e43e40a4400b800205742b1923f1c0a0fdc95381330a0a02842158ca300920d0404e80350aae3134131805902ca043c17482bb0286035c00580a70c32008c078805d02c607c471180c3176901767058e2d16361dc202cc26701410156822813f016611ca000c001001101361bb815309ee0542017c37711bd007e302860b05420d8c1c287db0691000600f80010a8a04f409b8541029214ec0e2815f02ea1ba4026802f027501361b182a10052182404c402f80be026401790cf013a054c59b93c8803f000400f8545026d00c60148098803f000496e801f0a7600a4097843d0276054c04c92fb0de2220c4188055011e05442bf862b2825007e00f82a900024b7409d843d005202641c28f77110620c4018831b02be1fe40a8808f02323e0c04e403185524b7409d937d02a215fc31593f880030134014853b1696000400280311e7a21b440c80590a420274316816b005e2b7a02ccf410a822d0202ad3c90139013600280311e7a21b476c90d7000100c60268001000a007c327805506ee01ac01886d7000a4bbc0478161012e01746e340558c5a1b640b58a5a809b007c000864f000a00bc018c09d052a12742908a10803f14ec09740018a7600a40008b4b073a0e2c00f401788be3f02000c031002e00a4000854515a1000614a8651000a18b41288241070601343de87e3109e028c148828f077e19d433980c5028a10740f292510f4200043ae4017820a005c1c5862d173601ac133829306ee0014313864d03ce18b456684ab013a148439483f9142221d443c841d1a8e1fdc3df88310eca118c14883bb077e028c04f925080a310e421d819680871504004403d86c60014001813a80730014039403781ea338a01ac53b001100b629780ad036500ae1bc87268053151c004402183ce002200fc0050151003e04a84872521000e00192dd0011000e00193950011000e12a801f02fa003c0af821d004e0dc4001400f8052003c0158021271604a4360802d06fe3e840e3402d8cb62e9c37281751e9622043e488290e1217240a9813d005a251c0f6820f01e500b60a9813d128e2e5c1078109029500a6007817502fa00b403a886d1db200a4859400f81320dc412a802d02fa2d2c290801f00072e9c19d80051cc6000c007402d843a0272015c37100be00b406f8255003e057c01a802d0daa2e9c0158ba7006a1b9401686d50c9a017c0be81c300123e841bf810506764e2c39e870b025a0a7443f88590a8205240ee84d11af900d602f8098805b00c453c8175005900c61b8810500d500b612a801f0012064c02f8183043a3e841bf8ba727161fe42d8802b02d205c42e486430d721b0415885a08057210c014c37f1f420022013c20302bd008612a801fa5fe002200acd4d1c59002e06b803d003d002600589d10012035c00a82550e3a002c08b800500420ac40bb821d21560dfc511832b004e038405f810b005243d41dd8293010202c410385c902da40ac6024029822e001400a837102b5009e0048021004e005408b8a2300c20ac4834816121560dfc00583791416289c19580050dca476c05a865910360334430861509821362013c0390029008600a8117000a018c010851900160cec00a8117000a00a41b8821d1696003c0218a088043002c19d8519002a045c004800506e20874007800300c2398c29089df022e1b641c48009000a009c3e2876502990026010800900be289a010c00b02b2045c010862d000a4bc2010c02b0716008408b862d000a1b64894917310ea21e437788310eca22ac453939922ea4bd420e807c8043002c4e84009822e002c00489cb225221b476c89f3005a4ac49ac802113ed) (ReplayFast.packedGroup 5 0x74014838300c100a61c5801d8002000c004853b008e1b64003801d01c202fc25580fb013a0a4c7ed802910da2e2c76c90b30012150459e401d8002000c004853b008e001c15d801d018e43ec09582930052001401587e510f21d949d1801b159900a6004853b008e0aec05d8079217a21e43b293a2803b002429d80470db202747ed886d103218d47d586a5000a421c2a080288033000c00082bb174e0cec00e801900ea39ac0038e71083a01a47378e730ad236e4067803708a602b42548ce10ffe3eec111403785760cec5d38075003a01a47378e73013a00d402280050a420104047887f213500860838504803300642b5809a8033006415d8ba706761594004817303ae01d4739401980320076001805c803300842b28019183e0aec19d8b8704f5006600080bf05762e9c19d800903c2000c03a91b71b2a33846b992c31b7100568598ae6802745e4046400f89821432003c043000e01642e4800f006206f432c80b91679003e00280070b922cf4195804f00bd001e00480010576004c0f3800f0112491c00184cf00b2005400c811b000e335c13d80db01a2017489982e903be0774073823507720cac19490391bc625a477a4019800210cc0f3811d02ae155c5c340158576004c0f3800f0112491c024809d0aae0aec0b781e70112005471b800303ae0074035805300310076133826101b233545368037075e116c618401583ce0072007c00f00b201241e481e70026005400ec1d704f500560098049006a000c007809d0b920aec19d9225029e055417481d700ae014c1c586d91f9a0074033400f801e016402483c90006079c00982bb0676017413d400f8026016402482bb0ab20f240f3800f244a326c000855f05d202f40f3804b03be018a007c0010abe0ba41e4800701d2079c01a809d0b92049400781df00c60c6c17f801501c6009c018865b01222182031c007193e039c1dc8ca501fa35a2007c001024a02f406b81e703c246dc05b800f0366095c202815506250156000807680930004063852f01aa114c00984cf00b243ec83080ad0c46186c220812700de11cc02a814100c6158c049804900ca124c5c38cc9222e04d401b81d7014a29b43bf8fbb100a1e8c24f81e52071004e03e852f002501f62e4809d006a011c36c807d0dde3f34001809480fb00d4023809d0b9202ec00ec6e901dd004e0d780090a76011c26780590576025c0008079017603b407580e50b920074056847300aa044c1ea929f002627ac10c807c812f000404b80090a76011c07680eb01ca133c02c85c9057600740568f7908e60154089836107aa4a7c00989eb04322e9c556804f04ca))) (q (q (ReplayFast.packedGroup 4 0x4f0404740078002006400a8565000e43ec0958293269e004200cc0190006018200cc001000e00542b290fb02560a4c008865b06560e2c5c14011802a159400180bb00324184023801115b5006600980bb013a00d402380190a42009400f4015802a006c00e4015815a005200ec031002602742908035011d006e00e80150036008c009401d802602b400e8023806a009a00fc03515cd0076056801b8036027431a93c08037000c9e380228033014c2908028802b0004009851f000e031c8988100802700242a08013003a00c400a829900e1005600982bb003a01e401886d9001214ec0478015000e01b439580850139004e0048019219e004c01e80090a76007c015804300362b8200fc01f176204ea00fc015007a007c83987e510da3b641c58bf721662b3200fc001000e035c07c401380020054004853b0032001c15d86ef00260d847b980d701f2007c260803700a61abc0414037801214ec15d801906c23dcc619801f800a021c0d5401380020054004853b000e0aec00e801f0052035c07c8013005706ac9e381ac802700ac4368ed90025007e000801d002a001c06b80f900e643e432d81c1003e40d200ec009219e006200ac0090a76000c00e808f0052002429d804705760014015886d1db2214c29d801480530e2c047401d8006) (ReplayFast.packedGroup 3 0xb40b0838b007603dc00b8a668027001c53c86e5000a4b1476f40118002001c0f4801114f2004c0028015021a027476f886d1db24ebc003801102610056003801114f2004c0028015013a3b7c4368ed9275e022a00ac007002229e40098379001a005400080d5018e14bc9f290fb0882061c05686e5000a01fc1c590b310fe1d84392860108de044c14980b5063600640198bd9041e332a00cc1e90099005600380110115004e003813d002300340f48115066e4d4c004400d806a000400981e90022002c0068080802700440028035001601ea008c0070006016a003c03d002600540088007013a00d402385210c6a)) (q (ReplayFast.packedGroup 2 0x40068005013a14bc0638011001629e40988003015a296c23992e314e60f8c08e8112800b0014071800f00723da402c8b1e801f038c857886d103210ec007805e80230004006852f00b2008402a400d800e0044006802f0279004601a800d005e001c098800700260274008800502ae140c0f480030956) (ReplayFast.packedGroup 1 0x1a8043025e001c0048001008e004404e8051006204f40af92dd02760e14859887f1eca00fc7d54001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26770 : (runProg 6 (evenMask 217) (s26770,get4 s26770 0) p26770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h42 h64 h78 h86 h87 h96 h106 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26770 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z888,(R Z4997 u15 15),Z888,Z888⟩,⟨Z1813,Z6218,Z1813,Z1813⟩,⟨(R u53 Z2725 53),Z7535,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3883,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u23 Z1135 23),(R Z5387 u124 124),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R Z2001 u47 47),(R Z6530 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2896,(R Z7732 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z428 65),Z4366,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R (R Z5666 u42 42) u106 106),Z1373,Z1373⟩,⟨(R u112 Z2273 112),(R Z6931 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u121 Z3040 121)⟩,⟨⟨Z637,Z4604,Z637,Z637⟩,⟨(R u32 Z1554 32),(R Z5860 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7256 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u87 87),(R (R (R Z5017 u15 15) u42 42) u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1848 68),Z6334,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R Z7604 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4081 u15 15) u42 42) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1242 57),Z5423,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2052 u48 48),Z6606,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2918 57),(R Z7775 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4420,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1401 32),(R (R Z5709 u42 42) u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2356,(R Z6991 u64 64),Z2356,Z2356⟩,Z3175⟩,⟨⟨(R u78 Z691 78),Z4686,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1602 u96 96),Z5990,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2607,(R Z7394 u64 64),Z2607,Z2607⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5048 u15 15) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z6402,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),Z7650,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4116 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,Z5498,Z1302,Z1302⟩,⟨(R u57 Z2095 57),(R Z6686 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z7814 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4532,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5760 u42 42) u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z7080,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,(R Z3237 u47 47)⟩,⟨⟨Z734,(R Z4727 u124 124),Z734,Z734⟩,⟨(R (R u32 Z1632 32) u64 64),Z6070,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2661,Z7440,Z2661,Z2661⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3858,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1113 86),(R (R Z5353 u42 42) u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1948,Z6474,Z1948,Z1948⟩,⟨(R u117 Z2834 117),Z7692,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4306,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,Z5551,Z1337,Z1337⟩,⟨(R u111 Z2222 111),Z6830,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z599,(R (R Z4572 u42 42) u106 106),Z599,Z599⟩,⟨Z1500,(R (R Z5784 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z7157 u64 64),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,Z3331⟩,⟨⟨Z752,(R (R (R Z4956 u15 15) u42 42) u106 106),Z752,Z752⟩,⟨Z1744,Z6142,Z1744,Z1744⟩,⟨Z2692,Z7472,Z2692,Z2692⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z901 86),(R Z5001 u15 15),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1817,Z6262,Z1817,Z1817⟩,⟨(R u53 Z2732 53),(R Z7556 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3910,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u23 Z1143 23),Z5404,(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R u111 Z2008 111),Z6546,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2903,(R Z7740 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z440,(R (R Z4384 u42 42) u106 106),Z440,Z440⟩,⟨Z1381,(R (R Z5670 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2302,Z6937,Z2302,Z2302⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z679 78),Z4614,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1560 32),Z5868,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7289 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z5021 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z6354,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,(R Z7622 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z263 78),(R Z4086 u15 15),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1265 121),(R Z5461 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2056 u48 48),(R Z6626 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2926 57),Z7787,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z538,(R (R Z4475 u42 42) u106 106),Z538,Z538⟩,⟨(R u32 Z1406 32),(R (R Z5715 u42 42) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z7021 u64 64),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z695 78),Z4696,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1608 32),Z6010,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2611,Z7424,Z2611,Z2611⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3808,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5053 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1911 117),Z6418,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7656,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4256,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,Z5530,Z1313,Z1313⟩,⟨(R u121 Z2126 121),Z6716,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),(R Z7832 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4544 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,(R (R Z5766 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u111 Z2439 111),Z7112,(R u111 Z2439 111),(R u111 Z2439 111)⟩,(R u111 Z3247 111)⟩,⟨⟨(R u111 Z740 111),(R Z4937 u15 15),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u65 Z1692 65),Z6082,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z7447,Z2666,Z2666⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1117 86),Z5365,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1971,(R Z6490 u64 64),Z1971,Z1971⟩,⟨(R Z2857 u87 87),Z7698,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨Z387,Z4328,Z387,Z387⟩,⟨Z1341,Z5564,Z1341,Z1341⟩,⟨(R u111 Z2226 111),(R Z6855 u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4577 u42 42) u106 106) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1513 32),(R (R Z5788 u42 42) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 (R u111 Z2490 111) 112),(R Z7201 u64 64),(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,Z3351⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4965 u15 15),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R Z1762 u106 106),Z6154,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2704,Z7481,Z2704,Z2704⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u23 Z922 23),(R Z5007 u15 15),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u4 Z1827 4),Z6302,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z7573,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3966,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u23 Z1154 23),(R Z5409 u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2013,(R Z6566 u64 64),Z2013,Z2013⟩,⟨Z2907,(R Z7753 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z467 78),Z4400,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1389,Z5685,Z1389,Z1389⟩,⟨(R Z2319 u47 47),(R Z6958 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z683 78),Z4634,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u23 Z1568 23),Z5923,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2579,Z7334,Z2579,Z2579⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z5028 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),Z6374,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),Z7633,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4090 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1274 121),(R (R (R Z5470 u42 42) u106 106) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2067 112),Z6646,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2930 121),(R Z7796 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z544,Z4496,Z544,Z544⟩,⟨(R u32 Z1413 32),Z5730,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z7033 u64 64),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3207⟩,⟨⟨(R u78 Z699 78),Z4704,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1614 32),Z6030,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2635,Z7430,Z2635,Z2635⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3828,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5315,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1919,Z6442,Z1919,Z1919⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7672 u64 64),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4274 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1325,Z5541,Z1325,Z1325⟩,⟨Z2193,(R Z6747 u64 64),Z2193,Z2193⟩,⟨(R u57 Z2947 57),(R Z7842 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4556 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1476,Z1476⟩,⟨(R u111 Z2446 111),Z7122,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3292⟩,⟨⟨(R u111 Z744 111),(R (R (R Z4942 u15 15) u42 42) u106 106),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u65 Z1703 65),(R Z6100 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,(R Z7452 u64 64),Z2674,Z2674⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1124 86),(R (R Z5374 u42 42) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1975,Z6498,Z1975,Z1975⟩,⟨(R Z2880 u64 64),Z7703,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4339,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,Z5583,Z1355,Z1355⟩,⟨(R u111 Z2233 111),(R Z6880 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z627 78),(R (R Z4582 u42 42) u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5833,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u112 Z2494 112),(R Z7237 u64 64),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3357⟩,⟨⟨(R u65 Z840 65),(R Z4971 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z6174,Z1770,Z1770⟩,⟨Z2715,Z7490,Z2715,Z2715⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R (R (R Z5012 u15 15) u42 42) u106 106),Z958,Z958⟩,⟨(R u4 Z1834 4),Z6318,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),Z7584,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4068 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1224 86),(R Z5415 u124 124),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2026,Z6578,Z2026,Z2026⟩,⟨Z2911,(R Z7762 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z493,Z4414,Z493,Z493⟩,⟨Z1393,Z5698,Z1393,Z1393⟩,⟨(R u111 Z2334 111),(R Z6981 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z687 78),Z4676,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1595,Z5970,Z1595,Z1595⟩,⟨Z2598,(R Z7361 u64 64),Z2598,Z2598⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z5035 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z6382,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2781 117),Z7639,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z332 u87 87),(R Z4100 u15 15),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 Z1280 121),(R Z5478 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2073 112),Z6666,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2934 121),Z7803,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4514 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1441 u96 96),(R (R Z5756 u42 42) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 (R u111 Z2430 111) 112),Z7071,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u78 Z703 78),Z4718,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1623 32),Z6050,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2649,Z7435,Z2649,Z2649⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3835,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),Z5325,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6458,Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R Z7684 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4290,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R (R Z5547 u42 42) u106 106),Z1330,Z1330⟩,⟨(R u111 Z2216 111),(R Z6805 u64 64),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z589 68),(R (R Z4566 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1496,Z1496⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z7136 u64 64),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z748,(R (R Z4949 u15 15) u124 124),Z748,Z748⟩,⟨(R Z1734 u42 42),Z6122,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2679,Z7457,Z2679,Z2679⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3879,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1128 86),(R (R (R Z5379 u42 42) u106 106) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1984,Z6514,Z1984,Z1984⟩,⟨(R Z2885 u64 64),(R Z7722 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4358 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,(R Z5660 u124 124),Z1367,Z1367⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z632 78),(R (R Z4587 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u86 Z1544 86),(R Z5854 u124 124),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u112 Z2499 112),Z7243,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3375⟩,⟨⟨Z859,(R (R (R Z4992 u15 15) u42 42) u106 106),Z859,Z859⟩,⟨Z1789,Z6202,Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R Z7511 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,(R Z4998 u15 15),Z892,Z892⟩,⟨Z1814,Z6226,Z1814,Z1814⟩,⟨(R u53 Z2726 53),(R Z7538 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3884,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u23 Z1136 23),Z5395,(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨(R Z2003 u47 47),Z6534,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2897,Z7735,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),Z4368,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z5667 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u112 Z2275 112),Z6933,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u121 Z3041 121)⟩,⟨⟨Z639,Z4606,Z639,Z639⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5861 u124 124),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7264 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3743,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z969 u87 87),(R (R (R (R Z5018 u15 15) u42 42) u106 106) u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1851 68),Z6342,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R Z7611 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R (R (R Z4082 u15 15) u42 42) u106 106),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u57 Z1248 57),Z5430,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2053,Z6610,Z2053,Z2053⟩,⟨(R u57 Z2920 57),Z7780,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z522,Z4472,Z522,Z522⟩,⟨Z1403,(R (R Z5711 u42 42) u106 106),Z1403,Z1403⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z7000 u64 64),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z692 78),Z4688,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5998,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2608,(R Z7397 u64 64),Z2608,Z2608⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5049 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),Z6406,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7651 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4118 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,Z5504,Z1305,Z1305⟩,⟨(R u121 Z2121 121),Z6694,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),(R Z7817 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4536,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5762 u42 42) u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z7107,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,(R u111 Z3243 111)⟩,⟨⟨Z736,(R Z4728 u124 124),Z736,Z736⟩,⟨Z1659,Z6074,Z1659,Z1659⟩,⟨Z2662,Z7442,Z2662,Z2662⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3859,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1114 86),Z5355,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1949,Z6478,Z1949,Z1949⟩,⟨(R u117 Z2835 117),Z7693,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4308,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,(R Z5556 u124 124),Z1338,Z1338⟩,⟨Z2223,(R Z6838 u64 64),Z2223,Z2223⟩,Z2999⟩,⟨⟨Z618,(R (R Z4573 u42 42) u106 106),Z618,Z618⟩,⟨(R u32 Z1501 32),(R (R Z5785 u42 42) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z7169 u64 64),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3337⟩,⟨⟨Z758,(R Z4962 u15 15),Z758,Z758⟩,⟨Z1750,Z6145,Z1750,Z1750⟩,⟨Z2693,(R Z7473 u64 64),Z2693,Z2693⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3721,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z908 86),(R (R (R Z5002 u15 15) u42 42) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1818,Z6278,Z1818,Z1818⟩,⟨(R u53 Z2735 53),(R Z7563 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3930,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u23 Z1146 23),(R Z5405 u124 124),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2009,Z6550,Z2009,Z2009⟩,⟨Z2904,Z7744,Z2904,Z2904⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4388,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1384,(R (R Z5671 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2304,Z6940,Z2304,Z2304⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z680 78),Z4616,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5869 u124 124),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2560,(R Z7292 u64 64),Z2560,Z2560⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z5025 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z6358,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),Z7625,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4087 u15 15),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u121 Z1268 121),(R (R Z5465 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2058 112),Z6630,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2927 57),(R Z7790 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z540,(R (R Z4476 u42 42) u106 106),Z540,Z540⟩,⟨(R u32 Z1407 32),(R (R Z5716 u42 42) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u78 Z2383 78),(R Z7026 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3183⟩,⟨⟨(R u78 Z696 78),(R Z4698 u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1609 32),Z6014,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2613,Z7425,Z2613,Z2613⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5054 u15 15) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),Z6422,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),Z7658,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4258,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1314,(R (R Z5532 u42 42) u106 106),Z1314,Z1314⟩,⟨(R u121 Z2128 121),Z6725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z7835,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4548,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1470,(R (R Z5767 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u111 Z2441 111),(R Z7117 u64 64),(R u111 Z2441 111),(R u111 Z2441 111)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u111 Z741 111),(R Z4938 u15 15),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u65 Z1694 65),Z6086,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z7448,Z2667,Z2667⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1118 86),Z5367,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1972,(R Z6491 u64 64),Z1972,Z1972⟩,⟨Z2859,Z7699,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4332 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,Z5565,Z1346,Z1346⟩,⟨(R u111 Z2228 111),(R Z6862 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4578 u42 42) u106 106) u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5814 u124 124),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u112 Z2491 112),(R Z7226 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3352⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4967 u15 15),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R Z1763 u106 106),Z6162,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2705,(R Z7482 u64 64),Z2705,Z2705⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u23 Z924 23),(R Z5008 u15 15),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u4 Z1828 4),Z6306,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z7576,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3970,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z5410,Z1182,Z1182⟩,⟨(R u111 Z2014 111),(R Z6568 u64 64),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2908,Z7755,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z472 78),(R Z4410 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1390,Z5693,Z1390,Z1390⟩,⟨Z2320,Z6965,Z2320,Z2320⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z684 78),(R Z4640 u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u23 Z1571 23),Z5954,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2581,(R Z7342 u64 64),Z2581,Z2581⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z5032 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),Z6377,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),Z7634,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4091 u15 15),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1276 121),(R (R Z5471 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2068,(R Z6649 u64 64),Z2068,Z2068⟩,⟨(R u121 Z2931 121),Z7797,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z545,(R Z4504 u124 124),Z545,Z545⟩,⟨Z1418,(R Z5740 u124 124),Z1418,Z1418⟩,⟨(R u78 Z2394 78),(R Z7036 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3208⟩,⟨⟨(R u78 Z700 78),Z4706,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1617 32),Z6034,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2639,Z7432,Z2639,Z2639⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3829,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5316,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1924,(R Z6446 u64 64),Z1924,Z1924⟩,⟨(R u53 Z2817 53),(R Z7677 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4275 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1326,(R (R Z5543 u42 42) u106 106),Z1326,Z1326⟩,⟨Z2198,Z6787,Z2198,Z2198⟩,⟨(R u57 Z2948 57),(R Z7845 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4557 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,(R (R Z5777 u42 42) u106 106),Z1485,Z1485⟩,⟨(R u111 Z2447 111),Z7123,(R u111 Z2447 111),(R u111 Z2447 111)⟩,(R u112 Z3293 112)⟩,⟨⟨Z745,(R Z4943 u15 15),Z745,Z745⟩,⟨Z1706,Z6102,Z1706,Z1706⟩,⟨Z2675,Z7454,Z2675,Z2675⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1125 86),(R (R Z5376 u42 42) u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1976,Z6502,Z1976,Z1976⟩,⟨(R Z2881 u64 64),(R Z7704 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4346,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,(R Z5585 u124 124),Z1358,Z1358⟩,⟨(R u111 Z2234 111),(R Z6883 u64 64),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z628 78),(R (R Z4584 u42 42) u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u86 Z1535 86),(R Z5835 u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u112 Z2495 112),Z7239,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3359⟩,⟨⟨(R u65 Z845 65),(R (R Z4976 u15 15) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z6178,Z1771,Z1771⟩,⟨(R Z2716 u124 124),Z7495,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u87 87),(R (R (R Z5013 u15 15) u42 42) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1836 4),Z6322,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z7586,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,(R Z4076 u15 15),Z225,Z225⟩,⟨(R (R Z1233 u87 87) u96 96),Z5417,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2030,Z6594,Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z7764,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4415,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1394,(R Z5699 u124 124),Z1394,Z1394⟩,⟨(R u111 Z2336 111),Z6983,(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z688 78),Z4680,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1598,Z5978,Z1598,Z1598⟩,⟨Z2600,(R Z7369 u64 64),Z2600,Z2600⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R Z5042 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z6386,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),Z7641,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4108 u15 15),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1288,Z5486,Z1288,Z1288⟩,⟨(R u112 Z2076 112),(R Z6670 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2935 121),Z7806,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4515 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5757 u42 42) u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 (R u111 Z2431 111) 112),Z7074,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z704 78),(R Z4722 u124 124),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6054,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2658,Z7437,Z2658,Z2658⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R (R Z5330 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z6462,Z1939,Z1939⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7687 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4296,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,(R (R (R Z5548 u42 42) u106 106) u124 124),Z1331,Z1331⟩,⟨Z2219,Z6818,Z2219,Z2219⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z590 68),(R (R Z4567 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R (R Z5781 u42 42) u106 106),Z1497,Z1497⟩,⟨(R u112 (R u111 Z2483 111) 112),Z7141,(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,Z3317⟩,⟨⟨(R u111 Z749 111),(R Z4950 u15 15),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1735,Z6126,Z1735,Z1735⟩,⟨Z2681,(R Z7460 u64 64),Z2681,Z2681⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3880,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u23 Z1130 23),(R (R Z5380 u42 42) u106 106),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z1990,Z6518,Z1990,Z1990⟩,⟨Z2890,Z7725,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z422 65),(R Z4360 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,Z5661,Z1368,Z1368⟩,⟨(R (R Z2264 u42 42) u48 48),Z6910,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z633 78),(R (R Z4588 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1545 78),Z5855,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2500 112),Z7246,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3376⟩,⟨⟨Z864,(R Z4993 u15 15),Z864,Z864⟩,⟨Z1799,Z6206,Z1799,Z1799⟩,⟨(R u53 Z2722 53),(R Z7521 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z895 86),(R (R Z4999 u15 15) u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1815,Z6234,Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z7540,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z175,Z3885,Z175,Z175⟩,⟨(R u23 Z1137 23),Z5396,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u111 Z2005 111),Z6538,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2901,Z7736,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R (R Z5668 u42 42) u106 106),Z1376,Z1376⟩,⟨(R (R Z2292 u106 106) u124 124),Z6934,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3072⟩,⟨⟨Z641,Z4608,Z641,Z641⟩,⟨(R u32 Z1557 32),Z5864,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7277 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3746,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R (R (R Z5019 u15 15) u42 42) u106 106),Z970,Z970⟩,⟨(R u68 Z1853 68),(R Z6346 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R Z7617 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R (R Z4084 u15 15) u42 42) u106 106),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u57 Z1253 57),(R (R Z5444 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2054 u48 48),Z6614,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2921 57),(R Z7781 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z525,(R (R Z4473 u42 42) u106 106),Z525,Z525⟩,⟨Z1404,(R (R Z5713 u42 42) u106 106),Z1404,Z1404⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z7008 u64 64),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z693 78),Z4690,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1604 u87 87) u96 96),Z6002,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2609,(R Z7422 u64 64),Z2609,Z2609⟩,Z3471⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨(R u68 Z1010 68),(R Z5050 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),Z6410,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z7654,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4120 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1310,(R Z5506 u124 124),Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R Z6698 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),(R Z7822 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4538,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,(R (R Z5764 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u112 (R u111 Z2436 111) 112),Z7108,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3244⟩,⟨⟨Z737,Z4730,Z737,Z737⟩,⟨(R u1 Z1663 1),Z6077,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R Z7443 u64 64),Z2663,Z2663⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1115 86),Z5357,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1962,Z6486,Z1962,Z1962⟩,⟨(R u117 Z2843 117),Z7695,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4310,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,Z5558,Z1339,Z1339⟩,⟨Z2224,Z6839,Z2224,Z2224⟩,(R u57 Z3000 57)⟩,⟨⟨Z619,(R (R Z4574 u42 42) u106 106),Z619,Z619⟩,⟨(R u32 Z1504 32),(R (R (R Z5786 u42 42) u106 106) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R u111 Z2488 111) 112),Z7191,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,Z3339⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4963 u15 15) u124 124),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1760 u106 106),Z6146,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2698,Z7474,Z2698,Z2698⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z914,(R Z5004 u15 15),Z914,Z914⟩,⟨(R u4 Z1822 4),Z6294,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),(R Z7566 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3950,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u23 Z1151 23),Z5406,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2010,Z6556,Z2010,Z2010⟩,⟨Z2905,(R Z7747 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R Z464 u42 42),Z4392,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1387,Z5678,Z1387,Z1387⟩,⟨(R Z2316 u47 47),(R Z6945 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z681 78),Z4620,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u23 Z1564 23),(R Z5870 u124 124),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2576,Z7296,Z2576,Z2576⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R Z5026 u15 15) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),Z6362,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R Z7629 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4088 u15 15),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u121 Z1270 121),(R (R Z5467 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2059,Z6634,Z2059,Z2059⟩,⟨(R u57 Z2928 57),Z7792,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z541,Z4480,Z541,Z541⟩,⟨Z1409,Z5723,Z1409,Z1409⟩,⟨(R u78 Z2384 78),Z7029,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3205⟩,⟨⟨(R u78 Z697 78),(R Z4700 u124 124),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1611 32),Z6022,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2623,Z7428,Z2623,Z2623⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3826,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5055 u15 15) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),Z6425,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),(R Z7659 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4272,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1316,(R Z5539 u124 124),Z1316,Z1316⟩,⟨(R Z2131 u106 106),(R Z6730 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2945 121),(R Z7836 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4552,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1471,(R (R Z5774 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u111 Z2444 111),Z7118,(R u111 Z2444 111),(R u111 Z2444 111)⟩,(R u111 Z3257 111)⟩,⟨⟨Z742,(R Z4940 u15 15),Z742,Z742⟩,⟨(R u65 Z1698 65),Z6094,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z7449,Z2668,Z2668⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1119 86),Z5371,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1973,(R Z6492 u64 64),Z1973,Z1973⟩,⟨Z2875,Z7700,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z392 1),Z4336,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R Z5574 u124 124),Z1347,Z1347⟩,⟨Z2230,(R Z6868 u64 64),Z2230,Z2230⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4579 u42 42) u106 106) u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u86 Z1531 86),(R Z5815 u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u112 Z2492 112),Z7227,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3353⟩,⟨⟨Z811,(R (R (R Z4969 u15 15) u42 42) u106 106),Z811,Z811⟩,⟨(R Z1764 u106 106),(R Z6166 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2713 u124 124),(R Z7485 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z935 23),(R (R Z5009 u15 15) u124 124),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u4 Z1831 4),Z6310,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z7577 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4058 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5411,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2016,Z6570,Z2016,Z2016⟩,⟨Z2909,(R Z7758 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z478 78),(R Z4412 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1391,Z5694,Z1391,Z1391⟩,⟨(R Z2321 u47 47),(R Z6970 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z685 78),Z4644,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1591,Z5962,Z1591,Z1591⟩,⟨Z2582,Z7344,Z2582,Z2582⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5033 u15 15) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1865,Z6378,Z1865,Z1865⟩,⟨(R u53 Z2761 53),Z7637,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z329,(R Z4092 u15 15),Z329,Z329⟩,⟨(R u121 Z1277 121),(R (R Z5472 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2070 112),Z6654,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2932 121),Z7801,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,Z4508,Z546,Z546⟩,⟨Z1422,(R (R Z5753 u42 42) u106 106),Z1422,Z1422⟩,⟨(R u112 (R u111 Z2428 111) 112),Z7041,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3209⟩,⟨⟨(R u78 Z701 78),Z4708,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1618 32),Z6042,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2645,(R Z7433 u64 64),Z2645,Z2645⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5317 u42 42) u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1928,Z6450,Z1928,Z1928⟩,⟨(R u53 Z2818 53),Z7680,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4276 u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,(R (R Z5545 u42 42) u106 106),Z1328,Z1328⟩,⟨(R Z2210 u47 47),(R Z6792 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2950 57),(R Z7848 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4559 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,(R (R Z5778 u42 42) u106 106),Z1487,Z1487⟩,⟨(R u111 Z2453 111),Z7132,(R u111 Z2453 111),(R u111 Z2453 111)⟩,(R u112 Z3298 112)⟩,⟨⟨(R u111 Z746 111),(R Z4944 u15 15),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1712,Z6110,Z1712,Z1712⟩,⟨Z2677,Z7455,Z2677,Z2677⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3877,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1126 86),(R (R Z5377 u42 42) u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1977,Z6509,Z1977,Z1977⟩,⟨(R Z2883 u64 64),(R Z7711 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4348,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,Z5586,Z1363,Z1363⟩,⟨Z2235,(R Z6900 u64 64),Z2235,Z2235⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z629 78),(R (R Z4585 u42 42) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u78 Z1536 78),(R Z5836 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2497 112),Z7241,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3372⟩,⟨⟨(R u65 Z849 65),(R Z4977 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z6186,Z1782,Z1782⟩,⟨(R Z2717 u124 124),(R Z7500 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u87 87),(R (R (R Z5015 u15 15) u42 42) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1837 4),Z6326,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R Z7587 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,(R Z4078 u15 15),Z228,Z228⟩,⟨Z1235,Z5419,Z1235,Z1235⟩,⟨Z2033,(R Z6600 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2916 57),(R Z7765 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4416,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1395 32),(R Z5706 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2346,Z6986,Z2346,Z2346⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z689 78),(R Z4682 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5982,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2601,(R Z7382 u64 64),Z2601,Z2601⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3792,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5044 u15 15) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z6394,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7642 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z334,(R (R Z4112 u15 15) u124 124),Z334,Z334⟩,⟨Z1299,Z5487,Z1299,Z1299⟩,⟨Z2079,Z6674,Z2079,Z2079⟩,⟨(R u121 Z2936 121),(R Z7807 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4516 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5758 u42 42) u106 106) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7076,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z732,(R Z4724 u124 124),Z732,Z732⟩,⟨(R (R u32 Z1629 32) u64 64),Z6058,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2659,Z7438,Z2659,Z2659⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1103 86),Z5332,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1942,Z6466,Z1942,Z1942⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7688,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4300,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,(R (R Z5549 u42 42) u106 106),Z1335,Z1335⟩,⟨(R u111 Z2220 111),(R Z6828 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z592 68),(R (R Z4568 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,(R (R Z5782 u42 42) u106 106),Z1498,Z1498⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z7144 u64 64),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3318⟩,⟨⟨(R u111 Z750 111),(R Z4952 u15 15),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R Z1736 u42 42),Z6130,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2684,Z7468,Z2684,Z2684⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3881,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u23 Z1132 23),(R (R Z5381 u42 42) u106 106),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R Z1998 u47 47),Z6526,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2891,(R Z7726 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z424 65),Z4362,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R (R Z5663 u42 42) u106 106),Z1370,Z1370⟩,⟨(R Z2266 u42 42),Z6915,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z634 78),Z4592,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5856,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u112 Z2506 112),(R Z7247 u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3378⟩,⟨⟨(R Z885 u22 22),(R Z4994 u15 15),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1805,Z6210,Z1805,Z1805⟩,⟨(R u53 Z2723 53),(R Z7530 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z897 86),(R Z5000 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1816,Z6254,Z1816,Z1816⟩,⟨(R u53 Z2729 53),(R Z7551 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3886,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u23 Z1141 23),Z5403,(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z2007,Z6542,Z2007,Z2007⟩,⟨Z2902,Z7737,Z2902,Z2902⟩⟩,⟨⟨Z436,(R (R Z4382 u42 42) u106 106),Z436,Z436⟩,⟨Z1377,(R (R (R Z5669 u42 42) u106 106) u124 124),Z1377,Z1377⟩,⟨Z2295,Z6935,Z2295,Z2295⟩,(R Z3073 u64 64)⟩,⟨⟨Z651,(R Z4612 u124 124),Z651,Z651⟩,⟨(R u32 (R u23 Z1558 23) 32),(R Z5866 u124 124),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3749,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5020 u15 15) u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z6350,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),Z7618,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4085 u15 15),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u57 Z1254 57),(R (R Z5454 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2055 u48 48),Z6622,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2922 57),(R Z7786 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z531,(R (R Z4474 u42 42) u106 106),Z531,Z531⟩,⟨(R u32 Z1405 32),(R (R (R Z5714 u42 42) u106 106) u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z7015 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z694 78),Z4692,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1607 32),Z6006,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2610,Z7423,Z2610,Z2610⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3806,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5052 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),Z6414,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7655,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4254,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1311,(R (R Z5522 u42 42) u106 106),Z1311,Z1311⟩,⟨(R u121 Z2125 121),(R Z6710 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R Z7829 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4540,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1450,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1450,Z1450⟩,⟨(R u112 (R u111 Z2437 111) 112),Z7109,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3246⟩,⟨⟨(R u111 Z738 111),Z4732,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u65 Z1689 65),Z6078,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z7444,Z2665,Z2665⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1116 86),(R (R Z5363 u42 42) u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1963,(R Z6489 u64 64),Z1963,Z1963⟩,⟨(R u117 Z2844 117),(R Z7696 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z384,Z4312,Z384,Z384⟩,⟨Z1340,(R Z5563 u124 124),Z1340,Z1340⟩,⟨Z2225,(R Z6847 u64 64),Z2225,Z2225⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4576 u42 42) u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1507,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1507,Z1507⟩,⟨(R u112 (R u111 Z2489 111) 112),Z7197,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3341⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4964 u15 15),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1761,Z6150,Z1761,Z1761⟩,⟨Z2699,(R Z7478 u64 64),Z2699,Z2699⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5006 u15 15),Z917,Z917⟩,⟨(R u4 Z1825 4),Z6298,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),Z7567,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3963 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u23 Z1153 23),Z5408,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u111 Z2012 111),Z6562,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2906,Z7750,Z2906,Z2906⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4398,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1388,Z5681,Z1388,Z1388⟩,⟨(R Z2318 u47 47),Z6953,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z682 78),Z4632,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1566,(R Z5872 u124 124),Z1566,Z1566⟩,⟨Z2577,Z7332,Z2577,Z2577⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z5027 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),Z6370,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),(R Z7632 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u23 Z291 23),(R Z4089 u15 15),(R u23 Z291 23),(R u23 Z291 23)⟩,⟨(R u121 Z1271 121),(R (R Z5469 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2064 112),Z6638,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2929 57),(R Z7793 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z543,Z4490,Z543,Z543⟩,⟨(R u32 Z1412 32),(R Z5729 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z7030 u64 64),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3206⟩,⟨⟨(R u78 Z698 78),Z4702,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1612 32),(R Z6026 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2634,Z7429,Z2634,Z2634⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3827,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z5056 u15 15),Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z6434,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),(R Z7666 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4273 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,Z5540,Z1317,Z1317⟩,⟨Z2189,Z6742,Z2189,Z2189⟩,⟨Z2946,(R Z7839 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4554 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,(R (R Z5775 u42 42) u106 106),Z1473,Z1473⟩,⟨(R u111 Z2445 111),Z7119,(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3259⟩,⟨⟨Z743,(R Z4941 u15 15),Z743,Z743⟩,⟨(R u65 Z1700 65),(R Z6098 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z7451,Z2671,Z2671⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1123 86),(R (R Z5373 u42 42) u106 106),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1974,Z6494,Z1974,Z1974⟩,⟨Z2878,Z7701,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z396 1),Z4337,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1349,Z5576,Z1349,Z1349⟩,⟨(R u111 Z2232 111),(R Z6873 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u78 Z1532 78),Z5826,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 Z2493 112),Z7233,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3355⟩,⟨⟨(R u1 Z814 1),(R Z4970 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6170,Z1765,Z1765⟩,⟨(R Z2714 u124 124),(R Z7488 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R Z5010 u15 15),Z941,Z941⟩,⟨(R u4 Z1833 4),Z6314,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z7580,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4060 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1221 86),(R Z5412 u124 124),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u111 Z2021 111),Z6577,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2910,Z7759,Z2910,Z2910⟩⟩,⟨⟨(R Z490 u106 106),Z4413,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1392,(R Z5695 u124 124),Z1392,Z1392⟩,⟨(R u111 Z2322 111),Z6976,(R u111 Z2322 111),(R u111 Z2322 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z686 78),Z4648,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1592,Z5966,Z1592,Z1592⟩,⟨Z2585,(R Z7352 u64 64),Z2585,Z2585⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z5034 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z6379,Z1871,Z1871⟩,⟨(R u117 Z2780 117),Z7638,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4098 u15 15),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1279 121),Z5476,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2071 112),Z6658,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2933 121),(R Z7802 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4512,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1423,(R (R Z5755 u42 42) u106 106),Z1423,Z1423⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7070,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3211⟩,⟨⟨(R u78 Z702 78),Z4714,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1620 32),Z6046,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2646,Z7434,Z2646,Z2646⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3833,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5318,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1935,Z6454,Z1935,Z1935⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7681 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4280,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,(R (R Z5546 u42 42) u106 106),Z1329,Z1329⟩,⟨(R Z2215 u47 47),Z6800,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2951 57),(R Z7851 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4560 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R (R Z5779 u42 42) u106 106),Z1495,Z1495⟩,⟨(R u112 (R u111 Z2481 111) 112),Z7133,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u111 Z747 111),(R Z4947 u15 15),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1718,Z6114,Z1718,Z1718⟩,⟨Z2678,Z7456,Z2678,Z2678⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3878,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1127 86),(R (R Z5378 u42 42) u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1981,Z6510,Z1981,Z1981⟩,⟨(R Z2884 u64 64),(R Z7717 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4352,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,(R (R Z5653 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2239,Z6904,Z2239,Z2239⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z631 78),(R (R Z4586 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5837,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u112 Z2498 112),Z7242,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3373⟩,⟨⟨(R u65 Z851 65),(R Z4978 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6194,Z1787,Z1787⟩,⟨(R Z2718 u124 124),Z7506,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,(R (R (R Z5016 u15 15) u42 42) u106 106),Z967,Z967⟩,⟨(R u4 Z1838 4),Z6330,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z7596 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4080 u15 15),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u57 Z1239 57),(R (R Z5421 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2051 u48 48),Z6602,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2917 57),(R Z7768 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z517,Z4418,Z517,Z517⟩,⟨Z1398,(R (R Z5708 u42 42) u106 106),Z1398,Z1398⟩,⟨Z2348,Z6988,Z2348,Z2348⟩,Z3158⟩,⟨⟨(R u78 Z690 78),(R Z4684 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5986,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2602,(R Z7387 u64 64),Z2602,Z2602⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3795,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5047 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),(R Z6398 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),Z7648,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4114 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,Z5495,Z1300,Z1300⟩,⟨Z2083,Z6682,Z2083,Z2083⟩,⟨(R u121 Z2937 121),Z7810,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4524,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1444 u124 124),(R (R Z5759 u42 42) u106 106),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z7077,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z733,(R Z4725 u124 124),Z733,Z733⟩,⟨(R (R u32 Z1630 32) u64 64),Z6062,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2660,Z7439,Z2660,Z2660⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1105 86),Z5339,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1945,Z6470,Z1945,Z1945⟩,⟨(R u117 Z2833 117),Z7691,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4302 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R (R Z5550 u42 42) u106 106),Z1336,Z1336⟩,⟨(R u111 Z2221 111),Z6829,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u121 Z2981 121)⟩,⟨⟨Z595,(R (R Z4570 u42 42) u106 106),Z595,Z595⟩,⟨Z1499,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1499,Z1499⟩,⟨(R u112 (R u111 Z2485 111) 112),Z7146,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3319⟩,⟨⟨(R u111 Z751 111),(R Z4954 u15 15),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R Z1738 u42 42),Z6138,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2690,Z7469,Z2690,Z2690⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3882,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u23 Z1134 23),Z5382,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2000,(R Z6529 u64 64),Z2000,Z2000⟩,⟨Z2895,(R Z7729 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z427 65),Z4364,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R (R Z5664 u42 42) u106 106),Z1372,Z1372⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6916 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z635 78),Z4600,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1553,Z5858,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7253,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3380⟩,⟨⟨(R Z887 u22 22),(R Z4996 u15 15),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1808,Z6214,Z1808,Z1808⟩,⟨(R u53 Z2724 53),Z7533,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26770 ok26770)
