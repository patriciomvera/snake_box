import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s38834 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 7674638258362913259556) (lf 90117)) (node (lf 88859811120685952419553286) (lf 981896878013235276) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 105015911309487) (lf 9298122885732774887482) (lf 105015911309487) (lf 105015911309487)) (node (lf 66527500755045) (lf 1130531063778312272) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646737) (lf 3342681) (lf 846777891189915704) (lf 1646737)) (node (lf 103915728511117) (lf 126452897874022) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270277) (lf 116561923735628) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 78071499751438) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 10604306462) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 102266124582956) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 1022424876948422668) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056419) (lf 1044925280483049492) (lf 2056419) (lf 2056419))) (node (node (lf 1288063580368977934) (lf 918834388467810358) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 31339772813337) (lf 12080578612) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311374647496) (lf 140752723378208) (lf 119311374647496) (lf 119311374647496)) (node (lf 1720444884832141422) (lf 7674701301061115166742) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1138823) (lf 3473717) (lf 6936768496512700645414) (lf 1138823)) (node (lf 3288670245) (lf 14228168804) (lf 3288670245) (lf 3288670245)) (node (lf 5033730115) (lf 1736800) (lf 5033730115) (lf 5033730115)) (node (lf 1080992019110232232) (lf 6493893502061884063756) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1155085) (lf 3424613) (lf 140749837140024) (lf 1155085)) (node (lf 26941189316623) (lf 9371756724247253647390) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 119860995326042) (lf 1663115) (lf 1663115)) (node (lf 1958063) (lf 1153009475066789902) (lf 1958063) (lf 1958063))) (node (node (lf 118209782161559) (lf 116559776358444) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538930286613) (lf 116559776055340) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698586323) (lf 1022424877082640398) (lf 14698586323) (lf 14698586323)) (node (lf 16443416757) (lf 936852081955274772) (lf 16443416757) (lf 16443416757))) (node (node (lf 1564831) (lf 963872583899070522) (lf 1564831) (lf 1564831)) (node (lf 833265998702641304) (lf 981883681256456244) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725987057755) (lf 1022425978204897318) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304291885296) (lf 6936714450018637217824) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1155205) (lf 3522875) (lf 1153035864956862502) (lf 1155205)) (node (lf 1400875) (lf 1144031962157006934) (lf 1400875) (lf 1400875)) (node (lf 918844288368394372) (lf 14630551642) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958125) (lf 6789122472035066576908) (lf 1958125) (lf 1958125))) (node (node (lf 9961448981879765196806) (lf 3424627) (lf 1153035866567475262) (lf 9961448981879765196806)) (node (lf 105015105904783) (lf 138549069316126) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323589) (lf 139652204839032) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347121) (lf 1153024868229808142) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5972893717) (lf 11678048302) (lf 5972893717) (lf 5972893717)) (node (lf 1098981675520925860) (lf 117659421818926) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761367) (lf 124807857881108) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1044953867785797652) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521290481808) (lf 14362001413) (lf 88521290481808) (lf 88521290481808)) (node (lf 1548349) (lf 139650191573046) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 1022420481854636088) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244301) (lf 7674674284960909033504) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335889) (lf 3293511) (lf 8560136023695180660784) (lf 335889)) (node (lf 26941055131661) (lf 131950455947360) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 17046683748) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 8560081960708442816524) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 3441021) (lf 1044943972181180486) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 981871586628550686) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1958097) (lf 1144046255204073568) (lf 1958097) (lf 1958097)) (node (lf 974947) (lf 936831191234035732) (lf 974947) (lf 974947))) (node (node (lf 1794195) (lf 918833288956182580) (lf 1794195) (lf 1794195)) (node (lf 101717107859607) (lf 6863008549512073887796) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 124804636835862) (lf 14430134423) (lf 14430134423)) (node (lf 2072701) (lf 8560036930209727168534) (lf 2072701) (lf 2072701))) (node (node (lf 99517145063587) (lf 16107044871) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971885) (lf 112162668904506) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076771388835266596) (lf 1044959920871243838) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 8560181050895361425440) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 90119) (lf 3440941) (lf 828752497564123172) (lf 90119)) (node (lf 127005875298467) (lf 1035940073407561804) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551866527) (lf 14228750412) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500755017) (lf 124809066020952) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7379454317793767374980) (lf 3473755) (lf 7969849224932702535736) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 138547391594616) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143177) (lf 8855473095452583051340) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 6493929531958414721038) (lf 8523735143) (lf 8523735143))) (node (node (lf 1243006692703223812) (lf 86870479110174) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12550840499) (lf 119858310889516) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 124803965747212) (lf 14027432137) (lf 14027432137)) (node (lf 1859763) (lf 1044926379994693652) (lf 1859763) (lf 1859763))) (node (node (lf 1319071) (lf 1035927978779656246) (lf 1319071) (lf 1319071)) (node (lf 66524279119913) (lf 918833286473154612) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311374549144) (lf 1022418281489170468) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529086) (lf 7674728322658879438870) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204363) (lf 3473719) (lf 7674674288259443916838) (lf 1204363)) (node (lf 7046832169) (lf 14228062215) (lf 7046832169) (lf 7046832169)) (node (lf 14161600707) (lf 1736824) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 720652908340871180) (lf 909421) (lf 909421))) (node (node (lf 11610988683) (lf 3457383) (lf 1153030368875036732) (lf 11610988683)) (node (lf 91277957943850287122169894) (lf 102265185058846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921869) (lf 1135026967092887642) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510992432) (lf 6936768483318561112078) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6715326495144419672198) (lf 94567060504620) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593337364) (lf 1135023665873649708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 124804099964942) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 140750105313300) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095695) (lf 102263641866298) (lf 12819095695) (lf 12819095695)) (node (lf 34638710399027) (lf 102266795671606) (lf 34638710399027) (lf 34638710399027)) (node (lf 1794263) (lf 1044959919260631078) (lf 1794263) (lf 1794263)) (node (lf 17249042672) (lf 6789149504627947126816) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 122887) (lf 3162431) (lf 1153049059096592422) (lf 122887)) (node (lf 3959775243) (lf 1035947770123173978) (lf 3959775243) (lf 3959775243)) (node (lf 1630279) (lf 138553095848026) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 6493992581253686394892) (lf 1941675) (lf 1941675))) (node (node (lf 6420178585566483398790) (lf 3375481) (lf 1153049060707205182) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 918821191845249054) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963875027697860) (lf 1135024762164019286) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789224625) (lf 1153030365788028942) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780631) (lf 981880385338818606) (lf 10805780631) (lf 10805780631)) (node (lf 31339772698647) (lf 126455514972206) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788950) (lf 138004279394324) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66527500640313) (lf 140753058463764) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013838499) (lf 14630469639) (lf 12013838499) (lf 12013838499)) (node (lf 68723570810925) (lf 1080980471016194102) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401323032608) (lf 124806918537272) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211535) (lf 7674692299359418548256) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598057) (lf 3457357) (lf 882802290162434096) (lf 598057)) (node (lf 33538124849165) (lf 126452763508836) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028807) (lf 139653412798566) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 7674692288364302270476) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 3359103) (lf 8560262142076933308496) (lf 10805715085)) (node (lf 132503030849709) (lf 1134993975838244894) (lf 132503030849709) (lf 132503030849709)) (node (lf 1663119) (lf 1135033558257041510) (lf 1663119) (lf 1663119)) (node (lf 811059) (lf 738678302235164692) (lf 811059) (lf 811059))) (node (node (lf 14698373279) (lf 98964972798004) (lf 14698373279) (lf 14698373279)) (node (lf 100617327796375) (lf 102266661453876) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650839) (lf 1022407286104293408) (lf 16577650839) (lf 16577650839)) (node (lf 14020088513050675347548) (lf 7969786155846221561878) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 774711505958748292) (lf 983047) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1564735) (lf 12483035194) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 1022435875822960708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490079) (lf 8560226086891635212320) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 1153024869706203172) (lf 286731)) (node (lf 8486322021408760414342) (lf 112159112495180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551768223) (lf 13691027532) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500738633) (lf 140754334449752) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155211) (lf 3318163) (lf 7674737348549831868472) (lf 1155211)) (node (lf 8707655931444491223180) (lf 774706003769131038) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521091) (lf 981902380738756694) (lf 6107521091) (lf 6107521091)) (node (lf 17114734831) (lf 675618015605342222) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 1134993976576671774) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 131952938975276) (lf 12282388643) (lf 12282388643)) (node (lf 16174948497) (lf 124804099375118) (lf 16174948497) (lf 16174948497)) (node (lf 8389599349) (lf 936845484885409812) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014166282383) (lf 12483338298) (lf 105014166282383) (lf 105014166282383)) (node (lf 94300641405253634983526424) (lf 9298077846437966217268) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12765696388745191374922) (lf 1022431475628900388) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141304358887615) (lf 936831192039817238) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597587) (lf 3227961) (lf 846767995585265702) (lf 1597587)) (node (lf 12416524455) (lf 981902375571374166) (lf 12416524455) (lf 12416524455)) (node (lf 55530505183301) (lf 14362083414) (lf 55530505183301) (lf 55530505183301)) (node (lf 909411) (lf 1044912086343385100) (lf 909411) (lf 909411))) (node (node (lf 13758734477) (lf 3285391) (lf 1153035866433257532) (lf 13758734477)) (node (lf 97318524510351) (lf 14228373534) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140365) (lf 138552693194848) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507192074417) (lf 8560081961807954444302) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7896026205551422750854) (lf 94566926450732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447589) (lf 7896017207143898185774) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 124804636262420) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 936856480001851412) (lf 8523800631) (lf 8523800631))) (node (node (lf 1297054836638023696) (lf 1135009369739460666) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 11585104750433446281258) (lf 117659958689846) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1794207) (lf 1022424879364341808) (lf 1794207) (lf 1794207)) (node (lf 3178761) (lf 1153012774809681952) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1171591) (lf 3195205) (lf 8560118009296671146032) (lf 1171591)) (node (lf 11611234443) (lf 119855828107354) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 16107044960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 6494001588452941152268) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 3473785) (lf 1153035866970128452) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 963886879093735454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 1135026961187111002) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8892402629997261095088) (lf 972855591012335630) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563942553) (lf 1080959577006932014) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407855638) (lf 139649654702126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 1022408384944848918) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 7674566193072293806102) (lf 1024123) (lf 1024123))) (node (node (lf 55528357437477) (lf 786439) (lf 55528357437477) (lf 55528357437477)) (node (lf 1423205656064065580) (lf 9298140897932261146678) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 843875) (lf 140752723574840) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 7674701306558673305632) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384583) (lf 3342673) (lf 936845485690978352) (lf 1384583)) (node (lf 97318390292645) (lf 131950455947364) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973352521) (lf 16912449656) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 1153035863212032012) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 3473791) (lf 1153049061915164752) (lf 14027071633)) (node (lf 132503030833297) (lf 1134993975838277662) (lf 132503030833297) (lf 132503030833297)) (node (lf 1071971074081079438) (lf 124803965157388) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056437) (lf 972865486348091412) (lf 2056437) (lf 2056437))) (node (node (lf 1548429) (lf 98964972961844) (lf 1548429) (lf 1548429)) (node (lf 135801968320663) (lf 112162266251316) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 1022420480244023328) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852565098911132447113276) (lf 7969822184643240591382) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (node (lf 34638576082975) (lf 12483231802) (lf 34638576082975) (lf 34638576082975)) (node (lf 131407143297191) (lf 1022431477910601798) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277089) (lf 1153040262600785952) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 1044925280483508260) (lf 548899)) (node (lf 2751782949) (lf 1144026464598868044) (lf 2751782949) (lf 2751782949)) (node (lf 1144019321196232862) (lf 138552156323916) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 132506789404873) (lf 17181925468) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 3490145) (lf 1153035866164822072) (lf 11476787339)) (node (lf 1433647) (lf 6862999530218191224862) (lf 1433647) (lf 1433647)) (node (lf 14698520779) (lf 117661972234326) (lf 14698520779) (lf 14698520779)) (node (lf 1958119) (lf 6789122473134578204686) (lf 1958119) (lf 1958119))) (node (node (lf 84022336846697872777953286) (lf 810742494416699399) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 918828888426643500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 1022408384407977998) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 936849882931986452) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819095703) (lf 918836587625283642) (lf 12819095703) (lf 12819095703)) (node (lf 101717107974297) (lf 1135023666410520628) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558312547387064394) (lf 140752723410980) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17114718399) (lf 1044917583902113814) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 106501) (lf 3391803) (lf 8560145025396877279270) (lf 106501)) (node (lf 15637749925) (lf 1080981567239487574) (lf 15637749925) (lf 15637749925)) (node (lf 117111478853827) (lf 14362280022) (lf 117111478853827) (lf 117111478853827)) (node (lf 811083) (lf 7674521151578461880332) (lf 811083) (lf 811083))) (node (node (lf 25840603750411) (lf 3457393) (lf 1153049060572987452) (lf 25840603750411)) (node (lf 105015240155279) (lf 10604019742) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114897932) (lf 1080990368634110054) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419347177) (lf 828740402936217614) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410071) (lf 837765197128482862) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 8043600166933097791534) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134154915848402) (lf 124806381305876) (lf 134154915848402) (lf 134154915848402)) (node (lf 17114783975) (lf 972891874627551252) (lf 17114783975) (lf 17114783975))) (node (node (lf 10625756950164884619280) (lf 1736709) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685107371) (lf 126456051843126) (lf 12685107371) (lf 12685107371)) (node (lf 2089119) (lf 124806381666352) (lf 2089119) (lf 2089119)) (node (lf 3293449) (lf 792721501521838112) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204807) (lf 3162439) (lf 7305757426680649449520) (lf 204807)) (node (lf 12550758563) (lf 9060515936) (lf 12550758563) (lf 12550758563)) (node (lf 15503777987) (lf 15435874404) (lf 15503777987) (lf 15503777987)) (node (lf 1663147) (lf 7231916387398939181068) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 3219847) (lf 7969930297422576746566) (lf 5435957261)) (node (lf 62125695672337) (lf 116558836727838) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027415695) (lf 131948912345184) (lf 14027415695) (lf 14027415695)) (node (lf 974965) (lf 1153049057485979662) (lf 974965) (lf 974965))) (node (node (lf 1302667) (lf 1144009971924451374) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 116559910469678) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1022424877619511318) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 1153009475603660822) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414891845003001860) (lf 15436128358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685107373) (lf 1080963973644058678) (lf 12685107373) (lf 12685107373)) (node (lf 64328477483077) (lf 140750105632828) (lf 64328477483077) (lf 64328477483077)) (node (lf 3293461) (lf 882793494069411872) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384581) (lf 3490135) (lf 1044931877553274928) (lf 1384581)) (node (lf 103915460059277) (lf 138547525812324) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 981901280690257996) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 675618010907705358) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 837756401169678366) (lf 140753058463836) (lf 1543675923)) (node (lf 1080961229026328720) (lf 95669054717996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192781) (lf 1022408384273760268) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056439) (lf 792723697592205332) (lf 2056439) (lf 2056439))) (node (node (lf 18144022421519) (lf 12214255621) (lf 18144022421519) (lf 18144022421519)) (node (lf 9076626847213796245654) (lf 12080382004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900403601495359512) (lf 1022431475360464928) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609606975676) (lf 7674692293861860409366) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 56628540203047) (lf 17046683655) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672815) (lf 981901279482298426) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076843046387410583718) (lf 140752723689542) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260709) (lf 6789149506826970382372) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 8560081973902582349860) (lf 155653)) (node (lf 100617059377319) (lf 112159112298572) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866551) (lf 9298140900131284402234) (lf 140200551866551) (lf 140200551866551)) (node (lf 66528037642343) (lf 140752723771472) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1384601) (lf 3359067) (lf 8560136028093227171896) (lf 1384601)) (node (lf 130304812916909) (lf 1135033558995271782) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012101) (lf 1135023668021133388) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 1044913185855012878) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 918821194462494750) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 112161729380396) (lf 3959857203) (lf 3959857203)) (node (lf 12396716473473078755344) (lf 1022425976460066828) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2056403) (lf 140748494503956) (lf 2056403) (lf 2056403))) (node (node (lf 10805829783) (lf 963870384741597238) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136309) (lf 138550545711156) (lf 66524279136309) (lf 66524279136309)) (node (lf 977398781112287384) (lf 140754333990944) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 14093884496544902529086) (lf 855766398747000854) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204359) (lf 3522869) (lf 8560081975002093977638) (lf 1204359)) (node (lf 3825541157) (lf 14227898375) (lf 3825541157) (lf 3825541157)) (node (lf 13356277955) (lf 1736804) (lf 13356277955) (lf 13356277955)) (node (lf 128108541313192) (lf 6789041407241773760524) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9887652990688889487364) (lf 3457381) (lf 1153049060304551992) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 100066161770526) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698504387) (lf 1035947775290556506) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 1153011674090078222) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488019) (lf 94566926254124) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638464533) (lf 116559776088108) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916739) (lf 1022425976594284558) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 972880879511109652) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 981886982274367546) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717040758936) (lf 1135006070466150452) (lf 101717040758936) (lf 101717040758936)) (node (lf 68725718605901) (lf 1022431475763118118) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249059068) (lf 738678305993293856) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1351813) (lf 3244349) (lf 1153040263003439142) (lf 1351813)) (node (lf 3154485291) (lf 119855827910746) (lf 3154485291) (lf 3154485291)) (node (lf 954873085387358340) (lf 126458467762266) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941731) (lf 7674566187574735667212) (lf 1941731) (lf 1941731))) (node (node (lf 11745239183) (lf 3506547) (lf 972881979291402302) (lf 11745239183)) (node (lf 105015105872015) (lf 139648580960286) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 117654455844950) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 855762000700489742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825475609) (lf 918829990555516974) (lf 3825475609) (lf 3825475609)) (node (lf 1499191) (lf 119858445107246) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 124808529051668) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 140751984590868) (lf 16577650871) (lf 16577650871))) (node (node (lf 2617548835) (lf 14362386518) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504365) (lf 8043699250522946633782) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 1022424879901212728) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 828750298540867616) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598033) (lf 3342663) (lf 1153024870511509552) (lf 598033)) (node (lf 33538393350181) (lf 9060679776) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 131956831289446) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 1153018271025725452) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 3473789) (lf 140750776664134) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 981871586896986142) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1712271) (lf 126451891093604) (lf 1712271) (lf 1712271)) (node (lf 974931) (lf 972859988789870612) (lf 974931) (lf 974931))) (node (node (lf 1532043) (lf 116560313229364) (lf 1532043) (lf 1532043)) (node (lf 135802102669479) (lf 100067638165556) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1044959918186889238) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 1153012774138593302) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99517413499043) (lf 16107233392) (lf 99517413499043) (lf 99517413499043)) (node (lf 16980091061) (lf 14228602938) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 140754334236734) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 1153030366995988512) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155655) (lf 3457325) (lf 1153022670682914852) (lf 155655)) (node (lf 127005875364007) (lf 1035940073541779532) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015642808479) (lf 117661435084876) (lf 105015642808479) (lf 105015642808479)) (node (lf 66528037642341) (lf 118755510943832) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3490139) (lf 855785090444673080) (lf 1138699)) (node (lf 130304812884109) (lf 138547525812344) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769540) (lf 1035940072535146572) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927727) (lf 6789077437138304417806) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836929063844724740) (lf 1035914784774340638) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 11543511084) (lf 12148170915) (lf 12148170915)) (node (lf 16174948557) (lf 1044959917515800588) (lf 16174948557) (lf 16174948557)) (node (lf 1728691) (lf 140748628738068) (lf 1728691) (lf 1728691))) (node (node (lf 88521357582479) (lf 1035927978913873974) (lf 88521357582479) (lf 88521357582479)) (node (lf 66524279119897) (lf 918833286741590068) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311240331416) (lf 1022420480512458788) (lf 119311240331416) (lf 119311240331416)) (node (lf 17249067255) (lf 8560181045397803286550) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 1335435) (lf 3506487) (lf 828753597075750950) (lf 1335435)) (node (lf 7046897705) (lf 138552693284988) (lf 7046897705) (lf 7046897705)) (node (lf 14161633475) (lf 16913170556) (lf 14161633475) (lf 14161633475)) (node (lf 893027) (lf 738667307118788620) (lf 893027) (lf 893027))) (node (node (lf 13758472331) (lf 3359083) (lf 7969930291925018607676) (lf 13758472331)) (node (lf 91277957943849737030778894) (lf 837756398552432670) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 42336231399437) (lf 14227898464) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510795824) (lf 7674638246268285353998) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7895918115861830975622) (lf 1080958477495304236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025196665124454420) (lf 1035922480349102124) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 1044959917650018318) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 936853181466918932) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 102263507681338) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550665770) (lf 954865387798216758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114554583) (lf 1022418282294476848) (lf 17114554583) (lf 17114554583)) (node (lf 3416479) (lf 7010510433512864399392) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 3350935) (lf 6936804530807277813808) (lf 188423)) (node (lf 11745468587) (lf 1080983766262743130) (lf 11745468587) (lf 11745468587)) (node (lf 56630687899719) (lf 139652607492186) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958115) (lf 6789140486433576091660) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 3408249) (lf 7674737355146901635140) (lf 1187857)) (node (lf 8781442908838841073806) (lf 918821192113684510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 936861435992506508) (lf 1035947767908532314) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419117745) (lf 936826793993306126) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12416393367) (lf 95666572099630) (lf 12416393367) (lf 12416393367)) (node (lf 34638307680279) (lf 131953073193006) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511405016791359471638) (lf 17181925396) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466164312) (lf 6125039690877872898070) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (node (lf 1423171021246464044) (lf 116560447340598) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1585320401054597152) (lf 1044959920468590648) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244303) (lf 7969840204539308245024) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869320014184452) (lf 3211601) (lf 1153029268558086192) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 126452897726564) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416069) (lf 16107110512) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 1153024868095590412) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 3383707) (lf 1153040265822011472) (lf 11879456909)) (node (lf 132503030849705) (lf 1144001175227203614) (lf 132503030849705) (lf 132503030849705)) (node (lf 1958087) (lf 1144052852273938552) (lf 1958087) (lf 1958087)) (node (lf 679987) (lf 828750296124751892) (lf 679987) (lf 679987))) (node (node (lf 981886983952547978) (lf 98962757812231) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 105015642742935) (lf 7896044232040197341236) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1022408385615937568) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 1153018271696814102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 810740302977712260) (lf 1106040) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 34638576148527) (lf 12483067962) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407277777063) (lf 124807723843652) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178785) (lf 1153035864554209312) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 1153025969217847332) (lf 548875)) (node (lf 8486322024707362447494) (lf 112159246712908) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 860289795624386718) (lf 126457528238156) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66527500738601) (lf 127558583386204) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476770955) (lf 3375457) (lf 7969930289725995352120) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 95668115193886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12175256454401242972170) (lf 117661972037718) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1974511) (lf 8559964868217642598414) (lf 1974511) (lf 1974511))) (node (node (lf 30238650343447) (lf 1144001175697211422) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 11543707692) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579089) (lf 1022399588314824718) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131109) (lf 972874282441244692) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805829775) (lf 12482723847) (lf 10805829775) (lf 10805829775)) (node (lf 11511308765289750265880) (lf 981901279079645236) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1558312547454246994) (lf 1022435873675477028) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 17249067199) (lf 8560226081394077073430) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1597603) (lf 3277113) (lf 1153024869840420902) (lf 1597603)) (node (lf 15637749927) (lf 117656804655190) (lf 15637749927) (lf 15637749927)) (node (lf 11953832472922519257092) (lf 14362116182) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1007727) (lf 140746883760140) (lf 1007727) (lf 1007727))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 972880879779774524) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 117658348077086) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132458639373) (lf 126458065109092) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303419363537) (lf 1153018271159943182) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253401) (lf 1135001673023848492) (lf 1253401) (lf 1253401)) (node (lf 134702859493557) (lf 810743597149618222) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771141) (lf 124805307432980) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798679) (lf 936857579513495572) (lf 7986798679) (lf 7986798679))) (node (node (lf 10625756950164884619280) (lf 1144016568994218042) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11585104751532957909034) (lf 119858981978166) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114554527) (lf 1022425978875985968) (lf 17114554527) (lf 17114554527)) (node (lf 3211529) (lf 6936768493214165762080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3227973) (lf 1153022671488221232) (lf 1237127)) (node (lf 11745452195) (lf 1135026961925505114) (lf 11745452195) (lf 11745452195)) (node (lf 12027736550504451858438) (lf 983136) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1859787) (lf 6789149493632830849036) (lf 1859787) (lf 1859787))) (node (node (lf 5435957263) (lf 3506553) (lf 1153040265016705092) (lf 5435957263)) (node (lf 1450033) (lf 981901277603250206) (lf 1450033) (lf 1450033)) (node (lf 1062963875027648652) (lf 1135026961187274842) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445818464107209818288) (lf 1153040261392826382) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14564139161) (lf 1080959577141149742) (lf 14564139161) (lf 14564139161)) (node (lf 93696104703966975552176150) (lf 963886880167477294) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384967) (lf 1022413882503069718) (lf 14564384967) (lf 14564384967)) (node (lf 1040507) (lf 7969714098252183502870) (lf 1040507) (lf 1040507))) (node (node (lf 55528894341157) (lf 1106016) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665325) (lf 1080963973644025910) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892579) (lf 1022424880169648188) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 7969849211738563002400) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3359063) (lf 1153035865627951152) (lf 1646727)) (node (lf 103915728511147) (lf 8926462052) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047094345) (lf 17046683768) (lf 7047094345) (lf 7047094345)) (node (lf 16980517101) (lf 1153040261258608652) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027202705) (lf 3506559) (lf 1044953867785830488) (lf 14027202705)) (node (lf 797232803100295312) (lf 1035914783767707678) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1712209) (lf 1022399588180606988) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 87967104499732) (lf 2007267) (lf 2007267))) (node (node (lf 12684894349) (lf 98964099989511) (lf 12684894349) (lf 12684894349)) (node (lf 7010591510958326464662) (lf 14228553780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 1022421579755667488) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304224653501) (lf 828744800982728726) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 30239724216359) (lf 16912539772) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705583) (lf 138550948364346) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805189808295) (lf 1022435875957178438) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326241) (lf 1044923081460252704) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 140748494962724) (lf 1138821)) (node (lf 3288670247) (lf 117661972357206) (lf 3288670247) (lf 3288670247)) (node (lf 1144019320927797406) (lf 139651667968076) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 132506789404841) (lf 140753059471464) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624270987) (lf 3514795) (lf 972878680756518968) (lf 13624270987)) (node (lf 26941189349415) (lf 98966650126366) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 1135024768069632086) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 7674566188674247294990) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517438318590189256710) (lf 11543814188) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 918828890037256236) (lf 1482805) (lf 1482805)) (node (lf 5839151123) (lf 1022413881966198798) (lf 5839151123) (lf 5839151123)) (node (lf 7852564533) (lf 101161244229652) (lf 7852564533) (lf 7852564533))) (node (node (lf 1302679) (lf 116560715882554) (lf 1302679) (lf 1302679)) (node (lf 833265998702641304) (lf 963869282746941492) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1794259) (lf 140754334023716) (lf 1794259) (lf 1794259)) (node (lf 9445881521099734106302) (lf 140747555438614) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 172037) (lf 3440955) (lf 1153025969352065062) (lf 172037)) (node (lf 12416589993) (lf 1080981567373705302) (lf 12416589993) (lf 12416589993)) (node (lf 117111747289283) (lf 138552827412566) (lf 117111747289283) (lf 117111747289283)) (node (lf 811051) (lf 8559964867118130970636) (lf 811051) (lf 811051))) (node (node (lf 81604190059559036492267526) (lf 3482023) (lf 1153030369009254462) (lf 81604190059559036492267526)) (node (lf 131404458762415) (lf 126454441230366) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082885) (lf 126458065256550) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057856721) (lf 8560117990604973473806) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972893719) (lf 837765197262700590) (lf 5972893719) (lf 5972893719)) (node (lf 1098981675520925874) (lf 102266258800686) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098997070630109380) (lf 124806918242324) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783959) (lf 114355383959572) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297089471455625232) (lf 1736837) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325107) (lf 131953610063926) (lf 12819325107) (lf 12819325107)) (node (lf 139652608213150) (lf 1044959919931719728) (lf 139652608213150) (lf 139652608213150)) (node (lf 3326217) (lf 1153018272367902752) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335879) (lf 3211591) (lf 7674692308155511570480) (lf 335879)) (node (lf 12550758539) (lf 126452763508832) (lf 12550758539) (lf 12550758539)) (node (lf 127008023044291) (lf 16107044964) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023323630321834) (lf 7674638245168773726220) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288604689) (lf 3375485) (lf 936857580318883910) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 1135023664934125598) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712327) (lf 138546787418208) (lf 1712327) (lf 1712327)) (node (lf 958563) (lf 720658405899026452) (lf 958563) (lf 958563))) (node (node (lf 1532063) (lf 12080685108) (lf 1532063) (lf 1532063)) (node (lf 105015777091751) (lf 1135023666007867438) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 1022425977131155478) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 7010510428015306260502) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414894044026257412) (lf 15435874311) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100906021037) (lf 1035927977907241014) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731139018789) (lf 140754334220348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 1153029267484344352) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3211609) (lf 140749300269104) (lf 1646725)) (node (lf 103915728511141) (lf 1080990361923141639) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270279) (lf 116561923539020) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 720654007852498958) (lf 16980484269) (lf 16980484269))) (node (node (lf 3422724115) (lf 10603446277) (lf 3422724115) (lf 3422724115)) (node (lf 1080961229026295952) (lf 98967589650476) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62128917192777) (lf 1022413881831981068) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 882795691481792532) (lf 2023651) (lf 2023651))) (node (node (lf 34636831121431) (lf 12214902838) (lf 34636831121431) (lf 34636831121431)) (node (lf 9076653869361651826838) (lf 12080414772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987383320) (lf 1022435873407041568) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1153060609606910140) (lf 846759199492243478) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88858040197222780681601030) (lf 17046757502) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216672799) (lf 116560715579450) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870067985174806694) (lf 1022435876628267088) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 6789194542823244169252) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 1153018272636338212) (lf 286725)) (node (lf 127005875314855) (lf 112159246516300) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911243935) (lf 1080966172667281466) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454243913) (lf 140754334384208) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1646745) (lf 3391835) (lf 1153024871048380472) (lf 1646745)) (node (lf 130304007577741) (lf 1135039056419192944) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564335817) (lf 1035940071327137868) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 140747017977870) (lf 8523751535) (lf 8523751535))) (node (node (lf 1466515) (lf 963857190736281630) (lf 1466515) (lf 1466515)) (node (lf 3959873587) (lf 14228488236) (lf 3959873587) (lf 3959873587)) (node (lf 12396716473473078722576) (lf 1022431474018287628) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056371) (lf 936839987327189012) (lf 2056371) (lf 2056371))) (node (node (lf 10805829775) (lf 100064484393014) (lf 10805829775) (lf 10805829775)) (node (lf 66524279136297) (lf 139650057355316) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311374647448) (lf 1022408385884373028) (lf 119311374647448) (lf 119311374647448)) (node (lf 1720444884832141374) (lf 8560145016600784257046) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1335431) (lf 3408183) (lf 1153018272770555942) (lf 1335431)) (node (lf 7046766629) (lf 14228185188) (lf 7046766629) (lf 7046766629)) (node (lf 13624713411) (lf 15436775526) (lf 13624713411) (lf 13624713411)) (node (lf 1080992019110232232) (lf 7674485122781442850828) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887797105876965343236) (lf 3539301) (lf 1153025970828460092) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 7527091324072197799966) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504331) (lf 1080983771564343386) (lf 14698504331) (lf 14698504331)) (node (lf 62129454063665) (lf 1153012773601722382) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 94567060471852) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661720085) (lf 1035944474071318572) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916691) (lf 1022431474152505358) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 103360267517972) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671546511) (lf 981886982408585274) (lf 10671546511) (lf 10671546511)) (node (lf 101716906541208) (lf 1135006070466183220) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725987057741) (lf 1022435873809694758) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304291885296) (lf 8560027928508030550048) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1613957) (lf 3277117) (lf 1044926379995136038) (lf 1613957)) (node (lf 3959791659) (lf 119855693725786) (lf 3959791659) (lf 3959791659)) (node (lf 954875284410613892) (lf 131956025983066) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056429) (lf 8560009903114404757516) (lf 2056429) (lf 2056429))) (node (node (lf 11745222795) (lf 3539315) (lf 1153040264614051902) (lf 11745222795)) (node (lf 131403384938639) (lf 954875281792401438) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 1135024762163822678) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419314385) (lf 1153025967741452302) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5972959257) (lf 116559910576174) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930791) (lf 11677728814) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 15234465812) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440295481) (lf 127550328897556) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 116560447176758) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401323098192) (lf 1022431476971077688) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293453) (lf 8560118000500578123808) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335897) (lf 3162443) (lf 1153025970023153712) (lf 335897)) (node (lf 26941055082509) (lf 138547391594592) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 15436021862) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 7674674273965792755724) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 3506557) (lf 1153049061244076102) (lf 11879456911)) (node (lf 97318524526761) (lf 9298140884738121613342) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040730767) (lf 1135033558256894052) (lf 16040730767) (lf 16040730767)) (node (lf 974899) (lf 1044917583901540372) (lf 974899) (lf 974899))) (node (node (lf 1794187) (lf 981883683739484212) (lf 1794187) (lf 1794187)) (node (lf 135802102669463) (lf 954863188640710708) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650887) (lf 140752723296278) (lf 16577650887) (lf 16577650887)) (node (lf 68727329235005) (lf 6789194535126662774806) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99517413531813) (lf 983045) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091053) (lf 117660227125306) (lf 16980091053) (lf 16980091053)) (node (lf 57731273252903) (lf 1022425980218163268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293463) (lf 7969930276531855818784) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548871) (lf 3522861) (lf 7674692301558441803812) (lf 548871)) (node (lf 6715398561535624495238) (lf 1080976069681348684) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551833775) (lf 119860458373196) (lf 140200551833775) (lf 140200551833775)) (node (lf 62129454227529) (lf 1044959922616074328) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1006739467) (lf 3539291) (lf 8560145035292481929272) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 139647037456504) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 9372026965513663807564) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 7010438366023221690382) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243022085866012676) (lf 1080950781048127518) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12148170899) (lf 11543543852) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 140752723214348) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056518695862450) (lf 828759092217905172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282391) (lf 1135007170581987382) (lf 105014166282391) (lf 105014166282391)) (node (lf 11511025036863824265240) (lf 8486421107193269551156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 1022424878559035428) (lf 1794139) (lf 1794139)) (node (lf 141304358953151) (lf 1153030366324899862) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597579) (lf 3178809) (lf 8560118003799113007142) (lf 1597579)) (node (lf 11342766245) (lf 139652204896382) (lf 11342766245) (lf 11342766245)) (node (lf 8338874188302428700867) (lf 17047388286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 792710503452540940) (lf 893003) (lf 893003))) (node (node (lf 11611021453) (lf 3391851) (lf 936852082760745020) (lf 11611021453)) (node (lf 97318524510375) (lf 8855274911780210950174) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132727140421) (lf 126458065109088) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488242360368) (lf 7969786151448175050766) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7896026202252887867526) (lf 1080958476085460999) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447603) (lf 6715425586424339398702) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569875) (lf 140752723230734) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 1044939574134423572) (lf 8523800679) (lf 8523800679))) (node (node (lf 53328528793625) (lf 102263641899066) (lf 53328528793625) (lf 53328528793625)) (node (lf 11585104751533025091634) (lf 112162400469046) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14698602655) (lf 1022420481317765168) (lf 14698602655) (lf 14698602655)) (node (lf 3514795) (lf 7674593220167616217120) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3547567) (lf 7674674293757002055728) (lf 319495)) (node (lf 11611234467) (lf 1080983766396960858) (lf 11611234467) (lf 11611234467)) (node (lf 12027664485213765386246) (lf 819296) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2056431) (lf 7674584201973245181964) (lf 2056431) (lf 2056431))) (node (node (lf 1140973581) (lf 3424633) (lf 8560181070686570725444) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 918821193455861790) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 1135026961187078234) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107210014928) (lf 8560226076996030562318) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14563877015) (lf 95666572132398) (lf 14563877015) (lf 14563877015)) (node (lf 34638307581975) (lf 11677925422) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713690646) (lf 1022405086409916438) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13872496543863466164280) (lf 6789122477532624715798) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8338730055520019054755) (lf 786437) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1423205656064114740) (lf 963870383869182006) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1859683) (lf 1130531062167699512) (lf 1859683) (lf 1859683)) (node (lf 3260687) (lf 846764697050382368) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187975) (lf 3244369) (lf 1153030368069730352) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 131950321729636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286981) (lf 138554572243056) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 1153029266142167052) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 3408255) (lf 1044949469739319376) (lf 14026940557)) (node (lf 132503030849681) (lf 1035914782559731742) (lf 132503030849681) (lf 132503030849681)) (node (lf 1630351) (lf 124807724097604) (lf 1630351) (lf 1630351)) (node (lf 111830139851395718072385586) (lf 846764694902669332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1319053) (lf 1080962875541815348) (lf 1319053) (lf 1319053)) (node (lf 135802505322663) (lf 837768493448773684) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 1022413883174158368) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675216444) (lf 7010591492808599076886) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 810742502000967812) (lf 16912449541) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 34638576148511) (lf 126456320278586) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805324288199) (lf 1044959921273897028) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211553) (lf 972865486616985632) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 8560226089090658467876) (lf 286739)) (node (lf 8486322024707295297670) (lf 1135019265209892940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1144019321196298414) (lf 131955086458956) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 66528037642313) (lf 17180680284) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3408225) (lf 936849883737489464) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 7527055295275178770462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 117661972070486) (lf 1679563) (lf 1679563)) (node (lf 16175194287) (lf 1153003977508569102) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650327059) (lf 1144001175831429150) (lf 30238650327059) (lf 30238650327059)) (node (lf 12550824099) (lf 138550008840236) (lf 12550824099) (lf 12550824099)) (node (lf 1080978823225868432) (lf 1022405085873045518) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121131061) (lf 96763197653012) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819112095) (lf 12483354682) (lf 12819112095) (lf 12819112095)) (node (lf 11511308765289616048152) (lf 116560312926260) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558312547454246986) (lf 124805576359972) (lf 1558312547454246986) (lf 1558312547454246986)) (node (lf 17114783983) (lf 1153035863883120662) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 7674701309857208188966) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 117656670470230) (lf 11879653541) (lf 11879653541)) (node (lf 97926681079912863791333380) (lf 126458199326806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909387) (lf 5903633720499123699724) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 3408241) (lf 1153040264479834172) (lf 1171471)) (node (lf 97318524477583) (lf 119857371365406) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 131955623329892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419363505) (lf 7010591488410552565774) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677910037) (lf 1135001673158066220) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 100067235512366) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109380) (lf 124805575901204) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986798647) (lf 1044943972181000212) (lf 7986798647) (lf 7986798647))) (node (node (lf 1297089471455674392) (lf 13691297868) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12819341499) (lf 12214599734) (lf 12819341499) (lf 12819341499)) (node (lf 2089175) (lf 1022431476434206768) (lf 2089175) (lf 2089175)) (node (lf 3227913) (lf 7674638256163890004000) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3260741) (lf 7010609521500759752752) (lf 1368199)) (node (lf 12550791339) (lf 1144034161180262490) (lf 12550791339) (lf 12550791339)) (node (lf 127008023060679) (lf 16912449632) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859755) (lf 6789194529629104635916) (lf 1859755) (lf 1859755))) (node (node (lf 2214731789) (lf 3539321) (lf 140750642446404) (lf 2214731789)) (node (lf 62125695688749) (lf 116558836531230) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027415751) (lf 9372081016405773746266) (lf 14027415751) (lf 14027415751)) (node (lf 9445818464106941382832) (lf 1044913185855602702) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 972878685320454294) (lf 95666572296238) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 93696104730988573316399126) (lf 981901278676992046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577667287) (lf 1022418280549646358) (lf 16577667287) (lf 16577667287)) (node (lf 1007707) (lf 720658409925640214) (lf 1007707) (lf 1007707))) (node (node (lf 88253503491431971867082756) (lf 1089636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685107381) (lf 1135007169977778230) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 1022431477239513148) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 855771896305139744) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187973) (lf 3408215) (lf 972874282710007856) (lf 1187973)) (node (lf 97318390292621) (lf 9060679780) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047159881) (lf 139654889193596) (lf 7047159881) (lf 7047159881)) (node (lf 16175177933) (lf 140746884349964) (lf 16175177933) (lf 16175177933))) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 140751984623704) (lf 7674638256168252850316)) (node (lf 1080961229026328744) (lf 9372026940224896368670) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53331750395977) (lf 1022405085738827788) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 1044923081459761172) (lf 2007251) (lf 2007251))) (node (node (lf 12617777292) (lf 1135006071070359604) (lf 12617777292) (lf 12617777292)) (node (lf 9076653869361651925158) (lf 117659824472116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 1022424878290599968) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153060609606975724) (lf 8560117995003019984918) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 56628003282983) (lf 17046683653) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823216705567) (lf 139650460008506) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870068535266394310) (lf 124807858061382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 140748226527264) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1153049058962374692) (lf 1204357)) (node (lf 3825541159) (lf 14227865607) (lf 3825541159) (lf 3825541159)) (node (lf 1597507) (lf 14363033686) (lf 1597507) (lf 1597507)) (node (lf 131957033582792) (lf 140754334580840) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1400971) (lf 3375461) (lf 1153040264211398712) (lf 1400971)) (node (lf 26941189349391) (lf 810734800788160542) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663171) (lf 1144031967324389462) (lf 1663171) (lf 1663171)) (node (lf 2089199) (lf 720654011879129102) (lf 2089199) (lf 2089199))) (node (node (lf 84023517546404981246148614) (lf 11543830572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538930286643) (lf 963886880033259564) (lf 33538930286643) (lf 33538930286643)) (node (lf 6107586579) (lf 1022418280012775438) (lf 6107586579) (lf 6107586579)) (node (lf 16980549845) (lf 1044936275599491092) (lf 16980549845) (lf 16980549845))) (node (node (lf 12819095695) (lf 116560715898938) (lf 12819095695) (lf 12819095695)) (node (lf 101717040857256) (lf 963869284357554228) (lf 101717040857256) (lf 101717040857256)) (node (lf 1794251) (lf 1022413883576811558) (lf 1794251) (lf 1794251)) (node (lf 141304359002353) (lf 1153049058022850582) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 303109) (lf 3473723) (lf 8560181054193896308774) (lf 303109)) (node (lf 15637815465) (lf 117656804851798) (lf 15637815465) (lf 15637815465)) (node (lf 117111747322053) (lf 139652339056726) (lf 117111747322053) (lf 117111747322053)) (node (lf 614443) (lf 1153003977374351372) (lf 614443) (lf 614443))) (node (node (lf 9961376916589078724614) (lf 3359091) (lf 7969930293024530235454) (lf 9961376916589078724614)) (node (lf 131403519221903) (lf 131951999451166) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 131955623395440) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856689) (lf 1153022669206519822) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214797333) (lf 11678031918) (lf 2214797333) (lf 2214797333)) (node (lf 1098979476296319140) (lf 112161863598126) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134154714497220) (lf 124807186710548) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114783927) (lf 1044949469739221012) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805829785) (lf 1736711) (lf 10805829785) (lf 10805829785)) (node (lf 12819325099) (lf 12214796342) (lf 12819325099) (lf 12819325099)) (node (lf 53332555800657) (lf 140752723509296) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178765) (lf 6936804522011184791584) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204805) (lf 3227975) (lf 7969840213335401267248) (lf 204805)) (node (lf 6862972516324592599178) (lf 126452897726560) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15503909063) (lf 983140) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 7969786150348663422988) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 3391869) (lf 1153035867104346182) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 963857188119035934) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040730823) (lf 1080990361923141728) (lf 16040730823) (lf 16040730823)) (node (lf 958547) (lf 828744798566531092) (lf 958547) (lf 958547))) (node (node (lf 1794207) (lf 12080021511) (lf 1794207) (lf 1794207)) (node (lf 105015777091735) (lf 1035923578652721198) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 1022431474689376278) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 7674593214670058078230) (lf 2056411) (lf 2056411))) (node (node (lf 88255274414894044227608580) (lf 15436144742) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 16980091067) (lf 9298239977124063477814) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280644) (lf 1022424880303865918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 7674737335355692335136) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3227993) (lf 1153049059767681072) (lf 1253521)) (node (lf 97318390243469) (lf 1080990363466727526) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 116561923571788) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 792711602964168718) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570207763) (lf 10604290078) (lf 5570207763) (lf 5570207763)) (node (lf 1080961228892078224) (lf 954862088592195628) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12396716473473078755400) (lf 1130500272888872972) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2023635) (lf 936838887815544852) (lf 2023635) (lf 2023635))) (node (node (lf 34636831121423) (lf 12214255623) (lf 34636831121423) (lf 34636831121423)) (node (lf 9076653868811560468630) (lf 126455917625396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 124805307924512) (lf 119311441764553) (lf 119311441764553)) (node (lf 1139548161054703804) (lf 8560136009401529499670) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88859811084653856798556166) (lf 116561923858508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216607263) (lf 1080980471284629562) (lf 69823216607263) (lf 69823216607263)) (node (lf 1908841) (lf 124808529150032) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 6936768495413189017636) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 7674674287159932289060) (lf 548869)) (node (lf 100617059360931) (lf 112159112331340) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551866543) (lf 9372026955618059157562) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243881) (lf 118753900331096) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1646761) (lf 3440987) (lf 7674701319752812838968) (lf 1646761)) (node (lf 103915460010125) (lf 1135039056553410672) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638077641) (lf 1035940071327170636) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 5903633721598635327502) (lf 7584210991) (lf 7584210991))) (node (node (lf 1728659) (lf 981871589245796382) (lf 1728659) (lf 1728659)) (node (lf 12282405043) (lf 117659287601196) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461164236816) (lf 1022435872064864268) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859795) (lf 91265639432212) (lf 1859795) (lf 1859795))) (node (node (lf 12819112095) (lf 100064618643510) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136281) (lf 8043699249423435006004) (lf 66524279136281) (lf 66524279136281)) (node (lf 977398781112287384) (lf 1022413883442593828) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1720444884832075838) (lf 1153025968278323222) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1597575) (lf 3424567) (lf 7231952430489609371686) (lf 1597575)) (node (lf 3825606697) (lf 131955623518320) (lf 3825606697) (lf 3825606697)) (node (lf 14161584323) (lf 16107864176) (lf 14161584323) (lf 14161584323)) (node (lf 131957033337000) (lf 1152999579327774732) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 9887797121270329483268) (lf 3359079) (lf 1153029269363392572) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 8043600158137004769310) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 119860995489882) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992464) (lf 6789194530728616263694) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782210711) (lf 94566926286892) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593337380) (lf 116559776251948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 1022435872199081998) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 1044938474622779412) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095703) (lf 102263507648570) (lf 12819095703) (lf 12819095703)) (node (lf 1531963) (lf 1144013269855141940) (lf 1531963) (lf 1531963)) (node (lf 1567305453124927564) (lf 124805710577702) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 17249059056) (lf 1153011675298037792) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1105927) (lf 3309885) (lf 140748629180454) (lf 1105927)) (node (lf 3959808043) (lf 119855827943514) (lf 3959808043) (lf 3959808043)) (node (lf 954875284611965060) (lf 14630715482) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1941707) (lf 1153009474932572172) (lf 1941707) (lf 1941707))) (node (node (lf 11745353871) (lf 3252619) (lf 140750239793214) (lf 11745353871)) (node (lf 7010555477762724118670) (lf 8043699237328807100446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 9372026971011221946454) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419314353) (lf 1153029266276384782) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5973155865) (lf 963865986829303854) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930775) (lf 11677761582) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788998) (lf 127558583386132) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528305946681) (lf 17180622868) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11476967587) (lf 14630821978) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 1035944474742407222) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401323098144) (lf 1022435875017654328) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162383) (lf 1153022670414479392) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598041) (lf 3375437) (lf 7674728336952530599984) (lf 598041)) (node (lf 33538393350157) (lf 138547525812320) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286983) (lf 138553901154406) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 8560117989505461846028) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 3539325) (lf 972891874896052304) (lf 14026940559)) (node (lf 97318524526737) (lf 86868130267166) (lf 97318524526737) (lf 97318524526737)) (node (lf 1663175) (lf 138546787582052) (lf 1663175) (lf 1663175)) (node (lf 811091) (lf 140747554865172) (lf 811091) (lf 811091))) (node (node (lf 1794235) (lf 98964972765236) (lf 1794235) (lf 1794235)) (node (lf 105015642841239) (lf 819754096281436212) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430036119) (lf 140754333909014) (lf 14430036119) (lf 14430036119)) (node (lf 68726792364093) (lf 6936768487716607623190) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6641602578041397330052) (lf 1089656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1135011022429913260) (lf 119859250413626) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798918) (lf 1022431477776384068) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326231) (lf 936836689597956128) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 846766896073637924) (lf 155659)) (node (lf 8486285992611741450374) (lf 1080976069815566412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551833759) (lf 13690994764) (lf 140200551833759) (lf 140200551833759)) (node (lf 62129454227497) (lf 140752723837016) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9597722763) (lf 3277149) (lf 1153025970560024632) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 94568603549726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107537483) (lf 1135019264605880396) (lf 6107537483) (lf 6107537483)) (node (lf 16175194343) (lf 7305586271203111387150) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243022086067363844) (lf 86870479274014) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12550856883) (lf 126455380754476) (lf 12550856883) (lf 12550856883)) (node (lf 16174948553) (lf 140754333827084) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 846773490995822612) (lf 2007157) (lf 2007157))) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (node (lf 11511308765289750364184) (lf 918833288083767348) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 51133398278219) (lf 1022425978070679588) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249067247) (lf 7969930271034297679894) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1335443) (lf 3211577) (lf 1153022670817132582) (lf 1335443)) (node (lf 11879653543) (lf 139652204912766) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 936825693675880460) (lf 892971) (lf 892971))) (node (node (lf 13758505101) (lf 3457387) (lf 8560226102284798001212) (lf 13758505101)) (node (lf 105015240155307) (lf 112160789856286) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535388872717) (lf 131955623329888) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312604388730732592) (lf 792711605917188110) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7896026205551489900678) (lf 1080958477629521964) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973740197) (lf 98967723868206) (lf 101716973740197) (lf 101716973740197)) (node (lf 8043744303020015894674) (lf 140754333843470) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800663) (lf 140750239547412) (lf 8523800663) (lf 8523800663))) (node (node (lf 53328528793617) (lf 1080966174210916410) (lf 53328528793617) (lf 53328528793617)) (node (lf 11585104751533025091626) (lf 14228570166) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 2089179) (lf 1130506872374657072) (lf 2089179) (lf 2089179)) (node (lf 3383707) (lf 8560036935707285307424) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3178821) (lf 828759094633889840) (lf 581639)) (node (lf 12550774955) (lf 119855693889626) (lf 12550774955) (lf 12550774955)) (node (lf 12027736542807803314182) (lf 15435874400) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958091) (lf 1153011673955860492) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 3449251) (lf 8560226106682844512324) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 9298077834343338311710) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062963875027697804) (lf 119854821310554) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445818464107210014896) (lf 1153035863346249742) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416458905) (lf 1035923580867362862) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855654) (lf 138550143057966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384979) (lf 1022407285433204758) (lf 14564384979) (lf 14564384979)) (node (lf 13872496543863466033208) (lf 7010483406417541988374) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 1089632) (lf 1351717) (lf 1351717)) (node (lf 1423205656064114732) (lf 9298122883533751631926) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 827491) (lf 140749837197368) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 1153024869437767712) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253511) (lf 3260753) (lf 7969930285327948841008) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 131948912345095) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 139654083887216) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 8560226075896518934540) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 3441023) (lf 140751447752784) (lf 11879587985)) (node (lf 132503030833321) (lf 86869472477214) (lf 132503030833321) (lf 132503030833321)) (node (lf 1958031) (lf 1022395190134030348) (lf 1958031) (lf 1958031)) (node (lf 2023669) (lf 936836688792256532) (lf 2023669) (lf 2023669))) (node (node (lf 1548449) (lf 1080962875676033076) (lf 1548449) (lf 1548449)) (node (lf 135802505322647) (lf 9297996781644673400884) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1022418281220735008) (lf 1777753) (lf 1777753)) (node (lf 14020088513050138345532) (lf 7674674279463350894614) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 810742502202318980) (lf 16912523388) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 69823216705591) (lf 131953878499386) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 140752723673156) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 8560262115688654241824) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3260721) (lf 1153035864822644772) (lf 548883)) (node (lf 1384489) (lf 1135019265344110668) (lf 1384489) (lf 1384489)) (node (lf 1144019321196298398) (lf 13691191372) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 66528037642281) (lf 17181728860) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171595) (lf 3473761) (lf 8560226100085774745656) (lf 1171595)) (node (lf 8707709976289488437388) (lf 8043564129339985739806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980291) (lf 1035945576267300950) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 6493974567954688507918) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832447049751) (lf 783720902222528556) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 139649520484396) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 1022407284896333838) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 140749299908628) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546511) (lf 918836587491065914) (lf 10671546511) (lf 10671546511)) (node (lf 101717107974313) (lf 116560312959028) (lf 101717107974313) (lf 101717107974313)) (node (lf 12765696388745191374922) (lf 1044959919126413348) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17114783935) (lf 1153040261929697302) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1089541) (lf 3359035) (lf 855775194840023078) (lf 1089541)) (node (lf 12416524453) (lf 1035945571099918422) (lf 12416524453) (lf 12416524453)) (node (lf 11953940559313576148996) (lf 131955757547606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909355) (lf 6493929530858903093260) (lf 909355) (lf 909355))) (node (node (lf 25840603766799) (lf 3441009) (lf 140750105575484) (lf 25840603766799)) (node (lf 131403519221927) (lf 10603986974) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 14228062308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507191877809) (lf 7969822180245194080270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797335) (lf 810743599498428462) (lf 2214797335) (lf 2214797335)) (node (lf 846777897163571364) (lf 7527091332868290822190) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118761551708356) (lf 124805710135316) (lf 118761551708356) (lf 118761551708356)) (node (lf 7986667575) (lf 140750776483860) (lf 7986667575) (lf 7986667575))) (node (node (lf 1297089471455674384) (lf 13691314252) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12685107379) (lf 12214632502) (lf 12685107379) (lf 12685107379)) (node (lf 1761439) (lf 1022435874480783408) (lf 1761439) (lf 1761439)) (node (lf 3260681) (lf 7969786161343779700768) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3342661) (lf 7231970450385677025328) (lf 1630343)) (node (lf 11745452171) (lf 8926298208) (lf 11745452171) (lf 11745452171)) (node (lf 14430036163) (lf 17046683744) (lf 14430036163) (lf 14430036163)) (node (lf 2056363) (lf 6936768482219049484300) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 3187075) (lf 1153049061109858372) (lf 3288473613)) (node (lf 62125695672361) (lf 116558836563998) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712331) (lf 126450683117664) (lf 1712331) (lf 1712331)) (node (lf 9445818463007429755056) (lf 140747018567694) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302675) (lf 1135002772669693998) (lf 1302675) (lf 1302675)) (node (lf 105015777091763) (lf 116559910273070) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384919) (lf 1022421579084578838) (lf 14564384919) (lf 14564384919)) (node (lf 1007675) (lf 8560009908611962896406) (lf 1007675) (lf 1007675))) (node (node (lf 88255274378863047984037892) (lf 1106020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021045) (lf 1035927976699265078) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 1044959920737026108) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 1153025968949411872) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3424599) (lf 1153040263674527792) (lf 1253509)) (node (lf 95119232770189) (lf 138547391594596) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 963886882180743244) (lf 13490512069) (lf 13490512069)) (node (lf 16175177901) (lf 1153049057351761932) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 14228168711) (lf 1153049062452035672) (lf 1204243)) (node (lf 8855234388183685070992) (lf 1134993975838441502) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62127843418185) (lf 1022407284762116108) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007219) (lf 140748226035732) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 837769595174993974) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925142) (lf 119858847760436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438467608) (lf 1022425977802244128) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445872513900345131196) (lf 1153022669743390742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 56628540153895) (lf 17046741118) (lf 56628540153895) (lf 56628540153895)) (node (lf 34638307647519) (lf 8855355991966666555450) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076870068535266394278) (lf 1044959921408114758) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227941) (lf 1153049058693939232) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 6789194543922755797030) (lf 1335429)) (node (lf 7046766631) (lf 14228185184) (lf 7046766631) (lf 7046766631)) (node (lf 4765294659) (lf 14631469146) (lf 4765294659) (lf 4765294659)) (node (lf 131957033582760) (lf 5903597691702104670220) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1663115) (lf 3391845) (lf 1044936275599786040) (lf 1663115)) (node (lf 34637904994343) (lf 810734802398773278) (lf 34637904994343) (lf 34637904994343)) (node (lf 1794251) (lf 119860995293274) (lf 1794251) (lf 1794251)) (node (lf 17114718383) (lf 8560009904213916385294) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517546408279848181766) (lf 918828890909671468) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33538930286629) (lf 981901278542774316) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150867) (lf 1022421578547707918) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 140749836845076) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302671) (lf 963872583764852794) (lf 1302671) (lf 1302671)) (node (lf 101717040857240) (lf 9371909858729212428340) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555817037) (lf 1022424878693253158) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304291885296) (lf 6789140497428692369440) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 565253) (lf 3506491) (lf 8560226090190170095654) (lf 565253)) (node (lf 15637881001) (lf 1135024762902249558) (lf 15637881001) (lf 15637881001)) (node (lf 7822338331541218279556) (lf 14630518874) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 109412288176133264657432618) (lf 6493974566855176880140) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961448974183116652550) (lf 3391859) (lf 936853182272372798) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 10604183582) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 138552693194872) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419347153) (lf 846754801445732366) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410069) (lf 11677319175) (lf 3825410069) (lf 3825410069)) (node (lf 1098981675319574692) (lf 14228504622) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134154915848388) (lf 124807723646996) (lf 134154915848388) (lf 134154915848388)) (node (lf 16577781975) (lf 140751447654420) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805829777) (lf 1736839) (lf 10805829777) (lf 10805829777)) (node (lf 9224227824150620029098) (lf 138550679928886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800609) (lf 140754334122032) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195149) (lf 7010591498306157215776) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204817) (lf 3260743) (lf 846773493143404592) (lf 204817)) (node (lf 1417261) (lf 131950321729632) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 16912449636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 792710506405560332) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 3416479) (lf 1153040265150922822) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 963857188387471390) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027382927) (lf 1135033558256894048) (lf 14027382927) (lf 14027382927)) (node (lf 958515) (lf 855766396733407252) (lf 958515) (lf 958515))) (node (node (lf 1532051) (lf 12080701492) (lf 1532051) (lf 1532051)) (node (lf 135802505339063) (lf 1135002771931463726) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134471) (lf 1022435872735952918) (lf 14430134471) (lf 14430134471)) (node (lf 2056379) (lf 747680007689912342) (lf 2056379) (lf 2056379))) (node (node (lf 95119098552483) (lf 16107217008) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685058221) (lf 1135007169977974838) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076773038304280612) (lf 1022431477373730878) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 891800693324169248) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3277145) (lf 7674692312553558081592) (lf 1384593)) (node (lf 130304007577765) (lf 126452763656294) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399365) (lf 1035944476218802252) (lf 14027399365) (lf 14027399365)) (node (lf 1135039063399170220) (lf 855761998686879758) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1237139) (lf 10603446279) (lf 1237139) (lf 1237139)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 1022418279878557708) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023603) (lf 90166127788052) (lf 2023603) (lf 2023603))) (node (node (lf 34636696838159) (lf 12214919222) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515577) (lf 131953475846196) (lf 1515577) (lf 1515577)) (node (lf 119311441764505) (lf 1044959918857977888) (lf 119311441764505) (lf 119311441764505)) (node (lf 2089087) (lf 1153024868766679062) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120682653817520134) (lf 981896877879017548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11732412989545260630046) (lf 8855401027962940342330) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 62129454243941) (lf 1044959922079203408) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211559) (lf 7231916400593078714404) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p38834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237c45f86eca4e349c458083c515f549c61e383c916d11ede3db806aa4a7494c3f0526f90f61f4e46c87d2a4db1efc3d9487d90fa231c935c7ef0375499e2d09266a4d3168c2d08a04a4cf168c63d4cb181f2046a654cca91962167c6415265829a04a2931cc7507e62d3a930d24f18e9209e4678826a4bf1444369525d8e36496e46788c191821bb240ec8df10394966463887ca4af1fac3e3c8d70f8d495643e9253918e1fba928c0c7082d493e5f983ef177d21ae43587bf91b21efa926c15101de0222925c05709e149260788088a48f02b41495245948e29140444a5794ae296404452438fea1eca3dbc7b7021222c43eb517b80d645ec43f523fa47e1ed2920c87d247f231c436523d85e202223fbc8c70fed48ee0738088a473054c04452378cde2c3291ac2e924671a5416650fd8eb243f2918c3af24561662917c37d06ea03fc0a5812a8a7f08840ea45378a6e1bd429f522d862e0c548da51c38eb61a7c8e1522b9082213444652298eb61ce434b879aa3e71d5c1f791d4a31b1d648c651a181de0702455d1f30f3521de46788768c7f18fc35391a11155489e86885db202d4896342872f2379488e0798088a44321344204829905222a645d88a8a31f1d5c1f7918e91d31d5c18283ed07551e0e47488370ea61e0c37283aaa43f44a446d521d8d520b4c16445918a32164290dc7570b29486604382fca42f224c2e4521591be2252909c72d0d121e028d5c8992355484621d8034a41f187c906c23b0749482e28584f0a4131254264520789060222902c3dd0ebe1c7487e8779240719cc3d351218ebe1de43bd86f7224148063f891ffa2f601aa8fec7ef1063231c4184835912220d28fdc5190a9147e62f78622a3ef19d436651f58d0a220a8f9c6ff077d47c63428780a3df1a5436948af915e18fa8f6c67723d7127c8e751e98d2a0b223d5c7ab11b9466e3aa848f0cda466a3d7c7af11b61daa8f3c2550cb547968da865a91071d5444c8883235547362a38781239a21da8f1c6f70e1614e28eec67d23b947862b78538a3bf093c1ec91dd81620a4a441c8830f021ebc36c88db0ed1476e4758882a3571d542ca85930c6a46aa3c3c7530f0d476622e90faa3af1c743bc51d58e621e1244cc75111d223b43d787ab11b622148ea47ad8f5a22628bec06b22fa0e528eac5950b2618b436e8768a3a703fc09845858e3a14e22c0c581010a16128e8c5230a4a00d217cc23d05e50bd617c807f05e93d6e08b83f703f23d6a8e7c6930cb5473646788eea397128424e8034a3931d4c39686890f05471e2e9869908ba1cfc2fd519f892a467a8e2c79d0f35470e203879aa38310343cd51bf8ba6175c10751bd915a1e028ddc7af115618fa8dcc63f11b623ac455488b8f5a222a8cec75f233946de46f8884a36b126c24b8034a24f449c44251b38e1a46c604f842b020e00d28d7c3db0cf60a3a8d6c5ff0bd146ae3718780a35317542eb803490d322ec43451a78cf21dea8d2c8dd11be22d28d1d0ff1165468647588b2a33f19f48ac519d87ba1df28cdc8ed0f56221447487af11b6168c3b486dd0b2146663a98782a32f095416651958e86049c1bb5193a30e23a21cfc39f0c7d46163c49185055146460588294a31f0c141d547818ea61e028c6c71d0ee9462e0a983a4a313220c8c3c8eb11b5203e45d880e85571d4c12383f305561e248c2c80f117623c28c1c20d0d3608428c0c055041a1a6c899517f872601ac8bec83322f722c43db517986261c340818376856f01542f582b7041d0d06021822d038a07aa19bc3370dee0d028bbc7d311b21fb28bac0d5036145ce18483bea2e30c1c1bb50fb8e8243ea2a7c54f0aaa1c328b7d16f1fde11cc7f2516f88ea11c47f4516d8bde11f48a145f18ba617c432d516b838a07a28b4c3370472188a8b3c33b0e42110a8b2c3c71071458e2ea8440a2c308bc116828ea2bf35dc2328d78a2bb072c12e515b89ce456c22f84db084613228adc47708f213228acc75f049e196a8abc153091245428aac21b04523eba8a9c04105121314059514380aa450a8a8c055046202228a7c4130d3e105a8a6c2270719452e2ce865aa293092c33e91478932196a8a2c08100fe01b48a1c2110066117a8a0c05708fa022289fcff7227b1a947f5513b82de0cfa89cc173067d44de24386c50c491fd646c87f4a26708b48995135829e0702899c055038a084242cc8d710b144c63a88837107e1ebc3d688db1116164c2ca86dd0c5a1dc2897c7530e620fec3c4512d890e0222895c8c1119e20ea894c8eb106d445e88b85c4a24f1eac4765125818e0b32891c75307e61a341238787222a0eba886c5cf0e3619ac88651218c920efa88fc309067d447605081cf0529446e3f088c70f9544663a1870ca22f43fc44951118e3219bc1e4876aa2171d4c88b48398ea644443d788db221620e43d588ed222f1e143c386d90c521daa885c3ad0dbe442a88ac8ed2227237c41c51118ea620dc47483ad0dca1e12887c303075544360e985e0a2170ebc317876aa2131d4c44188850f5e1eac46d88ed0ed218a43c05107848e164c37583b2a20b1d4c34682430f0622b631f88ed073f237c456439d873e020c1ce51038e2219b43b551018eaa0eba87fc8eb11d143f638e877ca1f7174c34d820b0bf5187e03e808305f9187630e80870c3d) (ReplayFast.packedGroup 6 0x4bf643b8886a5f720643dc52f984aa0efa97ad2f50b294bde3dc881905c14bd68c48770a5e704743ee87b0a5e3167c2478590a4e7167c93952ef8b4a4bb63368768a5d71c44974c66d0b4649e4973d1890ed14b962a98588a5c71eb42e252958cf21dd293cc5190b4649ce2478596a4633a840bd8e94a45f08d40f7522581fe04a28eac48f0b2947163338770a38315c43a55191848e0eca8c3c23d0c49461643b8546a087410c2f290dea2cf108c22f515b8c021d2a887c0392529441e3a8927899631d5c91848eb8ea6489246fc75323092366022916691af0fc4883409980a20262467d2c3245d22ae3ad88aa85571a3415548cd80ae456a463c75325c51a2e3a9868a918b1d6c8c348c38eb6470245ec757221d22ee0258cb08bcf17442f348b980aa49ca41bc753106d16463aa85908a7f00f429f48b18cfa4642453c75b2389227e3a991d4875f1d5c1d745dd8b9e17720edc03d03b5075e01e81d683b300f40ec41d5807a075221ac03f086910ce01f8432886f00fc21b40a38072028a052c0390149029e01c80a6823b012c08e411b8096046a08fc04b023d04660258118821700ec08540bb809202ea05fc049017d02f602480bc8183012406041fd809a07f20ffc04d03fd07ee02681fa821f00ec08741dd807a0772100c04d0401043601d810c821300ec084444f809e113a228c04f08a11136027844c88a7013c22947858ea61e122f4c5d10bd1201e46f88069137237c44f47bb91d61eea439c8eb114d21be475887290ab22c442a47f991621fe23e1c8b10f85205e45888168f9b22c43e6485f916221ba42ec8b110bd214e46388529003231c40047e1918e1f823eac8c70fa92136463885c90472134411480d909a203243cc89b10f11fa644d87e8915f22ec45748a1917622e2448c8cf1199207e467881e90af233c450484b9096215a440c84b110121c6425887090c7212c43148479122211a40cc8911031200e44888028ff722443fd485191b22142249c8d70925212646b88488ffb235c3fe46ed918a1bb2432c8c30dd91eee45e86ec89272194249406b8f7601aa3dcc7b900d51ece3d9806a8f631ec403548419082213447a9198a35b1a0c2e891ac910b0fd41d686eb0ea60ebc31e86e50c6e466447688df110a16621d5c75707550ece3ab83b2875b1d5c1d643b18eae0ec23b4c7510ed11dc63a887708edf1d443b751038ea2440a2cac7550b2916663aa85988b271d542c945978eaa165a2efc5cf0bbd17862e785e0a59719dc96552c98baa4b22932c05324c9409e3ad9026a523174c94852c18cea4b028efc67d23bd48d61259234856f08bc15b5181845a46028c1c0552305475e3ac91d6a35f093c8d751d380a6474a8d3c759234d45ce3af9172a2d708b48b5516d846645b28a9c0ed22a544de11f9136841b0154106420f80aa083a108c0550421085602a821488bf015c22f479b8eb61e6a109c055042507a602181e88ef31d643bc41cd8bae0732216c5d5085917ee2e985fa8257014c095412d80a604b2098c053026104be029812e8193014406440b3808202ca094c053025117e62e985f88bef174c2fb45f58ba617d20f3c04303cd07be02181ee83d7010c0f541ed808607b2220c045088110fe022843e888b01142224443808a110a223c045088d0efe3af83bea2231d44888477d8eb21df23bdc7590ef51dde3ac87768eeb1d643ba52cf8ea24b3a962c04325894a7e33b929ea37f01548df5163808a458a727c26704c6393a971c3fd0d154b8606d80df1f81026606480990137026c32d52df8e9243aa96ec5711f2d4b6e83e90770e92414a96ccc6d169e0b5458a52d788be1754214870ca5ab195412d82590e1a14ae294852b0069069e1ba81a706f14b4e810904b06923d9a968c175012202ca967c7550eae300a3c4c66b03a609aa345c68b0e5a1e22966c5d70caa07ac14852cb85e2497a7eccec5054240ea7d1cfd90bb63e8a964c47b090210b2963c15307354b16038802503d54b0e029805506f94b06349850b0da5497e349925ea54b210442692a48f5f1d443d752bfa4264af687f889c8e6b1744345873525794aee38b8247242b0fcc95d48dda42a237295ec1f90bd14aee34687838ea21e0a8bfc13f22fd4ae638b86670ed71d443b552b7849e0a4295ac821101722ec40552b386fe0cda958c24f05291db63a8876ca21f091c88752af84e6196a154c1f105a60aa2956c68f0d9d461e2019026906f14642c947838ed6461c3c147af8f5e20da955c4d113694aa618c870ca54f1d5c12383eb07554a9647a91c8a51301040219288a547010c18483d5067d4a8619388a3914622ec410529f8082010c174824b0521202645088cf10114a7632886d29183233c28b88c0a53711c4936512ba2561bb294cc1d31b154a5e10c8da8a4db49b4035529580d649b40535289849e4a22949c07500f20bca813c6910f353fe602180451ff240b42ed9026a5231a3c2fb528f808a14f2946c5210a794a2e1878374a5130f6414a52879176228a942c75b0ebe0ae420c528395524a061fd8ba88bcf1a242f347b5918e1ed4035527f90e206cc42587f2a47f48fc035527d82fa49ee54983f31551490e035924303a949e638b86670b9e0cf419d81cf0782177c3b592779142233c470527582960222939c2b3041d1f7646b87dc917f)) (q (ReplayFast.packedGroup 6 0x40438654db892a1a84a5347cf802e003c05e844d10c61f3aa6cc69b0591535ea6387b0a9ab05342ad812a89a703e408544cb89a6191c265527f81ba49fc27f54d3821653461c688350fb15296231841f0212529421954cf8bca07f2a66c0dd10da13faa65c0d5007204f408787d70f8647fca64c00901490e860a5823106c20e82a63c7dd0ffa04640fd8177298b0a6406454c38906136432d85ed898211022acc5ed0ab2117aa60c0d50072012c07c87b6a97f192432c84cea97b01a4032806110fb21f42bb54bb890619d422047e790c61f9aa5cc41f086552de191853b067a2e5a16ec7b910320b72a5ac6252967020c2c45427810e509aa58c0f30a2952be03e8588a087410c87b54ad86f61452a05c083281552ae08c801503f552a637786fd0a712c9e320864f099d2c7659385711639529e33e93cca94b212c3ed54a382a21622a50c4690f69527e04382faa93b1d0434d820b0bed526e3238659051d526633d94978e3e1df21bdc4bd098a196a1b9c37b0dfe0dcaa4ac23f27d1524e0a080f90a8a0472a48c7490721523e29885330e19523624a84cea9170c4c18683a0a88b0384a225489820a1c32a43c0f902115216311873f0b11520e0e481eaa903019c031806903aa1fec3ec87c528ff042c00780a2a8ef019c0318011002a51daa3ec5ed0c4551ee0bb816a86b30d941ac870ca8f30da43865477814651d6a068108a8e722eca38c7df28df1f4c084546d8692070c0ff545f811a517aa35c7bf0f9151a6a0680a4a8cf315c60d85a518e9519608594190235518e031806904ce0b6aa2fc0bd28be1f22a30c5330885517e3df80a4a8bb1c2437d83788dc31b84374945ba332516688a83aaa8af08d40f554558e420cec19f9453846e07a29d4c5a1275151460779134a89f070c0ff944d8bc6188a903c045240d512e8ff806b0fc6218c08e8017089951263af8759288f49c45c18b1507862fcaa22c08f0165510e24a9344a4a3494420a544191221d32a1fcb13078e2fc2a1ec7290ae2151aa1dc72123a214eaa1cc7130e4a1d3446888c9250e43fc2ee8629233150de93b85dca86b1b941d5543381a2033c7da543181ba034c74b542f8fc2046277dc03b007e00f477d45038436080227ec4fd00c6140a6f9cdf31b4a1794706542d86ba04baa15c35d02960e8a7dccfb920ea170c8385429a2ce1322a13c0850745459e23b9166a84b2244477542383860752a10c27d03d1507e15c80e505e54e261ad82b3271150763af830f2231506e08594198fa61f7aa0bc68d233150561878376a82709549e35411844a47faa07c7110ed950363e187d6a81701f417d5407a3fe501aa04c7250f0922ae20388aaa80f21fc2bc540584160df2a01c66d0edd500607f812aa7ff1b8c31a8596a7fb0c041a853fb849e0f641df53f991e623943c387850c521b643b453f78e7a100c3cd53f5848e44029f9c3f517dd4fc6187870ca7df1c949dd53ed8e421c329eec88d1116488447993dc91bf1a3446f53eb8d321cfc22e85f4a7d3122431353e783a61c6c2ef53e587f6227a9f1c63d07654f86476911307654f7e1fe8784a7bb0fd43c387850c6e1b941d953d987fa4f629edc3c511794f66346878691871cf434f88c2a7af0c4410753d587e246429e9c3f1048e223491083b2a7a3092c14953cf84960b329e6c24b0cb54f2e06a80a6a793074c19353c787aa45ca9e2c30925aa45ca9e1c3b70e194f06247921aa24f449c2ca53bfa396196a9dec83107294eee3b491930f094ee639f870ca76f18e42cb53ab8e3219bc9d553b5811e00d29d9c66f0ed14ec62b8874ea75f44248d553ad8e7e17da414c829069d4eae1e48770980f0fb460353a991321e129d3c63d0b294e96390853aa5fb4bc497e8548a7470ecc31e921aa7431c643b6539f91221d3a315c62b0ed14e763dd88daa73711cc06e9201a40206c29ccc0870106162a9cbc1f920754e5638892eea72719641495391822e1cdc8fd538f860a0eb29c6d13107594e2e0a6812ea71308c410948ab8d3e095445551b3810211023c6c7910f1a46cc8ac538782ce105a9c2c1510b164e0e04081c0a7031c8429c537f88ee11029bec4410a6d4dee31e8598a6f3147c29c5377a31216529bac72106754dce0a783a2a6e310ec29a536f88b200d29b6c07d0a294dae184833aa6d31f4c3d9536780fa162a9b2c49926894d8e33d936187ca1df29afc6a10cb54d7612783bea6b718bc1d9535986121c329abc8dd0b8d4d5633e80b109a548fe239822b247e14029a9c88b11e61e129a8c7250e224d0a9a7c8ed0f561da29a6c6670e2e1da29a5c24f22e54d2612c825b23a14d1e0f1828ea68b19f405884cea68744242cb862d0c6a1da49a0d1930f014cfe44a88930f5643fc99ec7690c521e0299dd0ff0b2e18d43c05339a3261daa99bc0e705994cd633f865aa5c74b8c47252118616484429e53338ed6487c1d653318d2e1ce42fd85f5265f08cc313532d885e4cae28f8534a653216c4288434a64f08cc106532591ca1da2991d1b70b2d4c86219931f909601aa98ec7130bb94c6e04c84f0a6331d2c98bc87311914c567f88fe30a8a3d62989c8bf11d94c461bf8338a61f222c432530d812e0322985c7ab11954c260a98588a60f054c2c553058e2618043a65303847e1892980c891110d4bfe3dc880303f5) (q (ReplayFast.packedGroup 6 0x12142c5559bab3637b42358dfea52f567c94b8d96ab630c94a1155af8d8e1872ad6c0e12b57023c06455a98086010414a55a78bae515aad2c19305a1568e1a48b649a7b568c69e831f1a69568e19083231b15568619f839cab3f089410f8d84ab3b00fc01e8d8cab3711cc2378de6a487070c921559981aa0374682547f8f6a1ecc3e08c998fa651fa64bcc971931565e01d803f1a7d565607282b905f5564e42387b8ab2337fc2e18e0caadb1a94ab64d9d9b3a36ec10d8da89b3b08a410f8d9caadf11ecab7558f80fe01f41d2558d810a021c1d255018cbe5402ac5ccb70bfe32ea63fcc8118fe180463e55898bfe3192ac3c6011849561606691feab0722042bd55818ba608fc31180850749288e2eb8a2299bb37243a48e0899af560466b860b19b95606300860319b155fe2ed8d74aafb04dc08d557b809e012c6ad4c978ba6325c3008c94aaf31bec38384db0ad9374670d8e0f0e923742abbc4890c4552466fd8d7d292235ea6fdcdfb0b8617047044dfb9bfa16fc6fd55758bae55ce11c81eaaae314642c952cd80ea01fc07680f3259955be2e985d50aa6117aab6c2a105b955ae3df80a2aad311fc220556785de08fc367556386923532a48c5bd1af14bee6cb8d470646372a8fcc47f01da130c28a517b9b12176c6e151438f6a450a8b6d2fb05b545161a082c8944708dc0f54a1d9ade35a41918d3292d70ba436745f3845e083a2b5c16502c200d22b1c6850e4a4662214c47d1445016e025805b1d290e868bd857686d3190432482cc80b7016c0268ea507423af40278ec90ad617bc76c83411d460da42148ed286d30134752805b06823a8c6968d2f009e3b242b585f3143a53742f78ed90ac625cc1b4896a943b013c764804d1d4a15ac2f78ed90be6016c2b18d2f1a5a1bdc1d083411d7a3a8c2148ed312d7523c4b58ec68ad7016c0268ea5009e3b242b583611d7a45142ad8ed30682287475184291db1451675e804d1d4a013c76491671d8e0d047518a1d1db225ae2ed837112d528761198a1c8ad7013c764804d1d4a15ac108802f12e63b4c8998ea300b60e8475e84291db2287623e862292e705342ad812c8ad7013475291331d46013c7648087010615ac769855b08be00c4096456b809a3a941188ebd04663b6402d84298e9225cc1b8c3231d09016e0278ec90ace158c390804d1d4a013c7648d2f1a5a27a402d814b029a10a475e8ed30bde1d2476c405b93d2016c2b18721009a3a940278ec900a634bc696856b06e20da41b092d71d7a17bc76c87490b123b4a02dc04f1d9211f476c847b1da611dc04285630e420c6c0268ea50016016402d8e850a76042c28f85250fb204b441a834306c2524475e4563809a3a940278ec90ac60d8475e8a1d1da645b423e9144a2db0134752804f1d92288c8a2d1451db1288e11991f891ef108c2214563809e3b242b3804d1d4a013c764916d1db223dc7698563010a021c514874907463af22b1c8f71da6013c764804d1d4a45b476c8563025a052cab145638ac600c4ab384431d8e28a451187490bb63af419a8ea2aacf013475283a12ac73af48a2c749145123de0278ec9029a23da2b1c04f1d92158c50ec14d0ab623de23d85868ad704b401894dd0be6117a2b1c04d1d4a158c11882331d7a15ac76945639a5a34bc0278ec9009a3a9450e8ea10ac623dc75e804d1d4a0d840a483a28ac705240c6836b025e04a4080856291ef0dfc50e8ea102920134752804f1d9234bc69688f72ac6159c09691450be65372ab1c14906e20da48bc8563031e04aa47bca1d1d420524029956311ee0222ab1ced3009e3b2423e856baac63b622b1c5630ad61c32ab1c74913d151e63e9810a943b3b4cab18a1ca2871fbc0dc4429810a020c22f914308520dc4a3c556584620842ab1c04f1d92170c26d8eceaac307140f3555f8e3a4a52aaec22f047a17e2a1ec5192879556e187874106ed556618a8259077d4c9e2fd93270be9555e33e8294a9eb1c4ca7a555581d2133aaa9c0e32619554636186b70cb5553e28c9342aa9b14642cc539fa73e23baaa5c7312331538ea7188c8aa93174c39f93ed8a3e4fb2aa3c72f0a321b5aaa2d3390f011b5e2d093428dab1b5c32086d4aa870e0c84e5541829204aaa9fc7290b4215c4a9ec76926161d2aa9dc3010e6e1eeaa9cc14b025d54de43988daaa6b238c45086a6aa671cbc3c055318f561daa935c7b524d554be305874aaa5b0c7c2ef53f18ebe4fc2a95d0ff242554a63ce8776aa4f53cc2ef5525846a0bcaa91c0d705b6028c3df8812aa4353cc3a5551fa33218dc1d5551d8e9a224445b551b8e7e17d2a8cc30f077d545e465874caa2b08e40f755138906111aa88c3010f75543e2418440aa1b222c472876eaa171d6c39e9509860e1c32a83c6850cc613e43535505848a0eaaa81c1c50419540634287250c162ca48cc54ff8932128c220531191e223bc94388910bbe1d340e79310a9cb539447854fd913622d2a20d44111dd53ee30585df29f353cc3a654f78a3e1622a7ac60b0bb953ce44d88caa9e30544a77c0f1038153b6186833aa9d70a5c14981e304a200d2a74c5212701539e2ff85dca9cb228435454e3a1fe1e029e2c719078a1daa8d1c75f27892ca68d186a6964306341b39264963f2c8458f85a11651538615381faa9bf0c8c0ea54dd8206) (ReplayFast.packedGroup 6 0x12246d78721067659ccb3448d9891200bc0188dad1b5e58040f5830d291e2364a4587410c4521ee09a80f7005e599ca49436390f6134a0dcc02f042e03fc7b381b92096088c1158ffd20c20d8c23e84890906416482e90571e1e495443dc31b03d50d8e0dc904b04463ff410b802f06c607aa2f5c1512be10d8e01881b9209608ac83083632c02415c787821d204203fc7b3806900ca03dc18d830d22d2178c2f79059083e495482e85810a8251e4228436383720d8c186937486c700bc0dc904b04463ff410b81ea83ef17ac10786950c4906e68c18023003a00bc01481b923a20d8c10b8dad1b5e3c3c0fb905908fa59bc81082191ffa07aca3e961a83ef07dc18d96708af315e4a37887a83ef06e41b180ff1ece01a4032821701ee042c3e8966d20ae522c0fb905ca917120c6d78153291659a2b39d5490c4559b60dc836301fe3d9c10b8daf24aa41740a996690912522e9638623291655220dccf0f230659c418d81b920b20d8c07f8f67042e00c4b00905724aa598482e52558a8a019426987d110b259b28c1c363042e0e8c01783630372460c10b9061043e4084108873901fe41647b38153029e41747d9854501fe3d9c034806500c2057c0ab905f082e49540bd9054ace30d8c1ce5183842e418410f90210422460c2fa566f8bde08420dcc363042e4dcc7d9966f20ba0d8c03280612ce206ec3f587dd037159c62e181f389b6416a0dcc0ff1ece0194030821701ee00bc27684db1d52416cb2d85c3023206e43f587c701820a640f9820d204159be1b182172cc3054c1d14363acc23ff410c8225204241842148362a89b054cb124363a0b259847fe821920420d8c112906106260d0c07f8f6700d2019410b80f70052008c00e802f006236b46d7966f091259a42a0852b023a1c343f1946110ba415c20f944d08a159be82c834301fe3d9c03280f720ba151408e87df0fa60424787566d80d2599620f844cacc30d0c07f8f6700ca03dc01896650e820d8c3a19021043e4184b34905d2cd641642a2811d0fbe1f4cb30831b02163c3ab35c47d08bd59a60a984890b11599e3ef87d303d60c6c0855665acca59822c3c1530b0d59966d68daf020e586a2c3c4890b0d598e2768ea8acc3085c01781eaacbf085c1d25479a8f2216ab19d63302154e1e9c38ea8acbb12b482f41f7842e1f7442c80f7005e151408e84530686178c0fb82112041596e0bc965981fe3d9ab2bc15101c659560c981c0aca70524af55651847e0222b27c1512c9b038c0e0564b8962417aa2fc0cd0966517aadbc13528e256dab24d05b09be3aa2b23c0cd28bd591625694a4922b24540a8816d1cae59147b3818328015916787905f02a2012c07c813502121f5c3e1964320b6036425880a5011a3aa402880e309da416423294a50f6e415c10b804509020222b21c0f12c830544b1fc189038158f604680cd01794e1e1619054922b3c3c7d9938702ee24546d68daf20be05d404896191ece012c0bc817b01f23aa482a80e109da0324274905909de138c16182c120b6408432d85c108ca037408487d501c253343db84a7043202cc1448ffcac7703e4b1cc1092c671f4c3f681b0ac63054c8a853879f6624548319631029a054c7878f67209603e408487d10fba56dc1a1834720aa1e4c0d093870b7558c67d9905f122a58c42e0962320b558c67d9963320b658c4067963789c63aa2b1ac4db20b158ce7d980dd2c633ecc787962d2c323d9ab17c7ed037558b607c95d0ac5712b4219435786be0d5c386562989be4162b13c23320c1245609e8f0e922724544898088ac4b08fc1d25623890a1622b10c4b30866004c05254a1809e5282b0fc01d00460222b0ec01b00420222b0dc335065e1c32b0cc19b2c0d32663df8c98ac2f12cc052561580fa02042c4851f0b15584e02581350f6d58462128440ac1f013c20f9320ac1b01a4132947703ae1fdc3fc87c10fae028c0078108ac1708fc3115609a2ce025634c85f68127024c04a865aac0f155caf95605807606ec3f687ef0fa6580e3da800b021158062418442abff0a9c05d5561845a5582afec7ef03611ede01d87b6abf700ec0a084710f6d57e620f85e5089d57de0ce930cabeb0a0c17a55f3829a5002af8c04101d20222af7c4d909ca196aaf6c4850a2956ae231841f089a10cc428885aa9331a84ad552678e221daa654c3e1293131e69338ca9193e169463c5267a4ce32a215ec2b1057a196aaf5c19b2801046e2a2811a897b03b425e8095016557a604180850bde1892adac21d2b69579e2418626a4ab16fc0d992550aed57960a685570255578e3dc95e1906a0e32aefc80303fd577601e813b009611d4a0855db828204249378576abb31584081812aabaf03fc93255d584460d1c1c655d382a24e0e9c194a283b308640e181d8800f21748ff8007089957460d99177021144b6079912cab9f00fc23691feab9b1c7c0f555cb989a17fc62755c9812e46a2ae1c6552b85571e029805528b94a0e028806d05a20bea6e0cdc117ea2f041f68ac29b834a0c1f783f5154536261fa8a9a9a7b34f46c48dc1064a34eaae2c0cf1a49570e14a95a7052557063528d78a6c319ec3799360ab7f180c65955bd895e036405355bb864204fc08555b9826a56de07c811883231bec384819103160df2adac345071956ce3018c58ab3f)))) (q (q (ReplayFast.packedGroup 6 0x151482c81f309b6416c23881b90096144c787803b23fe1f8c08880f702324b4c1a3822d046641547fe833720c206841918749153d0a5e7878f672096245482e813b052e3ecc07b902102ee51ca810c1f300fe44d27b3cf0f06fe245482e813b022207cc07b81090fa21f7408e8f6725a61d24b134f6786fe245482e813b022207cc07b811d25a608cc83084750af121ee153887a922b0a5c7d981f3010601fc0e085b71229395e06680a49b5f09dc32d4dada0be05b472b84b1011a029214bc04b022207cc03f81b901ee00c409b8107020a3c3c01d8daf20b6037414b91ff0f621f8c42c88bb023a05ecb2d90551d5257dc16184ed20424b4c82c823f1b5a114a6d7cf0f01ee4504abe813701ee51c26d6c5e520c115662a08588857f11ec044429788c211cc232906120b236b46d7846b08e2415c82e94610ab21c320f9c0ff03e6418414b905d08ea0afc78781b901ee3d9c02587b722a615142899058a2a704243ed88810fa21f7423a8579117604742bb8749068606bc82593731f652366161930c8a27136c276905b01a63aa214bc1f320c2144c82d8473052e3ecc15f8f0f2cb203740dc80f700961eda289d6352cb200a478782971f66236482d8485057e03dc011801d005e36b46d791410a26032c06a9387019e022472b81191d52054c3ef904b0fa6042c18d83231ffa454c0f382772bdd144e14b8fb311b2416c2899141acb658da46cc2bf03e6418478781b9052e3ecc06e8469009e03dc3db487b8bca080235dc5570b01144e02781b903e6418423482bf1e1e00ec14b92011f650a5e15f81f320c23c3c0dc8023003a054414b905b08e603fc7b3836320b2144c04480cb01ee584a289c0f7090251f482b436388f6054497242bf9e1e04d4b2c4297890a51e20f9cf0f00460a5c0f9813d02823ecc43d905c83e70a5c0f98ffd1e1e03dc011801d057e4174244887b1f660d8c044858901c21504754965b28e222ecb2c4363804621ec7d98489037203dc017814d02a63d9c825832302161f443ec87c70ffa20d4aea905506c6144c1a19387041a0a641618ea92cb60302289c0f7209606e4a694363a0424b4ca2742bf852e0d8c78781b901ee007408487d10fae1ff442a85130d76129c15f905708da573ca5c843320b2006423e91410852188c81085e303fe49540a4814f25a51aee78780f70ade1aec82d905f0b7a236423e848320b2591482b48d9a0be236482b8537095a31ea35dc1f3052e3c3c1b18513005202cc07b81090fae06e424388d920ae573c35d828f049605b48b446bb890e1aec31351699f66033c0ab930d1d51236601884408a2706e407b80cb01da57ec82d42bf81ee04243ed888106c606e401184c320be416cafd847101a616f406580dd1d5215dc9038fb302923d9c2a284ed20b10a5e78783631cae0afc8b4905d0282236407b81090fae06e40188513052e57ecae7965c852f587c82e814101aa03640668fb320b60a5c75448d9837203dc230848711b21eda289c0f7028204243eb8363037200c406595fb2b9e416c82b86270a2611028b4c363037203dc011801d00621224a30905701fe3d9c09a81090fa21f748b480890b12032c3db84630aa641628b4c135037205449dc8fb320b2118ca6042bf9e1e36b46d782bf026a050409f8f6720ba412c8b494dc857f395c78780f70046007408496490196035406c80cd1f66416c754848728f2022482e82978292053cb148f67090e1f443ee80f7005200bc0188dad1b5e046ca49829702ee4b4c20f80c903ee0afca619056ac93395c07b8f0f06c606e40148023003a00bc01887b708c25924253964b0ade11b482b843f23a214e2b25cf0f1cae59241b180f703721edc230905d2c96416ca3c8174ac930d8c07b81b90f6e118408487d70f8600c46d68daf014a004c0468ea901fe041c0828f670e1a592482e855920b25294232965da0ae416c313850b0881592607b81b9021257ec14b962920b50d8e02583631ecd586e244858aa91720d41ca487b891217aa14bc46710f50a361468649052d51f6b2e94a4a2d31574b344363805e00c4027804d06c64164810812508fa17bc22f41f383e659621b1c04f009a4164b379020866b05342ad858883e736b46d7833520b20d8c82b916908d607caa3cc15101e2587aa1dc25f03d14ee60a88fb302a611f408880f70062154c22f84ed0bde3aa4969965b023145a619a905908fa3c3c09a804b022200ec0dc80f7005e07ac18d830d09a61f443eb87dd0ffa47fc9dc91690bc617bc81092d30232080405b9662a77300740659141029e49567d980dd019e59228c1c02900460074017943a86c711f40148023003a00bc018960123a207ac186872128fa1c3219acf0f0052008c00e802f00624ee419a905d06c6415cb0091d1270207aa46cc0d920b50d8e09a802f083e0d8c43dc5450fa221642264335a77221ec7878135009600ec0dc802f1b5a36bc24488d920ae107c9c387b110b207ac8c1830d066a45a42f1925508a14e1e1a181110046007401780cb0112054c0a8904b25a63ecc1a3820d019e4e1a9dcc46708c6417446c905690f700bc0f5830d1e1e21ec82e88d920ae107c244813501ee36b46d79183066a45a42f187e724ab15042c047e7823a1f9c2284335861a12240148023003a00bc2c383350c4614ac9dc5183861a) (q (ReplayFast.packedGroup 6 0x5c460e2820eae1f1a0c30187270bd1495e201934a897300fc01c84b88367495c0d9570da8360462b85d17703654aa60188033255150162059404ae130f7c05894bf23b9149e293870c86270c4c01a57078e8217e2b82c6a122955c0e1058374ae031d041058378ad775274b5d90faadff19e4a4b56fd86b60b32b7dc0850106189a372c66503a6182ca7d85df0dca4a82b7cd4f529fb53f435356f78c72496ab7ac61f2d995a7e185969eade71a5c39c85f6ade31d5c443888d24b6488431d83b2887f120421f569f849a5a7ab60d6c102d55bbe021804105195bb60f885f6add700c40b556e989d605aa8a3c675228d58960a59624adcf1cfc94856e5810601f417956e381d602cab70c23503d15b7e11d82f2adbb078c14a56db81fe36b2b6cc0b102e94d2e1e9934aa62f07e498b56d780fe01f41d144c78c1633a225fc4bf098e196aa7dc65f29f55b563dd889cada736b419d56d18c82193c26456cf884a1112b66c23b07455b2e34386a89ef73afc7e681791ef5415e2009056ad93109421f4405880a5ac2b63c231041d21ce43988b2a637194432a86592635536610594d8ad8b08f417e54058e825012b61c0f305f910ae215852ea62f1c9c34186030bd24c5c3a656c1805a14bab5fc3a306795af607282fca64754cc28c932311d95aee11f847d0c4d5ae633b86d285531a3c36882a925214d1e1269346ad6f4a1c45085df04c61aa2b5ac14b02555ace1058741293a0dd42fe837f0e995ac612a9172ad5f0c1428c912b271d5ab634a82e90cee1b3c14785fd039e5aaa5e5c7250e622f2ab55c6670e2e177ab54c49901625a9e33e84d0ad4b010c03c807707460cdab51c48f0b464ddc9a656a1ab420ce2b4fc1e303995a7620d815b08295a6e32f860b250e2284a7a84ad0d4d5a663b5921f11d15a5e33b824f051d5a563059693a882158ab48c23f0c4d5396342865f0ac6182ca72482983f220a439ac6010e69487634d949d041617f490e568f8d2a092c174867705920d04147564991b618dcb245519849e5462b46c24b0cee196a658c7870f0a18dc31a86e319615a2e3b5919327c95a26888919327b1555e38d860b2cfd515e33e955728ae0a4a97ac48f0b464bd2a8ed51d0d515a1e335871b0c1659fca7993e6ad0b20344735339a6724662b41c6610e321c942b1860b11e223bc476928711221eac2ef874d063e1daab40d3c5243e4f6aa82c30307865412adfc60b2b7d59fe1c1872b0e99581609e9604a95b03b4a5640078096001a9a7c661269d599e3309666abc3088caf0562d826e58b22bcc1410af1583e231960ea50701c494155d1827a5742a69c13f29a552162409484a5ab1d7c96a52d780ae4b5a46bc75711ad2106398884090f7087c43d4ffd8e4a3ff23e7c0d30f9d530609b94c0a96b1224a5a46e18c621b82b39c3052ce5552e342954aacbb19ccb2e5487827e521aa38c47f28e149260299248a0bb0f9482e55f988de57e20fbc23303ed046e09d811aab630864ad855678cee559ab3ec13d0211533e10f94cea9bf088ca6f53058e4e4c12b14c0eb2c5159ee11c960c8bdb121c2f6549787c6525a82dc3d720b559e60a89622abcf08e4af3566f846659baa11c21928454b3632192cca9eb197ca7a55c38c86570a590c1011641508611a9420a867034ca19543181be50c2a16c14b285922ee09a88ba8bcf1cb42f348b9845e22e2453c691114d231639e88c4a9330384a4c5503845a540a02dc04900b523de23b88f6acef19e487e5181838a46028b5c04322d559d635080c705a121061f78841231d59ce12283ef075559c62019518a69f4d3caa5544f861a513ab36c15f2369599e99c954aacc70ba49e8565d87ca1e743bd565b87ca1deab2cd22111ce1db2b25c1bf037a0222b24d12907555916314862f28b558de3a085faa47308ec91c5635888200b40595629846a09f417e5627846a079ab09c6790ef958362418622abab065c350930ca897021c040827d284200ac0594007a896001c00187e3023956de34982fa858b095c162809aa9871a8427854b98cee1b42429c03f10a61ed40068432a95f03949865489a8ee5202a43c323021d51f6998861ca8f31904328828ea8e7019c031960ca8e3011407684c3011251be0138440922b03b448a512d847a44b204fc09f013a196aa30c0f10a294dfe28f937ea89f0c2c01a53b9806607a29c3c693092a19d432d537fa95214dc9bf856ca493052492453598ebe4d62208c69f08221e6a969d15924ab058c0af91a8a34b0af48b4c0e50131454e8d286aaa28319cc8c650618f8e1f7405e800f02310b3e04094ae858f0b3c32882c6a0bb4fec33d86f70ef9416e8b9871f0c921df282cc8f50f0d415e18792f8a0ab1754221504b8cbe539a810c66127893ff638895449f671a3c2fa4f6781f256da787c135290d3aa62b3812a9b5b052c1ae8128973b1d241918b9c922b130c05941b98372596214bd46f10b507ce2ab8588837307cc0418087052e15040dc813b122906e614b81f3010e150404181b9122b162482e4513812a117a275c107291106e614b8541009607cc04381b901ee00c42a2905909d6117c28984ed09b63aa482d8471020a3c3c01d91ff0f6a1f8c3e08dad023224541a18231046e08fc2fb86ef2b4136b6b2d8dad1f65395e2588a9f811a395a48ad04b052e) (ReplayFast.packedGroup 6 0x199ca728b78870f4d6c38888ed0f5623bc44886e10e560c143ab83870e42169c62089d513ae1484a74856f0e9e0dfca76833b02ca484460892ef1899169e38886672a010e1e9ad87fb078a0c1439583ef11de209c2d388ed0f5623c494386e10efe2dec9a697f3165e5ffc5bf888f070d5ffe12587a32d595ff62908538af53108c2204599a22646dc2cc535b98565ea462f83050e560fbc47691130dc21d5c389935b2a015ea63bf87a307de5ea41a1877f074e068420b4c9b8ae2326aad2c1952b495fee85090990b823f1a4b5c6770d2a25aabd4c343073a5ea45c157f98d2613c2bf3c4f90cc61aaabd7c6850d4d5a6e1339522ad2b1cac3a596950e9d573e1f795ceaa031c842e788f111de4a1c448925b0a2e4e0429e856f085e5402b4ac7490b8e171406e84732fcd573ebda862f277554062f0874f2567073c95953bf8d264efaa72c5a12775223e2b188ef112254042de952e8b4f01340258354870f1c44bd7856311de224447892870d0a1caca7296952a0253d4a97969b01be0e1c1c295cf111e169a9f1c1d50bc116669f18598afef0714ab957f58b9e19a4bf757f3848e5ed2bf8c3c70ff55fae44897eaafdf1d5c3468247115d1de638f8778afdb1c4c182838303a654141e197bf10755fae2e7871311825f8abf4c7152cfd5f9e1c3838524015f963ab82450cca22ba882c48f22095f8ea7a952f085e15bc29a552f8e2654babe3c7592f8d5f7e240853c964710bc29e46ed8e2619a42ef46e187821b843fd8b230dda32ce6598b828ddb0f041f783050e561bb44488827103e516c1c187152cfe0ca41938351069e087c0eb87d91e1d075e0e181d6adcf15c42e24cb188ea1ed2442c885222a32c2b39c24b0d2a0ba41644cb387be2c5264ac69505952c9632c82ca8ff71cac38897ca8dc30f8c59186e10e2a2c92370c3c107de0c1439586ed11221b8428b87fb0e3a32541c197e2992b2c8c1f18b2587ca2bea591c3c1163b59cc91088f523e51fee1e083ef060a1cac3768891104e207ca2d877f074e0d0cbf2831b070659fc19483272fbe0e743a78351069e087c0e18571163a5f9c3d3908f082e05dc45d87e503af200c3fd81fd260a075a58ec3c107de0c1439586ed104e5f941c1834f03e22244b3f874f2fbe15c440f83270bfa32541f28b23163a4c14b738b24992b09140e98841192a1a24b738cb2afcf0f0412288410d0a309abf2c3e316e55f8e8f0874eafc313e4a8057df87821cac1f783050dc21bb44488827103e0e0cb3f83290e9e0d4407c84750a86576abeec6e70b2d5f2e18283ef2c8a1dacbe597ccafb7092c165427f84e209fc32d57d98c321cfc34784550be9126e055849b099d5f5e21797aca7fb0e0c9fe57d5849e0bcabe9c5b518615f462e78c4caf9f1e4c3d157058eba5c12be6d64526715f2e46d86372252463abe4c8e3250e5ab2be3c6a127995f160bc8ebcaa371a6ca8d57c3860a0ecabe0c6770d9d5be630596f8accf1a14b3356ed8d2e1ce4b7657bf903e0c9abdec675008a0104ba141b7836e5eee3308768af73066c8e9539d8b9e4e749a6445788ae10b2bdbc58b0ad95ed61f783052f674f843c253b78dde229a0dbc8e111b6496c8ed93b6836b06d402f81b6af63537409857af8d0a4d3abd6c60b2a4253d2bd5c1f92e1d44ae31e863922560ecabd4c383211d5bc61f683052de15e9e39291f0af4b1a14a9957618eaa1e04477976111d95e8e1f48562af43174c30e8e1aaf3f20243c4571f8e825c7a451c1d327ce228c195579d91ee1322bcdc3f52a095e669f5820eaf2f1e74462579586061c94a2dc3f30d1a091ca2d4b198cca198c58c5793a4b6221c2cb551786fe545abc8c3b12f1f44a444e578d8eae4f54b78883b2dee1662bc5c71f07c61ddabc4c5af187d494e39e977a823f494c08f5185a30a23babc3c65105255e163468ffcaf0719dc1485781840e0dd2bbfc60127cd48561e382450cde48529cdc22b27355df61f99416917b0f1445e577b8d3a1e6a9fad13127e95de632f88aeaeef05d4048816aaeeb0fc4b4057738b722ada9fac3f127e90c4e1888312aee34d8433d875d04965c12bb7c24b2d595db685a90b90e924212a89d513088e11fc368576b8e761c32bb4c6730f3a1dd2bb3c043067d5d9647292eca4071de4901877caec74f742c95761a4b646dc9db46e18ea61b82bafd0ff0ac55d763a09290aeb7102c8b846ed90765d6a370c6e10dda496c910975b91de547a370c63b0dc159661ea9056917b596445e575982e2133ababc69523cd5a3634a968caeab08bc17957538eb61a7c8f3549f8102527aba8cff12e9f3b4c0bc8f96ae9b19e41ee877aae971cf43cd574987be5d02ba3c6750a165232ba2cec31f0605e47ea57438a16133624a84ccae830ba4b9fc24b23b9510e2859442acdb0f7c12792d31162078cb36573d88fe111a837c5c120dd5cee1ed9518ae1b03e409a970cae5f0f5cb97573987ba415ab9bc40725f154463959510ae6b0c1c1cc833aae671a5c2fa53cd8cf64d849e657318902111ab97c4072d614c1eac69306ae5b02b40ba572b839e0cdab94c1f125215c9e34a841aae4b1d0c96a572382b6106ab90c14b24194876205921cae3f1a642fa571d88e61ed2b8dc5fd29395c6602a80570bf55c5e32c8290ae2b123c25b486b90d613fab89c1c506f1))) (q (ReplayFast.packedGroup 6 0x458c2fe9103300a1d3c2d691e11879440e38892ed11c22244881837f0e9e47dc2d68c3ca3ef1c4497688e11122440c1bf85fd23c34fac634930518c1458e3888ba718364bb4470889103ae2fd439597e90e9a2e141bf9103985a373e1ea872126d52e9e3b087a31b9e2e9c2fe935b2043142c34991f69b9f4d346304ba78e22075c5fa872b11c6238494388912fd21d345c2837f07aa3184b9596aa93f309549af482991165d9228dd6ab24ee4d321f5c3e323ad075e1c381d70a361c445a883eb10522c5c33783c7254e1daa1f5c3eb070e2e14b40866718c120a60eb838716a20fac616851b0e221d841a183a7082a1cac39083df18c25394414837f066e0cec0e7870b13f25aac94388d123c21d2a4fccc610c0227e463448298a360e1c6168c610cce173ca72872103ae2d441f587110ec20d0c1d38415060a1d5c395882918d227e43a688d111964a1c45f85dd0a2e2c8a4fcc68f185a31841ef8721063627e42fe86130c222e9c1778dcf2d9a4dcc099814b02a6315c3d190c50ae23cbc7eb8f87192206bc2a14dcf866e0ceca8186ff25212e9e33b89f58f461b3a410c5370a4611022a1c0f90f6d146e0eb8387185a31d45a888d507d6519419497ed1709075e1c38543187a075c28d9821300a1c443958c6125722384448874f0b5b15c462b4543870e31841c381d7170a146cc1098052572238444897e9260a17f49f58c6883af0e1c616851b0e22075c18287570e56150c61e85ad10422c5c33782450ed65a6446d8ac32a2e1eec457c5cf18c120863b087a3104116b639089fb13ee1d5c1e083c7162e19dc12582e92e920a4c9a380a923a216b428c8c4b0eba53a429e848122c6606a2d6d74918c21d84a33939c8a87146c1c38c2d18ae075c38887610f46150c4108b170cde0914b4c8ac30b5a312c2d0876b11ca1eb447088910a3e1c844fc89f523c25a52410c24b07be5d2460d8c612f92440a2a1c76107820f1c58b8c6104965d2433396ad28ce1b8228dc1d70d460a641c383050e5630b463a871d11aa0ca462b9203162e60145c283c1048a1c544108c6086a7123c457432987c619cc87e41d785320e1c1828757074e1cac1a18ba728ca1d8438887a1274a0e74c0298211b9e42141f3825f170a30f4637902111c2207c413889124b60c9c19497e90e9e146c2a181410212185c1a981d70fb14e96a328711070e0c143ab872b185a31bc33094e5162e0f1c3b588e311c24a1c9d28c60aa2f14642d88c4aa74b22442e794f52a5e496c217856f0a2e4e92a72d465070e31bc616872107be3184a8b837f29ca0ceaa8bc7210e221caca7d81cf067e5396385981ca8cb0e1ca72946518c20e1cc02872b0e266054a7d8b1703a62e12a72c38718c260343908387060a1d5c39585cf0e2631d4637935b07c65f5c28b870b117e545c19d5465b01a0e1c46a8c74974f2e9cc0f94e5070e6084c0287110e564ae4470889128c960861e28b84b03f0e1c6308ba7301a147cc0ec3870e561c8438897d718dd605e98592b8974f0e1cc0b87a718ea1c4c38a8387174e0f8c8eb980c910b0fd4442577f8cd65dfababc75f2ead45263ae9148a28f1d748a347cf88ca1f3aba1c6752e854f363ac93cca7cf19ac9f354d7809a535aa5bc37f296d1e363af878ca6231c4c98852118dee4842c0dd6112d196066243862700fe1452c0bc38718ea0e1cc0c980d0e3a147c8c691d70ce60f8c591981718c16066c06871d070e1e9c3399203292e0f04c0c8c61048a0e1cc0286a305321cac182981b104327e44fa88211709606e1c38c56b0330e1c46a8b16b02f0e1cc02872b302a182ca7c94f4b02b0e1c63758138cc613e443488a1301e099c357581180fe189ac07c48f0b3e12da950c66b27ce074c95048d587ca208e33d90fc904319ac0e983271042208c943880b11aa4f9c3c4826f0e9e184c30880d70aea4bdac06c38718595f5e9c0853d0ade5f5ac05c66b0c024f9ca799304b01304f43db580787d62a4ac02c3831709596e33d965aae671ce4b9958038c1656cabf6c38718c25fb458b463b910e223492d92210c760ec2c00c3e9114d5ffe3399496afe3072c10a57eb85665d523bcc3e30ef15ed68db85908a97013c025854aa6cf02049b35729912a1712953d21f254d59fe34186a6ab9f2dfca80cb2f05aa2beaa72c38718c14a9e18292a6a8cb1d349adcc610c1631ba648c0f928c91fee12383aa8ecf1c7490146e1a4ee1da224cc2e929710e1e8f98499070e1c7c370877f240512661f788ed22261264182872b0dc223bc4789287070e1d9c38e875721fa19cc3fd97eb162254145bf47fb961a54145bd4767960a54145b94499870e32a424c45a7993e15c46484499870e19ec37084990e1e1df224cc3870cf61b843be86ef0ef6126447783ef0efe0c143d38891104e1cac5b98c23070659fc982834f0bfa5ca46124499870e19ec37090fc870f1b843958305074e4d6c3fd97f1070e49c458287570b4e2c321c3c38726b61c4439583ef0932308c33394e51841126660f87fb0e2223c445092870dc21cac3ae950109325aa49b295cf085e13cc23f876720aa5ed41208637116247740e782d32aa217843558c5aaa03302438888ed0f564bbc6104387a6b61b841f7872b060a1d5c1c395010b4e4ea462657f38a3230caa80c72b07de1c443fd83c516f6) (q (ReplayFast.packedGroup 6 0x5de28dcc5cf0cce46e495c47af8f5e0ec2c19c5d30c455c5633685a32e2947f68fe81bab05b0f8c9015459a50e4f9a3c1c783305a1b7ca2c582da3321b643c158298cc21daaa8fc8f3107e0c14398951eafdf23543d4579d801a540c106823106715dbe11c81e8aeab003419f833b046e4dcab5fcf7f02f23b02b31d1c305e959263969544a68714643979342ac8b024401a5353a6a61652293c75d0a4d561e35187a6aa9f5914be696490ed54ec687d820b09da0b1a2d6c5ad17814dbe0068079008601dcb5f5339a2d617de2fd98290bed499e224943ca3ef182c3008c62a3833af47bb81791f8d32be35187a8994b013492147218b6a30ba006c72118426114c168ca50b424d3446d91db001a1c842d085930a32300a652c00d0e42327e2d78c1e99270ec43758592980716d460e4bfd8e524702006c721001a30b25fdc3c7162d2fe633b966297a306b40d795e29793071c12e4b1f8cea47da424d06b0bb6401238fc0e5056a5d52378d30b24cd1b5e2fe84492e65179e30085e68b1f0fcc1fc8ba8880b0fd41e3933887ff0fec5d9433398060e1c5e842ab87fe0e32006d835308a60b43338c9f0e4a1c8438786f3001a0e1c155934d2776236c1fc90ff2f4e2f8c6138b3f092a607a155d84505561c8419985a100cf16c460f400db06a6114c1686670e420034bd386850c16108447888ed11421eac353934d00bb16f4610400db08a0aacc168721001a4ae49a6805d00ce60d439298450d1a1e04478982d0cce327c15585cf0e3e1c8438785b1080a056c5fc85a117f510161e397ef163e510c6528caf0b1e1b5a02ed845305a00349a692b90782327c155871f0e421bcc378840529b616c43dc8b1f078e2ff2006d835308a327c15587250e42236c87f878124261a34006806700ba1ee633a8495018e142cbce94c280cf2d5c2d085b116a901763908bc93066318a006d8350e4a611446d90ff0f021a3431b878511ca1eb4470889111c6202c9438c9f094e0aac0bb982d0e420c6c387805d0a8200342d88c92801b00349d8405d85561c84818405984de035c135400d87fe0034033805900ba15d4c1243ff8c26088cb55400d8cce0e34416882f106620d442487f510a2217c1ff936f0e965aac2ee8573007a10cc00680190f7207541e393e3a7c6172406d80d504d94f8e06f80d904d94dbe30887490b8a171c06e8500a677476c99d52b388520de264fc71f0e4230ac64f983505561c846048c1f25d640c62db8c1c993f16c41554c93993e553c6494bab8b522aca46fc143037647f41c64811a3364f92155c2ab06671c8461042ab85560cccc2285a10e421fde0b38c1e85f34084ba392c1288603ac17c44938ae21532199d03105566114c1a8725305a1c843878667269a4eec46d83e907fa0fec87f9213167e1c8437b92f9175e0ccc61244218e4a5e9ca12952e85571c84c1a82ab070e2f8a155d031305a1c84c2188f111da4a1c3d59845269a4ae41558be3078260d4392877f305a1c7c39083f5078e223c3d18c27160a5dbc59f42aba062610c47687ab305a60d4c2292b911de224447887212566561cc1a982d2062610c47888ef1122611447687ab272a4ae49a685a10e4a0ff444792b30c2617f433392870b9e1c845d583c72fde309c12383fd306a1c94c16831b0e1e1bbc94881f111be0aac05c80b705c6205440887f70926006421093e297571bbc4cd899d17562fe45fe868f252205940b085f504124dba959c3c1305a4a1cc1a87250e1e1d3495996aab08b1c8438f8c2ab08760d439287210f0a0fd45f150318e422ac275fd05f1d7e0a848185841848a0fd41d754358f0e1e1431b9434b07f0204c1ec085038160ee33b94790da5506e07c813528352bce2ff8af2b0734f6455f58378d0a1e1ac1ac721185159fe2ff967eb067102cb5d9702b06304f4b19532788b24c9abe5c7312f9560be8ed912911ad60b63908c22b0571a548a3433386665c0ac14c47d0472189ab81c6f70dde5c0ac13c6bd0cb560962e385c502860374af158238b5e3102c0fc6752ead607655c83f517d55c3e39386610c0654f2a9bc6612e1e54dc3b455bfadca4682a20c8f709e132f639294412f4d32e6623860b188132d665a8cbd0c0232e2ac5d5bf2b15606e6138c230c1630a2673c6030bfe339a88bd7a709f2445ac0ac17d1dad603623d845e8593081c12982c8b00b1c7429e57ed88765aa2bebc4e10cb55f2697b822704521d32973c66d0b3e1b8c36c92e724e54fe62cf919b27f21e1444586e324e55efe46e85c8a48f19dc92356e9813e5ba2bb2c0ef05f95caea068f0eae4715c487a51ab913246ac9d4878711161b643149324ad5b099c73a5699812e05aab28c4872ca15a562fe93e6ab6f16849a6551784a65c12a72c59507d24d4aa55c4f1018e16eaa32c6d10daa19cc3d153a5845e072c156820ca487086492147e18fc22004a55539d811a02ea9afc0e52b6e45a29adc481008a01440729238a61f10bc29b52a781d60bf28fbc4950a1613228b1c75525e2146498745ad8b5a31d40eb8bf50e560f746308713185a43f48b1871d11aa19cc58b8c6f29f6073c0e9911f1709458e1bf8dcf300916b60eb8bf522c616b28f0c721067d458e62b85a102ce312a881d3ab0792074cbdf88e0974f5c8c9fd45ad8e222e9c60d92ed11c222440eb8bf50e56) (ReplayFast.packedGroup 6 0x182618d95a70c1163562e995af1bdd633e329864307271324a224005800a0d2410e838d072618266c683231a7d00161a4821d009a1bec38487010ba61bcc41688330fba1ff4c668201000a005408e81190a8205e469084e31bce03748ff8461319d0e4e1a4821d009a175c1c683930636569c0f695751b62097c6f680db05b6205440098cd0402001430487b4b1a708f43638620b1a3364c12f80a2b19f112c96b8de4a84709a4a1158cd843a0d240fd58cb82b246a2c64c5d30bae0a6415398c88177174c2eb80bb2bfe0a64c64c2151b3d631e62081d31611631606780db1a35630e4ea93e71235630630085ff18d562fe028805505a162f66e583451b515b1636396c4b103174c2eb822f0421558eab18d6ea6d3043c027846926d14e362d0938cad8b6204b6258bb8ba6175c1198210b173627c05d58a1811a548ac4fc7c70fd606c2c4ecd511ac617946ad5563aac635aac3ed87d18dd625e9b087090bae17541f196ff28aa1112c46cd771ad617946bf58898a724152c3cc46f08ea37a2ab2c5d30bae55926c7cde50bb6363a0d3c1a72d55605e3be87a2a4df49bc2bd4d999c3637bc2ed8d98af1f55fc6bf56ab8b5a31caac8d3e72f1e5412969c23f30d14ad611e98329b27175cb7047279a0212c46f341a7834e4d842eb85d318c2627496995912ede2c5c95a8c570e4e5aac5c281d31b22364c2de8d94ad57069c9b087090bae605a393c1a730f24b4c9b08c730ba63184c4e959118d21c9c3898b170ade12243a5983311a2020c943961b27ce0ca45c252b5834e4d842eb85d318c2627496995912ede2c5cc3c86c52d564ad45c256ab834e190cbc555919b76069c9b098790bae30b4ac88d97065207b2ac8d361162e31840e98263311a2e12969c5d318c2627463992d32d5603bc0798d7f3112564462b56ab8ba63184c4e8c732d5662262b785d318d21c9c6308713034e4d8458b87090bae1d2c468928727ce2e14c0bc3e328aa30b2b55d2d30ba63184c4e98791c1a5aac3658c571bfe16f470956aba5a6174c630989d18e6069c9b08b1713ee27ecc3c864b0e0e190c37987770d9a3744c3a823b1b2e074c5c28399011211fcc5052d3834e174c32186f32b5e1dd20d3c5d3034e4b4c11f87070de6188cb06848931414b4e63a92d3034e627c6308b172d56288cc4456ab8ba631a463092d3034e0dfc38485d70de60e5c63981e9067e4c141e09816a5a7192c329864313f627dc96981a706fe627c38485d30de63184634989718e64c1446888cb250e1eacb5592b9039e0f0419f589797ea627cc108dd702e2625ac5bcc75316b60845fa560d8ba608fcb065897834e627cc3c83430df61954384864314465604c5a8291312e4834174814b1a8e0df46b1841902ee3d9ac5ac3e718ea49c46eb55c799ea35b41328d6893eb07a419882928de31bc43a641a793ea1c24379833d034d28b6119820e834f27dc4fa81a7145a571cc5a925507cd62d632a864302e20a4294cc85711c24442516c7090de60ce4630929918e9069e4fa87090de6069c19c8d3d1709069e51683d9034d62ce2449832834f1c2437d9879145a27d4140989706ea0ba40d38418945b27d438486f33166571c38386f324aa011429e8a2cb1670cf41f358a582926292c58c07f01060702c57c08100fe60cac42c149310962b66dc8d9504ca34224fad879315a569caba864b0c8627d2c56d89f0e121bcc630910718e96266c4c83748b0714f42c152998caa190c1478b8525322c5ac55c4c3088162a66fa85c11be148f62eb8043046a48f40f458a78ba617542ad845eb14b03bcc4258a38e121bccad39875067536166c285db1b3d4a661e49298b14314ec616589f98c2174cc4ecc690c0231cac4dc6fb0e12174c2eb837711725172abfd57f1ad16266c428378b12f1954321829105d20bbc8df58958bae17542b546e18dc21772c49c0db11bd624632186f30ee9623e0708088b11b0f8c6eb5889b1122e12c45c6430de605cc3be588983a6365ac43cd991b7a09946865885831a0702c41c233237d62062e9987f810201fc310587998de1e9cc3c587d96a20b5458b587b8d4a36f2c3cc5d318c231a42ff97a0b0ef1bec38482b9056a0dd2c3ac5d704f65b82ae0cd7f2b8235b295ac1d31b310c9e181871b048a074c3c492b5064d61ce6ca85db1bd561c632987070c861754379847f0902133c29c8444b0df003cb3e55c98c02375a98cc0ff2b9117a639387130c024c642f4586d89121882c35c3210646403ac34c4873065619e32486510d9d468e00697672345619609e81b0a477121491d58639f4e391c1328fbab0c32d0c16a8b08b0bf3fd487a85c321dd507628f871d283961762e085bf21d544661899118b0b714649a8570f8e225c3ab94c5a12e5246dc3d592730dba4bb2905c69300ae014424a920aa2b71c9c8ad58598d2e1ce4b8c58578d26191c26b86ccb0ab0af404c585387ea4f7c88a9190937726ec4df8088857f015c15f5851892a130cc27c42309e1613607580f3297d612e33d877ca31f052caf545e191da444c477881f11e2202c943866b048a0c0c1e1871b03a64f9c8c7826b064e016419585e108de08a48bf5849828649aa92cd2590af5611e1e3824507e661163468782a5db168c976552baa56236ac21c47908bd46663979198b06b1b7c3b557798b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x8062eb825f04ca514c6c6411b80321fd40328d9f03461efc08d8d2105be340404683631aea028c12f8d93040236321b1c11b1a420b7c680808d00321fd40328d9f0346013406087bf007604f4c688d8d04321ed43e580bd02fa37740bb95a72db6356216fc1710bae50846c680651b3e00643fa8dd32b62097c04886530c861324b71411b80321fd40328d9f03461f4c02882df1b1a046c6ba813d06c6010404791a901ee0e4c6e98587864a042a1c9c6530c860a041c9436380ca367c00c87f503460b7c060811b1aea04f43df8d0106c6097c9e585038e4e37aa1b1cd8d0432039411d82f3283e0a646ee92ff06860d346ac814b2d990b7e028823b0032175c0218a2303d2508418d825f1a02326409a93191ab1046e00c87f500ca367c6c6811b1a0208060b78dd304d256c208dc173319e046c6e941a39bce175c06f80d301b203746d88d211a0235d40b99421319e374c6c6811b84be56c2032c0c11bce08c48df806501be034c6d882b51a41030623081a280cb0194ab283611ab204d411891bf06b6377430483430076192c32a91ff0fc64e24adc98c9059a05dc0bd964d1ae9019611891bf053255941ad8ddd06c2356403287e50fc620643e6811b1b620ad4690817f0181046e11891bf0532174c2eb8221045236346f681e90c3a097c35182de80cb55941ad8ddd06c2356411891bf0686192c32a93892b7236c4166817b044208a46ba8d8d1bda038c27680431bca455ca498de8803300ec32587070caa1bcc3ef80192aca08c41b0835b27120d0c30491bf1ab208046d882cd026a03e408e854109c613b46f38de50a7a037ca4987b31bd208a42c38dec803300ec6cf804d00ca00646ac8135260608043d9811b0a06379a08dcd9f0032356409a93030076013410087b3019601943e4811b1a02035c06a83628f93216c2428479090e37a46f28ded0a8a1794229450381be03741b1cdb11aea08ec9b9411b9b3e00646ac8135260600ec02687df04021ecc07c86fb0e121c042e986f306c637a4abc92d71bca524c08d834d1bba569c6d880db089705b46ba43639b3e00646ac8135260600ec02687df04021ecc38386f302a60d8c2a0858286c7054c07c8135117604740bb834d1bba569c6d880db038235d2100c46103464b4c95a8dec8347174c1b14019803208046d840198c961954169844b0596030c32a864b05a6112c16587c91b3e086c026803b0ba600646ba813d0a0500660a580191bba195432582d308960b2c0d181c08f93037c2718de6889700646ee844b0196035c06d80d11a0235d4690808f031a0322225cd9f043600646ee80651b3e013401d85d30896140e3d984610a05112e09e81411aea37a40c695d686c7582cacd4019829601946cf8019053e5b346d840199b3e204c1008db1043600646f380df05c202ee2e986a30d4a18746f640199bde367c1008db1029601942e991371bda61e43ff87c910b6136c2718de51a421794a6780d10022006405d845102ee1504097420182965b34032cd9f00ca112a0ffc197261901961ae8ddd06861ffc2e981ff00ca04f40a08d751bd20d8c0c795e51bca00a41008ded0912582a100c87b0bca348410080e3298907fe1ae8ddd06861ffc01d85d7260644b46f6987916ce07fc0e18d8d008648f469080d1019a565a91ec053263107fea7081ff1a4217942768de4a25b48f41ae8ddd0296014c1a1804d0ffe08fcb628d8d038653840fd8d2105320a7c0d280c91b62006c047961d1a02118489687b2ad8b08fc2eb8043011261a42308de70f66036406f95979a0250846d853038436087c6d898d51bd948f60a580530ba60204acb82190436087c6c68db11bda48f498155978196020402685d30f66140ec3c960b1bd9112e1a18d9f009a1ffc3ef803b0df61c2438085d30de635641be813501f256e408e85412b4e36c410d98c92b2e020406596c525ae1ecc6908de50542112c281559782ee565c0e08d2102f235d2c64c13501f204742a086fb0e121c042e986f3010a054c96b8de929263792b62c6fb0e121c042e986f30102032c07392d72d8a1ecaacbc177038235d406d87b309c6379c2769596ab4f569c69098a581ca626615c95f6ab4f05dc0bc94511ae94e2611d85d30bae08449c491bf06c20ad41a18ddd1ab234840bf95b896cf013410f87b28c1301340258d9f06c235621c8c0ef07220d241a28d59310a37721c8c0ef24860dfc0f8839131aa37b43a48de902a218248d0817731322d9c6ac970d1a7d2d9e0c6818b1bba6324690439187222d9c0f883912b4e03bc1bf98998df61c24c4c4b679b1a0dfc38486f31a7e0cf45b355a79b1a0dfc38486f3029234fc19e945d16cf0c8c5b34391a4860a6410e804d0bae08d4a1095a71a020c6c1c88833314a37ba896c0d9019a379c69080512259629601c80ef05f61b1c3658de72b3603648ff559d8022028a97fc04d1b1a56740e192fea56b11a426d8de4a4870dfcc5198d706923564921846130f24ad46f656c59bce565e2328de4a48737bcc528d7506fe628cc6b83451bba34fc6c683230e121bcc19e813f2b2e087402685d3165e2dec5be82b91a42033c8ff92431066097c1ca96c50c0237b2c3cc46130f211a4c6cd8a71bc962961bf98a331ae0d146ee8349314a3562c6bcd3f027e08746c681c3064607ec3fe882d0719) (ReplayFast.packedGroup 6 0x1546918d2b1a5234642f282dc9923197cb7c4c8587be07a25eec13519212bf633583c7257525765ec81c0817f001405f895d103235da4aec0050baa2bf423f87ff0882129c4ae8d032c8e05dc0788bdd1ab605240e04bdd953e1f043ea8f0f1a81257623f905501e2011402b895d17b3055cc654afd800a02d4325865309e2206638386f311ee55bc29c40bf800a206405f8afd0ca6112432580b509e1150e09a854295fb062423f905501e2257638386f30382054429c484d8c96194c27844538ba6213205fc5d30baa35e423f87ff088233d42538039011a033405296470f821ef40bb87c7017e0a6422998831ad60a846b6884d8d92461a229c7d5109a01246bf84691a663c3c6a684531ade04fc11587b488a7114c48cc3612ac9114e6bf8469089262346b58453054e1504a168d7290ff38242a28d6090f70f1c3b848198ca6112432580b509e613c2222c7070baa1bcc22288158882120429c48139c3661ec70147ff8baa1fd623f98aa8dc31c5c33386e08a07014c07f85028fcb1c1c2ea86f30a7258023e4d63d0e4f51ac05144a98b462b4a002c0051a7d112e37d87070723014c02b856c86c701c4039983280cb019462942dd949229742d08a828347332c64285a319bd046e02893b480cb174c66b40198d8a1872005c5d30baa610a002c0050032370c11382231b62628c6c64005800a379c00c8dc3027e002c6ac80f90236340416e810b0fae01943fc80df034636c46cf989b31010b7600c8dc30bae0c6c19183211b1a374c151c28703d9046e0058d5901f2012c0028de70032370c09f803b19da192c32185d701b20194085831b06460c846c698a3068255d40f68db11b3e51746f6959b0da2097c9b083490d4a443c5ec82dd17ba12a4151829b2371019607c804b1bce00646e1813f0076174c2ea87d10fae1f748ff84612b3611946f2845f0a8204741a183493176367a005c0051bce00646e1813f0076014c032811b0fae0d8c0058d2100921ecc3df83911b1a0c8c08580f70896140e2eb85d5008259121c8c0051bce0d8c01d80650032370c09f800b1a4201243d987bf02361f5c02985d70baa010c1c8831b021603dc01a8091089734042818a9e87230064c518db10092370c09f803b0bae0d04aba81ed1b3e37b412f956c8017014c0058d8d00864c62005c11b0fae0e446d880051bce0d8c03280530032370c09f803b0646042c005801526321ecc02087f51a0209940ea439180a600646e1813f31463634191810b01ee4c640cb8077295e61dc09443638032370c09f80cb01be034c06c80dd1b6234846808d750722023c0c58d9f056a032208dc0051bce1fe408d80df01a6068c6d88d211b3e080611782b5237d046e01d80051bce019400c8dc3027e47fc0268d9f001600646e1811b06823634191895c82371c242e986f306360cf4a69834322650196230847108ca63646f4400f829a07ca002c0191b8600146ba800f064205bc6e9400f80321c1c38486f3001e340408d8d8d067a01946e995c304d214f457e411b800a35d400780190caa190c2eb98a3023607b40b782928237006438486f3067601960028362801f112c002c005019e046a002c0191b861f2409f85d7040206c40328ddd001e0c6c19183211b1a374c02181eb258a07b41a0828700fe097c6cf8d010e4e028c045808d2352348407f95f71ab20a6400247278f821f1440c87268f93174c10b822b044e37b46d886c9090e1882007c0191b8604fc10081b100ca37740bb803b0ba6175c3e487c1102a003c6c687e51172367c9218299295e34840bc8d592c32136c6f48de508ce37bc65286cb04be0bd23f2c0190e121bcc19e8d8d1b8604fc3838db10fca1ffc68081710a7a374c1318afc8fff00ec13280a31932246400894810f651f9632a8643052205c4147400f8032175cc518db1001e07b41a0825f259a367c16d829905424c34690400f8032628c6e1813f00761c242eb86f306761f941c694d31066002c00780f923fe05c46ac98791a0237b4051825f2edd1f961da80430c9619542e983432266367c1a48d5900a64c6416584128f9300646e1813f0faa043a100c0191b861fbc3f8881701763634393831b04011c9e00c8dc3314636c4113813f0076175caba81ed068237b412f8d9f29420b6c6f282a109be3482100c0191b861fb43e9813f021d0306465874a81771fb43e9948680cb05f408d40199bde03046d882011aea036c09e80bb00ca00ec38385d30de644dc6f6822900323564c3c91ff10fe1c9c6f4853b1bd616fc6568cab0c0215ea393c065003235640a587070de6121429e858a803300643e98f0e8c1302340514201818236c403280190f7e05bc0b68dd31a02099c06b8200818300643e985d7018234040208091284205c46c68dd3064a05b46ba813d021603dc07c91a900a63562060c06500321efc0608065019a046a1b1c16f1ae9030606082018146023408dc4e31a410306032825f047603cc17e86cb1bdd02ee02686092aca367a032c11b1b6201946cf803b009a00643fa81a3043608046ba813d1bce03041b18ddd01760a84690805105321f4c2eb85d52bee025c03a803501ee59f205dcde70176030497b43638436013414f80bb25ed0b7e25880a68403046c6d880190fea01946cf81a30f7e08040b68d00840302841008503014d)) (q (ReplayFast.packedGroup 6 0x2a7c15087c10f7a2d743da87c7035a4e726a8c1a9000a34e411487ff19e200e405f80db088a129c0a194a10f822a7c69ac4e31a2102d623481a9000a287469c82290ffe33c405f804f01b61114253804502a602d46888051247608dc69a8265221e04dc98c8d30816b001450e848102a601148a88d370bca33c40d48d39088a129c32586550ba602d454f82a105961f044a788010112533c11b81c31a6934a60bc96469a3f142c0324ced943a138cab78d229917138c6954c89aade28720d4c0050c86111432981a9099e138c6448005143a120432184450ca606a4267845301e602fc022956f2c32322c6778d2b1a46344c23494c10456087c68e96311a31322e6448005143a120432184450ca606a42678453094e02fc0678c8b2c8e55ec6858d0319e611a47b385430686087cc408cf8991702fc067813d0076001450e84810c86111432981a9099e114c25385d30bae05e40be8cf30fca358c6ab8a9f11721efc5b38d509913190c0028a1d088a194c0d484cf094e02fc67884e31a22591c47bc1792c3234c20d4c17101d600143ff8a1d09020114325865303524d6c9259238835302fc645813d143a175ca108c891a7a043c3eb87d9106a33b40d488f70b8236546e482232ade37d40278c9988ca47fa47bc0bf191604f42eb9421000a287469e810f0fb220d40d487d719121ffc2408dc51b22088c1c68e03068655bc47b9881193237c46ff8d0188d247fa0d4c0eb000a1ffc05f806101ba32ac6e2808f04020e346d183451bbe0ae40d44ced800a322c05f813d0bae508469e810f0fa61fb43ec883501d61ffc676806101ba32ac6e2808f040206d41c68da302ee0d1406482b91bbd33b664580bf027a175ca108d3d19bf043c3e9962e9917001450e85d72842322407587ff090202fc0228d451a86170406e8c8b00a60534c5392390112350469d8217009e1194c244c8b817e00143ff8d4301ba35142e085d7284234d46988c8b313634f469d9881044634dc1a488de991702fc09b8005143a1ffc6a18d450b8203ac22284a7090201149ad92391a22015c0bc8d4108ca322a66bc5d71b3a508494b49f58caa190c2eb8d8713ea288a53dc64b0caa174c2eb8231041e08448a8835b01e64cda451c71b114515de23884ff248215da50eca1d14f532962718cee94f7001453d847f1949332e06d80d519f532b62a283a09933013c0268da090ff21fc6fa4a7b817e29ec0028ca51bf6308438393812b1929ee53d8c9899570374ae24c998ca6001438386f30a72192ca204c8ba4fe350a644c03b007a34d2643ccad0c0232aa53dc051000a011422285d7194a021c329934503d261c492a81711a7a29ec00248198f26105a0d4c1a90191042e08598c11821042e2e98c891916182c64340bf800a042c40c80be965b1b2c3d44a7b8de6190c3be85d314f62e0c5c08b7b16fa49c4ae44a7b8e0e1c242eb86f327020ce482a808703d12066b2b8cca8fcb358c2348d5a817f1f9408580bf103200124aec3471ecd206653d8b2d1032257253dc7070de602140a8988892bb29ec68881c102ee2574038805300aa32646898d19312e3d9c1a18349073634724aeca7b008a2572596ca7b008a175c2ea81890ad601bc0e04a7b8baa020467647e5800a02fc66b810b14f61f9424188f71a36583468e85d50882192c32a87090ba61bcc0a88d1119be188cb3d82331a2e0cf416583230382065468c8d1d0df61c2468f8375053e0d145964a7b8216038c50e8a6f82a2595250ec7e5000907ce2e980188217335c05f80051a2a07cc24188f72c1a340408548f78ba6634a085c005017e34540f98483306635bc6b682271af2037c699813f00761754241844100a2011432986430bae08cc11c8d6b1ad2287402688f71af6133c047803501ee042c3eb87d923fe57848af8349314e353247bc56f0fc907ce2718d7f1af211cc69981f319ea036447b8a6f027e05046b7935b1af529be5378d69040235ac0e18d7f044a00f402282011ad6039402885d70baa025c98c80351a9a03dca6b892d869a62646b948f79af207cc67a80d91a6635fc2398a6f1ad2089402880450c96195432195c10da2571c148892d2632150c6a641f39a6623dc0998135028235346bd848103e523de02885d50bae0114047803501ee34cc6bc8d7f14de35a411287070de629ec06f8d6d040235ac0e18d2905320ae469f8d5902161f443fe94cf11ee35da6acc31b2e42287269fcd731ad208046b581c301ee023c0708d331a9a0d340b894c71ae21f442c34d2980a2011404780e117b2032253dcd7f14de35a41128d7908e629ec02885d50bae0114047803501ee1edc6994a7b8e0e1bcc027804b1aee353447bc47711ee629c29c4a6f9afe0144022864b0ca6190c2e985d70baa138c6bc84731a5235bc1158d333146111409f8d6d2b821b4426780df011e00d407b87b714f663045374d2989c6175c11b81e90ca64d142224d2180a2011432986430baa12040a98441311e133a66bc0bf19ae3602680c7ff08fe114c6808cf51ada035c2ea8441094e4b4c6998d6f027e029c3e087d5021e0c6caba8a1c9a03175c12f976f2b8d33b62208cdf8ca6190c078955499af001466b8cdf01e205440e081931a59337e22286530c8605b42674cd7800a34b4665c19301c660f4652c7070de6622264cc5d300a2) (q (ReplayFast.packedGroup 6 0x32c1c9956f02a202fc24381c102ee1114c4082010686344c229cf671a21111600c844508a5121e05f80193136620453784539a56348c2f28d18817f006424280bf090e29bc2294503800a10bc2ed8d8522f60d246a74453b13600142e98d131a56346468e834913162f5c4c485db249a08d468b40bf800a174c10080bf1a56010c229448782a2070411d85030d96121a281c64b0caa13f6ad282fa890f1114696445394d2176c68b444582a2070411d819126e50e4e04780cd001e138c68a42a38ca6190c26841a9896631da047c08f1a0606a400582a283531c1c002842f0de6023c681956f0a7606a2151c4ed1a0a034c67741a9801e33d4002842f0ca6190c379816f09a234243be85a918f1023e0078cf5011e33bc0c981a91a0a037c67d820119f20a8c6788cf3000a10bc38387090de6053c0a898a319fe626c29d8cf7067a0c8cad142a3801e33d406581c083533294047ccf1000a107c679800f19ea018c065842f0ca61c1c32186f301a603446828cfb0032342c04781a90a7a134468482a30bb633dc6c993610382057463c42a3800a10dc42587db1e1d06a600c8d0b19e21c24379814f02a255e4c518cff067a341c5ce8cf6811f034c682800f19ea001421787070de615042a28d0702a212142c1400f801e03540678cef09c65662007c00f01ba032c002842f035232ac1c9808f040237546d182a30bae50846c88005085e194c3218d432b62097c26480b2854703740d480050bae003ca108d9119560144020808f235203dc217839300be1fe43eb8dd50b0e350a0d4c005019e138c26d8d23083e003c00c8d2b0bae508468b85db0082018c06581a900a60a8c242814d011210dc117884f1a322164afc42a38082138c2eb800f2842033c68b84db0352348c00280191a56176c031842f0e0e1c2437982a31a32246468e94b71a210a8e002841f0bb60a8cafc41a9819e348c002800f003234ac2ed86fb0e0e344c0d48073090a349c2b68545198606bc5ec8ade8353033c6898005083e003c00c8d2b0bb6018c0d48d270a8a1134151c85b10a210da0d4c0cf1a2600142ed800f00c2032c2e980bf1a3257e42f2886114d6200c91c946d1a3902fe02a98812472626a05ac005085e363c2f28d848033121c229400f81b6631406e84e31b69001600280bf0352003c66587ff0f79003e05f8005143a003c32184450ca6133c05a813d0352175c28184fd042e141c00c87c10faa043c787831b054607ac0f9929725f624646b14507842e08a4115822513ea36aa281c0bf000a003c28187df0c86111432984cf016a129c2e98ced0a0e03e478781790fae55f43e18541153e459c6814507943a55bcb0c8d5a89fb02fc0028a1d001e140c32184450ca6133c05a813d0076013c22487b308d200643e087d51e1e0a8c0f996190fc90a8eb0c8d64803302fc0028445094e190c32984cf003206a42eb8a9f2796097c64581f32ede621a00cc5d31a1a0064685400f800a2874240800f000a1ffc27e80bf016a04f401d81a9143a21c43eb82a31bfa36e46b0804b2ade62a423291ff0452089c709960d1b910a8e00287ff10e21f6441a87d70a0e13f405f80b5027a06a450e85c11b6a3574025956f315223dc6e28227054606c41c6817702f205ec1a48d251bbe368c07088d891ef02fc05a813d00760014b068dff16ba3402151c31b0bae0c841918dd505463642438c4fd016a02fc43885c11e1e3572438c0b51e1e35823dfc5d7042e08840f58d948a0f1fb4281c005016a02fc3e984fd088a129c2838f0f0f7e1ffc2818d5d0b8235823dfca1d2c3233ca27ec7bf09fa001468f84448f7f02fc00284fd0ffe06a466580b5027a21c43df962f017e00140d48ccb016a04f422284a70fa6141c0878cff06360c8caba8cf68f7f02fc00284fd0ffe06a466580b5027a111425387be90e302fc00284fd0ffe06a466580b5027a111425392d30f7f342cb1785078f7e1f4cc3780a489fb06a400284450ca6190c26787bd09fa141c4388dff1b7623dc1138dca90e3141c0d48a7b10e208ac1148daa94f711cc2348c891be121c63de80b52c0a02fa283c64309fa1ef400284450ca6133c4388b5d0a0e23de47b804f08ca29ea5aec1a9143a001432586550ba6175c10b8d9d1a420844b7e820e94f702d42a185031ac5141e4388a7b08ca013c50e81530c8606a427e87bd000a111432984cf017e02d409e84a709020114057915119ae150c28385031aa529ee3258643035213f4368806511ef2874436d56f1bed141e01d84730d4a141c43687d52c0521c63258643035213f436880651bfd13f62e9861d000a287424085d30d46188c03884fc8f7b06a405f80dd01b636d227ec0bf016a04f40d48005088a129c3de87ef10da13f46da87f381b606ea3dec643000a111432984cf017e02d409e80450c961f5464484f1011e46a407b8108816b2874ab78005088a129c05f81a91a72036c6a080b51a8611946a285c10f7a141c43887f30c86194c26781bb026e140c69847bd835234e42e986a30d4a18746a340b5816a351c00280bf0ffe33c49698d3b028634d405f81a9000a287469c80db088a129c54f87bf0fda23dc0d840b5800a28743ff8cf1007202fc02781a91a72036c22284a70902011432586550ba608a42348d511a76054c53d80b51a6e039c2f282cb1a22) (ReplayFast.packedGroup 6 0x555c506493380964bca491c041008a39dc86b84af21e1161e9f394f32fd1152e184936e8a77074c28d4037806e262c4e34405a4261c4c02288ef112225b201bc07700f627544988037080a162428f856f0cd21c4c3f3872500f214ec3a588d11196232494387ab21fe177c9768a650e3a152c52d85d327d61cfc8ec8627130a4a7c1c38923134e074c9ac89668a97484c3f3453b8bfa18049f58a5a880b011429b4037943a1f9c4ea89310e4a01dc022807b080a00dc1f4878511e223bc4769287112246dc9398517149617f4300854b0a7625c42c4454b8e3a27ba01bc405143a167c4ea89310e261f9c392804500f201ec4998a4f006e17f4311834b0a961d2c3a6856f06fe25d429d800d0e3a5c0c2c349758fce1c94385851f2d66260a2a5c7e712621c944ea877f00ee011403d88d111924a1c99d93e70a2e25d429d858923b216dc6e0434ba5e24c045fe4037949e10143f389d5126228742cf87130e4a173c3a9803714d249cc99d88871116224c464887724b623cc90989d9293a267c2b891fb287a2ff43a785c50a960d2c232861312ee0c0cc124a698fce24c439289d50a2e14644cf8a6914da484c4ec4a6d91e223bc9438891149529a649889d50c022762527c4050fce27544988a1d0e4a1e1447888ef11da4a1c44891b724e64bc428b8a4b0bfa18044cf89d894971c4c02293e70e9615bc29d8975801a1c744ba499f8fce4faca4e8983933e0e1c4c149339266167c24791269267101450e87e713aa24c4389872500ee011403d921313b224cc37b870b061214ec2b7858927d617f43a588d1250e4f9c4ad4933a5f20f744f7492b84aa0c3c8ec820b0e8259d446744058fce27544988a45143a101494f89f512651016202892a948b19a4342860b09f22ca4bd34405880a2a1250ed6a313a925c69f589d892631f9c3bf89f50f461bc462989f5151228442d2804320361f9c3bf86f113aa314c4fa8a45253e24c40e98a1d12e1291650880750086011403c807b18d6189c28a879f09f2489c8784a398dc647c2378c7e70efe27d43d189f513de273c3f386f1146b23642fe8041008a5d0c4c58a450b42616c51c8a3514da4fac3018a68947317f4305860114724fac6314a459496182c52248d98bfa01dc020804500f629ccba198c114fe4fac46c46f180820114ba186f092db1d2c2b785368de301e403d862713ea01dc02286f118a62a2429b90f90b1216842d48a4e8de3010c03c807b0c4e40747a489f50fce1c945378a8514da199c3788a1d12d929be021901d1e9227d43f3804514de29dc29b856f084129be3f387250cc21bc44ad8a1d801a2462378c711064a0c8c37849f580ee011403d871d0a6e2636a7b853c923301dc022807b12324a3a4c5c077008a01ec29b85a90b11262624a84d0925b173c92e47e78f7a1f9c4fb49198a3e236247bc5710e521d3a46cc5890a6d21c6022928c90c319843b7463da43618f4649485b8cda4bd2427c4452d49200e7cf83251f791ffe385853c8fcf01dc022807b0a6e16d42c447e58dde1bf429e47df9f463fca3dec07b00ee01e403a89ba8e4f1d843d445e98e2254fa2c3c98d12ea0e0c5444583811a0334393939c8a4f1a242f445038b9e46ec402878889fb4f9c1e1979e890f092c17e44778e8600341838526880b0f94202445387ea0c0c1e297cc888b00341839766880b092c33d95a88403015402886590c9e0b420d4c4772f51064615a82fa823700e40249584817f2d4405ac3f51675023e337840480c717f4a2c405f8c161a14333872523e223c47fe8cbd250e54b2005c00b001e001421787070de605b40b8853d00be35b406880df1a2a138c6bc405f801e35c4699800b000a10bc38485d70de6508402f8d69067e345419280d3172e35e400c978e80bf175c00594210082003c02f806101960144031816d17b24c3415c8d3e80c701042eb85d50235002e002842f0e0e1bcc04780d7017e1114abc800b00c636cc6a98db70a8a14d4002842f0ca6190c26881a91b71018e222808f019a003c06580b500c60d0cc4081911a9a34544968d6a80c702d404780cd001e032c03182011a2a344c89a817708a5018e05a8445003202fcabc800b011e0334007805f00c601840658005090e06446bd8d6b311a35dc20f854508a21f9c43080152bbd06460a7913509fa5b340c88d2c89fb44d411d864b0caa1b2c27e4487816a023c066800f019635341c98d12816b111400c80bf2af2002c04780cd001e174cc4d9881090e02d46af8d631aaa62742c140b5b136620400c95790016140c05a45838e922f6a281cd9326c2626cc4080192af2002c2e98b2d1ba22f6c5e68df30a8a138c6914487b1366204ab1989b310200643798005085e1c1cabc853b3146002c05a8503090e160c6958d230a8a325a281c005085e1c1c38486f31ac634c46a78d550a0652da2c1c707000a10bc379853b0b0636a41a48dca8b07325c281811703262b5a243cdc70692369205ac707000a10bc379853b0e121bcc19e85d3178a2f1c5b280b525f5111605f808f01ae033406c800f0196001421787070e121bcc6bc8d5d1a4a36d41008da307263714c4d83490a76350cc51833d1b220c8c5b24393829e595205fc08f019a036405f8d25001e35e40a880d71b6a064c8d040bf817e023c06b80cd09c6346a05fc08f019a)))) (q (q (ReplayFast.packedGroup 6 0x1bacbd94969860e25a24bbc61b255925ce00d965092d31d0c9f6485d88d2213a3e6c7cd10ba02f4009844c92cb107cb154963807203343d8496181aa0374738495b8ebe0c24aa4495186e64f5c1bb494588d611cc866493d807600e471449398e5215c4a97434f9122209c39583832fd20d3c2fe96ec924f11fc29b4923a7d62aea490c4f925e2476c44996e692370f0c122830311b644a41d848fd80361c1491691e691b30c041c18782917300341e98338909f00f4a0846b982de052407f81830252594caa9809720ae16a40b5455b907e488444588e70b2e18b43b742f78cf60a3414981c703d501d61bb88b906f1011600d805324e9010e2ad89730062117a020c01b001a0ceca76870b2421007601f84af08d64c8200dc01b1302007201bced921920a9c824401f8e325eea00ec04513ee00dc49e801f003a0b542dc82d312b601d4020804313de23f448d8661051a5dd41ec8990836f1984bba407987b20a3200ec01d13bd007e00e89df11b206dc4ad803713ce24f433083e90e3200dc00f80790d0e5a044c88403041a25ec1c1872b262e54744ec85fd2de506de17b85b512b6236438c8751003a16bc4ef89c3139e271c4bd85a10a320c0439b81b685ef1a7439e879b003a01d43d4407783f2412200ec95b008a27dc03c8077074a23644ea89e7003a17f4490899105ee1b1c35c884f12364a64c61484f8082010c95b42f7803a17f446282f712f64ae498597e8803b00744918990803b27544938691006e01dc00e801f00f2213c4ec92910bea16e41068403061e3aa41bb484f806e24f400f80790bc6083c48c884e924f00dc49e801f00f21ce439e820f13b2213e4bd8383109d248e4ea89218cce00dc49e9681006e24f41f885b911f9246639e84032515236603a89ee909f07e47fc46cf8ae2427203ac8d9109e256c03a88d900ee010c03c831b12321b3c8088323074a4212367c31b00ea01dc03c86ce92330c6c03a88d900ee01e479486cf874a0bde490891880f7418c7318269200901d646c86cf006e01d4020804300f21e7442782fb051a01e403d8627006e24f44ea895b1236279c4ef860b05ed23661ee801b8d9e007400d85b902d616bc36747bd861e0df23c1c71b27910bde01b8075008601e412f82d503a60bdc80146cf808a27da1f0c6730d221b3a022c9e70e4a1e0c47888a1006e01d403c804505f61ef44c2868d0086277c4ea865f0c161aa416a891b07c25bbc8d7895b13220f042554783930a4f7ca0b88fd07e6056c4c845038962419a0b4c00d223d01160b489ef008a1e0c03b8041008601e428183c104c6099c4278e2b12b60e941908e4a8a0719cc4c2807700ea01e403d89e70e4a23644ad84ab13220f7487e89ba808b1e0c02283c1109e140c12f803700ee010c03c929313aa0e940e98ffb06423be2490c043063e0c8478149198086402c1928f1e8a0701141e0884f12b501160b4804513dd12ae181945a808b24644c2878304861a343a9867304be00dc0208043008a4a4c4ad89d50cd6074c2818e491ffe123425592aa92331ef446cc3e3109d1e0e0b4878313de19cc46c89b5123523664c2824707e61e0c427895b13ce0c0c39293e1282d1e0e0b4878313dd1ef60b489ee8f070f9448d43e1806e01d403c83e105f65bba222c3c5088905a60b487bc888b0fcc4d3416982d21a8c3b0877f00ee01d403c807b088a129c28a879f0c4e248c438878318a521c62d284f921dd1116222816912322844387800d12c2017c50347838c16295a222c07b02d21a8c0228041099614dc2b787610efe01dc03c879f0b12189c2a0844521ae136cad590e4888b05a403b807500f201ec46c8a350842295a0b4c16918d61c44392803712a21a344c18a5f26824bba0b4c98502d2246c2228939130619b43c18969079221c43928a7290e31a34aa247838f060f244ad478384861a344c18753257246e4471848f250e1e0c255910d12c6262c4b24783a572238c4058983048619b413781d312b5111601b893d02d2260c4c0866d0d1a111449389ab04860f1c3c1444582d2260c4c0892112361c5c2e7800d0cda48544a283c1088a25dc438873107f244144d149458e2e4854121868d001a1d4c8dc848f10e2268a490c037128a24845108afd1335265e392874e82d3010c0b4800d132e0f4c88f499782d2265c4c889830cda00dc4ea92bb1279265e1e0884e82d3260c3368169130a265cb40895a936b56a41278990932f265c4c849398e2e1c644b44169930600dc0b483f3127905a633b803702d24a2449c41698d1a0ff44c888fd0b6e05a44e18405138d269e12398448f070fcc3c1499f878e1e0a4c1c98313bd265e33b9288930b00dc49e4983af7a26d24c0c00d254525d68f88971a3265eea4b6c68507f64d3a4b3d12921fe0fd4a1a493191e22284bd7491f8d0a1aa23f3c25508025362378d3ab24ee44322a1c04b0a85152e34286612a8900de01b87bc880b123c2d19322806f011403c807b0de227544988037080a17f43138623253e247c29b87130fce1c9403b807b0ade16243a591d911a22604943838727ce265c2a58960880b1bc401b89d512621f9c3928967293a2824300840492cf1bc401b8a03126227543f38981070e265c2a5896113ea28544b385a102ce27fa4b3c66706020e0c38991030ed2247c470929f1122) (q (ReplayFast.packedGroup 6 0x299600d91ca94c7006c8da4a5f8036474252dc01b22a100d600d80348113006c0444a57827632b2281ca570a0641c425790688a0712cc2814a579cbe396c2568e58949f099c1318e4c949b39ac132901094971a44b934a478e0e2c8c0024a358e2e4712513c75b2ed5289600d8705062e0c5412793be94430b3caf64a1d87aa0ce250ac5cf0e360c0445f4a118e0e1bf438186f52f611a2e00d83d324aa4d2c184875f001a1a2c6e781690a721c3411b835f2cc1283e0e29420941b006c2429222941348c40bf817d1eb1249602789248fc30d343f04985829e2612503c3092345280e38c9102914719ac451499d8cae267242ec04f10b924862cf892093f31d7c4fc40b587fa02d227ec24509f90c9e1e1832690f719bc43d49ff87de547a4fbc7112a6d27d6006913a89a704d4269492b88c6599245cc3091171010e23d80428a53100449543e18f3a0f8222bc52908ad27be066939c93cf0034b9a49df801a4daa4ecc00d26b1273e00694ec93870034a854339801a0ce219fc00d067d0cee006833a93630614aa949af801a55ca4d6c7572d5d26ae006931093530fc4bc649a3801a5b4a447c725111d2676324931a8dcb1c54372499981aa58824c3c00d220d25ee006913892df1c6c95049578e265eb245ec7191179253e38a9510929b1c4ca7d49378e4a5a4a49ac03f2c1d24be02a9282803b12bc42987c1014a0024009801c925300341a0492581ba326248bcac115520f1c54749098f56444c18193c50c5e0eaa463c40d0d3e4f3a345c01b07a600340b1911f03c64742081c37d06ea040cb5a4681a8b223c2047d10d18b5001e0288057138e27ec00385bb093e13c4a6186810d261a6448088c714c2254c51d8c6307fa1a2c47691130f56023c543890902ce525c1f289af12de5414497408f811e4ae45384909a1fa289a047c72f011e270a3b2c71118d5023e2d28765141e4d940b3892f011e26ba463c9fb000e015c02885bb1202127c27886990d02530c037806d00e201cc48489171296297446388f111da4a1c45087ab1252299c330876b0782295c2ff85df123e5adc0e782d328f22492494c8c711e24a1c52c904b085e287c2909804922f015c02880070b76127c4e38937099210bc26789fb09e21a044808909122e484c478928711da1eac4949365129a05c4b3b893514f21994a73494d80ae014400385bb093e271c4d1893780a2015c4fd80070b76127c2788681122e484c47888a1126e27f427c86630d4e17fc512493780a2015c4e389fb000e16ec24f94c309e21a044808909122e484c478928711da1eac494911302ce26541fa89f321fa525c1e083ad22460c0c49b4929a5de26dc330872d099210bca73936502ce24a404789ac922f015c02880070b76127c278869913b924264fd800700ae01442dd849f09e21a64a6189c70e1e1b6436f8909129e245c541877d0782516c0b38bec922f1c5c535490993f6001c02b80510b76127ca6189c71212252c48b8a670e22298a48bc6df0db21c3c3be83c128b6059c4d4490980ae01444fd80070b76240424f94c3138e242436c91f111e61eb436f8917129a250c0b398531331253627c85a51355245e36c91f111da444c387894d12ae059ca4b9363127624dcbcd8916929b1b6436f870f129a1df40b383c128b626524a6c6df0db2059cc2989b092131b6402b805113f647c447888a10e1e001c2dd8901093e13c434094c312124d944a68957126a199416a86a90bfe29e24a6c71702ce1b7c36c894d30a626b2484c05700a2001c2dd849f138e133c0fac1712c25001e48080070b52272a003c9d3000e07d4484859f13f9242600381f513f625ec484848f121626724bdc05100ae271c4ec89cf233907d64e9800713f6014402b89c703ea261c4bd89d980de01b4028805303821e8c4eacf9b1dae05e47fa49878b3e168450b897b87ba43f20fac05100ae271c0fa8909091e2654485d3dd243524264cc82ddaec64f749d3897a83eb167c2d08a17133243f41e08884800f275424a82dd00ae014427886990c961a044e384c9085e530c90585a913f6001c484890d1216243c95f94f4800f150400381f512aa253446bd7a7257a53d20fac07300e2188c9ec88f1250e07d453594f5150107d69ec88ed222646dc47888a111524a1c028872d130e291c53a88d703e9261e32f85ff235a1aa41508ed483eb180ca7a97ab21f226b44c3941d0f3d001e03980710c46015c02a805100a6254c6318a7118d60ff430090e11daa43b48228f992872119406981f903ea04e400349d580ae014424a89c713471324013807308850b764e9805700a2125427886992986482c2d489fb13aa268c16e872d00de01b4038807313be16845268949248a276452849df92ae29e45438a8b13b30ff444749d580a2015c4e3807300a601bc4ea920b0f4d273e037805700a601cc4e749d58eea273e37786f50e3a5eda4e3c6410c8e13c24e1d34d14e126ee07c8135294926d637786f50ad926ae02880531f223b2c0bc85c8934f05140a1874e9347241c2d089109337075c55f4991a0424b0411e850b0cea1a4c24a9747099203ac2178005233e5d5c179498b89de13a432d47e1853e086c3f0433d801a0cf24c2d58f0381260e56a8ad10ae22b622b4c14b2bb20d64094812f0ad253724c0c01b22f247924bdc3f50dc6) (ReplayFast.packedGroup 6 0xdbe1a18195082d04664168f0903160b4c5cf831b06de0464796482d83160444351830706f24dd439e83e30f423d2208cc34902720c6c1c6882d0ffa1f746e781190f263d2208cc3490272105c20a81770532046400a98cc86df0dbc0b78f2683f73c3c3e887fd069a0a7c0fd801102da399c13380d71ae10dbe09c8349229a20b43fe829f319a00440b6969b1c61062e6e7818b1e3a3b946d8818b1dca35246a386a306de36ac3d38f489b6305247848d491a8e0b4c35c8e8305421e44796818d025e04a46e184168f230fa41a282c71669062e0c58dcf05a61e447ba902d1b620a7c1f486b9058e2cec1f68183300d1e460c583431b9e0c6c351813f021e1f644238db31b8e37147c2818708263e74169831b0f221ea43b096ff11aa0f8c87e8f7d0c920f441658267288a38ea6e2cdb702921d6c6f08dc49b8f1d6c1a198bd068a3d840a48dc5830604bc0948dc38e760c349f64db38686373c3518dc3068a36cc6dacdb5082d370e3d3904883170b4c5cf8dcf0636062c6d18db09b6f05240c685b5025d36d60c687a71f3936ce3d390c89b6300346e58dcd211a3dd40a4818d06de369620b812f02521ceca6e436f831a00344b4836f1aa9062e1698b9f06360fa46d18f75205a0a7c6d2818b1b571cf41838374831705246e586a3166a0b1c0c58da12145369635187a72145368e09f94d1021d36860068129025e0c342928a270f4d367e77a85431ead2dae5b587c09b3b16242a08d9391763646a0c8f0e866b11ec19a4d8f829a16226c6c03f2641361e3ad87590f4536163ad875d0b7535ee13e96e2973f2e7c6bd8229043640b26bdcb9f203e087c8284b9f843a08ac1139022942340bc10d905286f70dec05945618ac228425b5c22b2e392cde23c85f496632dac5cf83f316612a261878a88954b15c49c84a95966e2a941fc8a94966f0ff41fd8b369af31cfc2b64d77a24e24226bac60b2b2135ce27c8b029ae35cac0514d6f827e1eda6b6cd6d1ade39d42568e6c9adf12bc25890d49adb434473884b321dd293673984af21a50076235801c80f701ec7278a4c99e741cc80b909919e642c26b5c59f278135a621d803487570f1c122866f306a0eaa6b2d1db22524dec880490b8b3e123c4854d5f801a174c3a095089abb053c078897291fb1c2447e499f848a267a420c68510812ca63379846908309141e3884083bb014459441db89a61f5c3e187f903ba076c030959c9ab7025c04e82cc9ab300eca3f4a63a772543a000c04b20c202f400087b0856f071415b8055090645ac13f8a632c21355e07f96b49aab5374aa04d538d4252aa18cc02b06313546238857a9a9f03940444d4d9a9a38bc06b8f109a9b036406f8e2c9a87014c02a8372863300a418c4d419126171a69fd1d917d934ee88a98369a7301541198088839307240f64d35848a5f0a527ca4f1a6934de115814323fa0e5269ad00d04ca39a2699c685178d27be76789ef1ce134c63248641317d34b616084d90cb5349e247859f0b291d8e31686dd0ec6165a692c719078a5f2a691c3f52355348618581e89a3f2ff435296e69a3b45ac19e4d1b848e0fcc1d74d198d42449246ec5c911ba1dba29ac70d0a6a10bc0024d178bfe4f9a68ac71310ae22442ef874d039e0dfc19c4d1387061cac3a74d118cc613e4357439f8cca1d54121868705aa1aac45a91b72fba0e7a686c08526d9341e11c823f0679030e28882ed0186340e4e386d299ff1c5c9744cfb8cda5434978497192e25e9267cd719150133de181892c9927082c6494ad995b233d40ac8a5e99eb5f7c29c4ad995b25cb40444cf384c60c7c57d4cf18e861d048b34cef847608dc1464ced8ce61a443ce86cc8fc31f84afe4ccb81f256ea522c03901ae47fa484c7250f010d2e1e2890880bf2d14305865f0e260d2c5a78a4516a21c94210805f23e215c459788f111de2cfc5a0800d250e224428f97e2948b16d42d78b410bd22d0a1a5cb450d4633b45a18a450f4e0d2c2b88cca99db16a42d78b4116a215c4210434b8d462d1467687a90c16197c38985b516821ca41a58bfd12ae2cf446888c9085e19e424a88a110de1324a1e84f30a12112435393310d062d22676c60b0cbe29145a785e9199529165228b3d2abe2cfa522cb470e26182c5a2834b168229142da8b50999716d45a04cc381ba1d3c3a589a7247d32f631a86312f25163e2c78b3507de2cea656c5b50b7204aa655cc8b0f0a1e1c44593fe994b0c1c19c4c99832a46820d9c0cd036627ba649c6992c6e1164063840b05a2095c1298313006a048ca024c8b91e650248e48c650f0e1a343c2872f113e2d345de91d918712d7e6648b5f23b22f7a644c22d2e2131de16a84fc97b7446cb1e4bd9812602ca102c2050c365d725ebc2d52d950d4e3aa8352979b2f347ef85bd1fb92f362df85c321b52f1e2479322978b1a24a994b9d846e0e6a592cb2529852d9601981c7097e11025aecbe1078a2dc2596d5b1064a1fe43eb84d28037006c5ec4b29803648ea57ec01b24a92b7e00d989495b3006cb2542bf80360afa56bc01b22312b4600d93be8627006c1894a8980365c92542c01b2cd929fe00d924894f7006ca274a77803648e22b5c01b0ad529d600d94ea94e7006c9a4452b803614aa538c01b24211e3600d878c94df006c96a4a6d80364b42534c01b2361))) (q (ReplayFast.packedGroup 6 0xd5216dc11b0fd204fc18d810f0fb220d408c822905b606049f5967885b7046c40c83df0fd204fc18d810f0fb220d408c8229270252a4385833d22d602540c0d8030729046e3f4818102321a8c08d913d05b61e440ba42db8d4a44f409f831b021e1f4c01d86a30f2208a400693750e160b6c29e8cf5009e11a43d980cb1061065e9c0870b0f520f8c9ba411b8fd204fc18d810f0fa221640c081190d460f341f185130236035c3d48e4682370c6c09f810f0fb220d42f5831b045232bc723813f021e1f6441a87d71b460e5434b83430c2a3d6408d80ff24ca065c75045eb84521a8c3d48ff10e920e52289c3cd07be0f8c0068a4723f214dc29e84850e061c2c37e85230a3e0cf42f5916b0f4a3ec42898fdb2bf23f8a5b3c0ff02591fa63f4816f16cd34de1f18cae96cf1fa408c86a5001a1a8c9ba870b270233d440c8f3b1e423cfc4198e2f04ce237e35187a90f4e528cb7f88d50b562c0c585859f197120ce9ba870b001a33d429e80e910631ea4416d6ff10572354b1a4819a6ea1c2cb2193808fd31a8c0c081191dee1a9477783cd0f230f8c3d445eb81da1454055869d06f6071c52f807103d1137e186800d0a7a291c260809f14e10f369ba870b0e4d0b6e0fd8fdc83030c6c08c822901b606040cc83e302861a8c0b882db0076043c6d186970fb21f4c1a188350fda0e540d8861502ee1ea43d987911c7a3e6c4f885a529950b6e0c0811907c61a9435182db00921ea440c42db830205c418d811901b60f8c0a186a50d4617ac0d8817709be0f340bc817b0fd20b6c40ccf3f09c63a123f4cf2b09c639fa1e6cee705b60f3226fc17107c608a418d879101fe0d0c1c688330f52137c23a84691e6e53547a143cd9dc23b7c0be84e31cf106060a180db023208a418d8181079a1a5e08785430fb21854a4545eb828608a435187ef0fe220c41ca86150f52137e5228e32879b1a8c35283cd26ea0c1c38581ab1b9e1c9c79f81a110310f369ba80db0452012c183870b028606ac0fd87271e663cac234817b068e25e49004355a5be0e520c0d375060e1c2c37f82ff139e050c06d811904521a946e7831b0bd600ec0878da30fae1f643e988350fda0e540d886030e5618540bb8b6723fe01241e684df07d20d5441587e90301137e024899313b6075c1f686970bea3a3426f8f808bd7046435293750e1606ac35185eb1dc21c9e006817523f214f22f5d3750e1658649c041998286274469b89cd0c2a49aa08cc6a3033204641f187a921450466393819907be0f8c08c8dcf06361a8c2f587a91fed17ae09c82270d46036c2f5834311be368c0b88f451a9238c22f5c0db0272089c35185eb1e1e03e42a187d32c661fb40bc81bb09f61ea476c84e321e117ae0b881390d463d147188d49105a17aa6a4c0db0b823d2479e87a509c61e4c7418f2d011a05e415298b8905b04e41138be9176a1fcc18283470fde4ef479683c10d4605c4718882d2a064b6478086610e2209949998b00905b0a641618e83036705e40d94727844e06641f1811906361a8c393813f1b46043c1a187d30fda1ea47fb86a307c61ea400680db036205dc7ce85612bae14e23c8d5d723a6147c9c0472783320f8c35187a91e910dbe07685148333046418d9375139e1c2c18381991f8a3c7406d813d021e1f4c3f681bb036205dc1e68f7502f23aec27190970b82427a0ccd37502320dbc39381988bd704e411385eb1b463c3c1a487d31f5e1fb43f947278d4604e4113870b001a0c6c0ba853d03f647e4393803b1b463c3c1a487d71f5e40f4492903e8e4f3bd479e8f450b8217ae1138f091dea0d24c494199823206640ba4455834205ac2098097013a0b2a0ccc31b044e0464351836f033204fc08787d700764dd4385800d270214f40fd96191eae3e2c49291f91f2507ee02b81fa83334dd4183870b139e3b940cc83cda4ca4e020cccf0905a606640cb8f2d053e1e421b7c11926ea0c1c37f833700aa460489985f503f705d4385800d012214f42118a7a823304640fd816f1e3a01549ba833721061bfc3858307230208b4899818b079a17d47ba8e6704ce035c6b8808b08b229ea0fdc1fb060e05bc9ba41fb82de07ea16dc7930f4907ee0fd811900aa4dd44e783370dfe1c2c18591812266540c2fa836f2a060a6402a870b045a0f3416184551e1e1f5c40b91810dfe44cc2fa8227045a1c2c9c08151057e032c16d825f22d511561138f271c623a0c13398a086df0b4c1b743cd801a33d41e6436f801a356c29e8423006907ee08c81fb060e0cf49ba81c5045a32120fdc1191b9e07ec1b783e30d461ea46da8db71f390dbe0068dcf06de04fc18d810f0fae205c01d822700aa4dd419b818b0e1608b4a818f7d05320b0c749804901a247fc23094631c760f362f5938086df351c6a48ee5029206346d241fb844e04640fd813f0636043c3ec8847106a368c1ca816f06361a8c19b818b22663df41b792290f5223548b5436f8d46075c1e687610f423e720fdcee502de062e0a48055139e0cdc094812d045a44cca8181bf2a3611540444119831604640fd8dcd1b960444006830712d20de437e8cf529464e020fdc18b023240b478e82d3173e07ec84681872146373c40c41fb83f605bc84141198316046407c82d3173e373c18d94d3068e0d2481c836f0f2641221e8c72707a1) (q (ReplayFast.packedGroup 6 0x108c99785fa8c0b04f4419409b84ae026c165453f80121a8c27bd3810a6e1c2c24183d19a0e189a094c6a30f22002409486a307a103460688e9a87a352540edd3810a6e1c2caf3833e83170c3438580ab14e104a6351879100121a8c08dd375066e1c2c07bc00d0023579c29e40098012046c0a781db001a05bc0b68a47002203dc35282291e7e39c470290b101ae099c0868f950a8635c423084690c1a023486e94731d9e015c80b80e3046e0222086d653030603fc09440f7801a291c18d8e771e92035c87890f9217238742588267014e1f043ea84d3021a3e7407b9653030604a64b481288023046c0b6816f0012053c0ed86a301160044352818b0f521e9cb7f88d507a2032c06880d7226a061471243d184521a941e88b0d0c1a182c2ff854316362cac71c8f9109665ccc0d48f8887a308a43528a4f07a245ac2a196f30c2a181463243d19c72099c7bc418b80221a94351811b02da05bc0ed8f211e7638bc13387a90f4e5bfc46a8b0d0c1617fc58d8b2b09665ccc0d48f3080231a8c08d8009029e022c0b6816f03b60f4400887a92dfe23540c580df0872150c16b8d73161510e627b84fb181d062e7be8f991c7612c41338b028117062c3ac87a880230f440b6816f029e003418d8e011cde42bc876818b01ae099c7c98f0f1ae21f5c0458011011a1f0c3fc853f1d9a029c80a805101c612cc11b8089219e118467a84390a86149446f821b207d0f460b6816f05a60c6c6a68e311e8a3c9c79e82670962029c3e2884707a1062e0068a472ca6060c4b48da08237076c3e4913f01b6062c18d811b122a1a9479f813d0fea043c86e87d32c321fb47ca986502f213b47674915a1e2170487c411ba27e2454352811b1e7d245689f811b1e911f263e485f8905b08dc19f47c9801a291c048818b00121a8c3d48d872dfe235405982cf12d25b5a1e6c267014d062e0ed831b079a44fc0c58a451e910f361e685f99a6e05d20c5c6a51e7e43ac0c590ee879b05c404893810a46149428683cd0d4a4e0428f94a90a6e58242fc81db00120c6c8c789c1105a1f243fa8f511f5a24547f247f5807608a406d813d26d11f265e690d8879b076c1e693810a3e52a429b960900120c6c8c787f50f92291608d8a450b82170c8794a45a1da16fc87447c99e7a3d142e087c8825b052c096482d823620b24e0cf051e723b8479989158a8a179461a482d9ea23f748b78fe501f21514aed47e1833e5a623e4cf3d1dca3d047848f3508e2086c2a289c114ad1e86381800d148e01bc03e8a5f105a1e843c78b648a1b015446f43cd81b6037c7f4412d86c204b20edc3cd02de076a196c10f09a605047cb4265894e11020edc009079a0cc41f182d306361a8c3d482651dee2d9c48a8cdf04523d647d38e4730c6012c09a80d703b618346ac426589c6099418d813d021e1f5c01d891501b61a8c1e683e30f520cb4114805b23fe18543068c5c865b04f408787d30fda036c522426596ce245406d86a300120f341f1850d02a612143d4832d06620f54006826501ce077452d83970b12291c28f8a2724a23cbc7738f0b026e1f82132c0db1dce3c0c7428e3302f2023413287c896cf1a8c004850d02a6121400691f913192456b0c850d922a14349c085370a4655a2493c0491d1d245649386a300120f346cf8b6729d20cc41ea83e3001a0c6c28a8539148e52a429b84c10f52369448a8833021e1f5c66f8ff11eb23e9c72380d72bb9337e72280d719bd245635187030f52149418d80db027a043c3e987ed122a025c680816a922b0c6c09e810f0fae036c01d8db109b624526d8c31b027a043c3e887dd001a138426d96e902ee3e7445d90f70a8a43926d2c6a30a2a129c77b84e31c663b9c6948e8496cf249c0a5800d008a14e41cb851f16cd367e8fc85369a93034406b8e1e823b03e408e4d0182ee06c266fcfa51eae391411082652912150a590c13d2e16043a52bc04b14ad29160d889d19f3a05e476c49158452016c1aa91ff08ea437a46fca7b006a071419f4833828204d47a947e182f61f8205ed89f017920c609b81451dc51fd68aa8fef1fc2119c6cf47f3ad3e02a452f43cd80120f343f4c0f1031244d234bcf491b3a3e722f5c9dd0c0627aa289d61d12290f3600486a302ea03b41ca848502a61c9c28a870b01620cfca2a8237004a02221cac175270214dc29187f48303175c38481e9067904661328b0c8013002408c86a50d46060484c87910302002408c86a520fe1a8c84c839510663994133800d26ea1c2c67a819711be42521cac1190d4a00240c08f1900764264114831b0d463f04970813d021e1f5c1aa90910f2207ec9ba4355809e34020c0c18102de206216dcb0b05aa2d120c0c009063606047e38f1f2142062c84e8f1f06363f1c09e810f0fa61fb406d81b12c32138cbe28f76831716fc08d41818d4634dc1e6411b827a043c8bb87f2814b04f466f400986aa0b6c08d87e9027e0c6c08787d9106a1f5c3e1811904521a943518da3072a0d0c30a818b03021ea48778e7101ae291400489d113e21694052418186361a8c46a83e321fa4dd419b864103021bfc99c418b82a204fc18d810f0fb220d4006817301d24dd40e0870b02ee14f467a8d9d105a1ea47ca818b16424104ada90c086ab0b6c3f4813f0636043c3ec8835023208a435286a3032e) (ReplayFast.packedGroup 6 0x3d408d81b30d4617e4bb2879107a23c5c209c4130f821f547878f6a87a3046c0a881c1010217e40068a471b0e1e8421285f907a1211e239822b0a851e86b3089690b111e460a8800d148e398467e810d03ba087c1128e5122d63922357cf0f021e05047b4469b8f52398a2fcc5f9023519fe11a823b066d17e6041807f2c7d10960b7811a83bb077471644139d6641cc72b907a83bb38847308e5b1c6e034c42341b382da046e0d984e30235062e0c580d501ba396a0c5ce3f01b23ed208dc6a301ea07740c5817507c606cc04b81f70236586400487910f4107de038800d148e0bd40fb87050e160c345388a7b0a7a109433f82bc8367046cb0c818b03ba00240d985f9082601fc04386a30a2a129c7598e631f7634a47b5441383ba06cc35182f503ee1c1403f8071010e1454350841289bf1abc74b80cd1c7d104e38584de8367062c0ba81dd023603d4004898903650e561ca88df10b906ce0418087001a291c18d86a30d3616240d9831b109e25842094989831617e246fc0d901a6387a42ece43019a3a6a1cac0d501ba033c712418b83ba05c403f807103b2062c53641dd823603d400486a303ba05d41ca85f909c65864b5e87a19e2e0c6c8398fbb1ed603743d084d2872b07740ba811b01ea002442e839511be0034523831b0d461a6c17e808101960b3c0d98413109f3fac7238f591fea3a84269940d1cad104e01d82f50532187c02d831b027a043c3eb84130e4e274423991ff109e08ac8e096f50662366c4b44413827a043c3e887c7164236744f785c11f3506ce20981b291bf586408d439590ba077408d86a32d860024b0c88df1f76002418d813d021e1f443e38eb31cc60e547b548df80123c5a42ec1dd0bf1211e23985429083012401d8e351eae3d547a68e57027e2daa419ce5708e6012c09c822b24d91e863eb813d20e641f47318f6b08e6012ca60884f0456401419890528e4f3b3c0bc8f9483671a8c17a82991d0a3bdc7198ee7026e06ca27bc143026e3b720eec11b00120c6c35192a7106613dca2284a71082054c0ee87f508c241cc7dd8f1720f604f408785c10f4113de0b8811b1082054c351800910664a9c18d882d0e4e03b4242870b09ee0222420c17107a120ce3c8800d148e0f44b3087a91b0e5bfc4b482cf14d920b6b0c869a8feb014407080888f93033c7674703a18e170486044139dee3d1c2e08f3e882350cca188eaa87a30cdc6909374872b05e4b1e432d865a41bc83a432d8b8616fc838412d95520fbc561411ba7021c2c07a800906361a8c09681d907c607dc3d48fbb20ee3c5c83d907d027a16fc0878c530fae4b6c30587f9066208c408d900483ef08d411d833c83b320b49ba412da702147c29280f500120c6c0fb832d072a0f447dd90771e2e41ec83e813d0b7e043c62987d725b6182c3fc8331074640141a181d9204a04b41ad8f6b20ca05ecb8643d183ee03d4196839507aa4e0428f870b0e0652a429b94e9001a291c35182f52d860bf4072806d082216ec0d0815914be094c1e8967488231a7c208879b2dd20accb0489c687a3071410383a306790e569c0870b0a6e104c0ba432d83ee4e0429294e901ea002418d86a3065a05d41ea861f1f7641dc78b907b1cc616fc06a83951642025ca3d4395826641dc78b907d07a211d4087814b0fb64b6cac1432d82e201f49c0870b01ea002418d86a3072a4dd419f8a6d029658a42538fbb20ee3c5c83e907308ea170c19687a18faa5332008c47f00211cde087885d0fad1abe06a80cf1c4107de3518d3703ed1ab655f860b157107de9c0870b0a6e05d40fb841389ee104c040843d14d913de01294548827148c04480af088107de0ba809127021c2c19f8537010a1e820edc7371359046e0ec902481eb1a8c07a83df03b6525408d40f583ee147c35180f52cd2104a20ac6af0c521ab20fbc6a303ee03d635180f50e16341c19e95e727d214da07ac6a301ea0bd427b8083001a33d49c085890d46046c1f1853d2bce0cf41838dcf001216d420a469b9f7641ec1e8860d8b8241ca20ac6a30f521054832858f2d5513de351800d19ea189a1e8ceb31f763c5c7b580cf02f22c8207ac6a309ee122407a870b07a103d635184f709125a44351800d0a7a579c19b816f0d46003429e95e7067a0cdc30684f709121a6c0418233047a1a8437f870507c60034523809b01ea19fa34dd3e909ed14fe28988710b423032289cc0f0b4630fa1f5ce471dee35c47ac401181da144a004c00900220fac28f96690a7d104e29b84832d210fae00480110d4607dea4a93808253262428a401180221c2c00486a31a0e4fa429f40f7a5721c5ca1b401181ee1a8c09483eb07be00441e080091b9e003418d853d2bce0cf437f830703ee16e4209445585aa2d320fbc6a325b261f420a858f1066423c7978711044e599c6d140f5861a1f2434d802104ae025c26f82cb01ea34e2008c7f5001214fc24482d30d460044183830d1b9e003429e860d03ee453c313823302ca11520fbc30b012e356c0fb82c68023002400686a300220cf2419d6ab18e22c4c5f8884117791fd6004800d0d4614f40ac860c8d371a6c538460dabce183419e47c983161a6e03886150c41183630e869b0c19104e209977a8f8b250416a891c8c2b1a6cb8c40f78d46002407b83368c1b1bfc241971914f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d42c047378e6e43b2141c283255d2d9e04394b2959b08f407a4acb959a182c56549cd82a627325b2cab9155e2acc55a8cff15812136ab7884c96571254b534b21828645f258dc275050a196a57bc647272513de320978681831c5445f80c083bb13dc0ee4af3a816527c2c44af18cfa133a572cae516252bbe32f87132a4e54ba576c05f168d2ba61fa928095cb2bfc0eb8b0088ab11545894ae3ac3e58740b54ae187922c0a56eca6509e12b6693883c316292b265648c5309f22e3a564cac9172213e45d14ac995922e3452b970e959313e46298ba125d62e6a0fac5b503ea05442dc9382953f167c6244a5797222e1c2d08b88949f100ca0a4a47975a13e45da4a4596c60f2457f4a09851236ba3e4c6472e2d14c629887c9088127be330865f18bd2736ac68588938300d452f842c8e6f11bc23490ca8bf317e47748eeb063e3bb2191c9c10e6e3c84191900c93831cdc190831f1df920ae33095351055131e67384c719c9210660c84f918a920ae38c98288e6f401c78c832520fd0996015882a83d707aca4187368317062c42041f584ca07d40ba4927809e249a0eec1dd1db604e477549ad8912189ca3e8083125d09963c586a30f521dcc1ee871d0b5e1d6c42e82648cff19fcad98c5c928b187c4a24583885e0014b089334884b10942c147c789661f1a4c4c4eb0339062e06d818a9083062c06f80d71c8503de420865f12ae03dc57b4961805a5baa4a2c2cf2432162249ecb41167a24845a6482d905a2bbc3018aec925f11ec97248df892a13c2435c465128921064208ae68c1f183c111822b203121763798a4690a7214c8438f81069240d2429c8531ede0d147ae4853868e0d34814484f868e0d348154847868e0d347d4484195e22bbc5718aed0b425c3a40ccac910322b82419c5b92b5920b63058af28fff1bdc3ff482b805e05aa40cc5a315d1200e2cf85a515c91f262ea92a883eb07d435187a90e3a23540b8853d2cee1f2233fc60b2b1106e606d80dd209a400430b81b884ef0a2413b81df0cfd1f26b0a8a6c83eb1f2429986a303ea1ea2208c0db08211fd61a28f4a81a3034420847f398a62b743948c5312ae2b9a3e4c7c90b6a0b3a3e4c6a309021f2227bc13d09ed047e09b811f03611f2641587a881a3037c06847c790a61f1c3e447e9811a05e48ba98b90fda0b54ab547c9807e1ed43e084b32c2e004c99045138a2631523e3c7c129911e861da83e68f23027c01a47378bae1c32357c9cd24d50c6618c816a8d3710341b9467f94ca196a30bc31f24e22e0a307d009044a427a304c055045e02222fcc80306420c8c7d045838b063bcc49e8e7b1db638a477588331de9160e06980dd1cf510962798395084a3c3c3eb87c30b06211c7e18e411cae3a622c1cff31d3e395c722442589e60e544208e8688273ad40bd8e8a87d73eec75981791ed50f465048ec51fae05e47c3439381b2033476742658d3a16e4b74419d812e06740b541fb854e160a0fbc0dd0f91077609f813d026a3d320d9c6170c1e181c67141999ce2182476740a3ab7a028c0468ec6832f3a84723808d07d503d60288d4e81175874059406189ce5cca004c08b07be018400487e910310026030808b07be1a8c00493810a6e03d4385852303b20cfc9ba814f03c60f7c00681972e121104039808115b207020cbc1e307be00348d08271030e2b644978073164e1102004c06102a200240cb81991e2e06cc73181dd0382038cb0c841283bb00240cb81990366398c78b8061030a060c20941b382da01820ccc06102a206248d0419781162354657406181160f7c3518175016202b407a95ed00c103d605480b107be4e0429b85230a4a143422080730fe501860cb805101160f7c0ba80a9015a02c4004800d06361a8cbf780f50366078c13e8a5f1e2e14f467a803b03521fd40998153021e06643eb80611f7641cc492906c81eb022c1ef80f500120c6c0f281d90cfe07ec7dd9073200a41b478b907d027a037439b419781160f7c0ba80ad0162002418d86a32fde065c0d9827d1059066607a800906363eec839907b20fa414c2e0822b033106ce006833f066e1c2c0a9811b8a7a33d408d4197863619fc416411ba8de0222045c08b09c6046c04580f5001206cc0ee819701c641cc83d90770b7a314c1c992da832f077408d808b01c61a8c1c9819683bb046cb2b808a8367046c04580e30d460bd417e867f07c603140fb410d821a43c423490dc821b11cc23290e4811706cc08d86a30bf25d94045810d14fe11fc2428536821b002408682650a6e11fc078800906361a8c28a84a703ba3acc78b8a9f281a1aba132c53708fe03c400486a30a2a398c0eed6ff032e1e942dc9134821b03c43518151090a14540e084a72dfe05dc34d96470f523aca045c6a3023617e4bb281b301ea002418d842501164e04385851f26ea594c08681dd0f223c4c7888f151cfa11c42de84b110d6395a0eec0090f22053c9c0851f2ca603d418d86af0fa21f6c3e3888104ca07740e081772c7909967568eab1d623abc7448471028216f42a186171aa10776040831b00121abc3eb87c32702148c29b8265153d04367168e611cbe396c72e81dd0d5e11cc2de81410c2e49ba045c11b02a21a8c2fc9765001a291c00483d1011636fc08643d1823606241e84791819a036475543d18012) (ReplayFast.packedGroup 6 0xed48644ad38c3a4fa411991c6959f431c7cd817f1dad2b2e7a388bb1f35298e1898376949f2b7c63c4a258e12289200ec0d90039040e385810285bf036416f42b382922e6a117c22f056526062d08d2281871a5406149638cca2f5a024c04912c5047609a811c90631cf4527478d827a20c211cc23914c5115e24e84568777350c4c0438f87761e32155c2ab071d29c63858a7088a71c642294a858cfa2a12564cfb11ec605e475249d187ea2742548ca9115a907ee0fd906495232b4c2d08ada9443154c4e340bf817e02d41f88bf493a334ec1d649ad9a962f746b3498996ae2d6c2d08b5481773cfc84c9017017661924aec6a30b6a1e9a4a2ce751e8e3b5c7cd8bdb117524be8328f6b068e414a48ac9bb20d522ae35181f50f4d21363af93c28f9319f43e484d0906722ec40ac7dd0fd66192267d0d7099e41aa1a2c347068a3d7a3f9cd9b1dad125e24084972e611fa6a7e85de85cf015c01a8a5f084614f2172c2e705ca02223d0c15b0f33059c2dd46a59e4a3c6c18f8efe8c2f30442ff8c128b0700ec8bf44df8cbe199458644c581ce4c321cac1370fd109d61ca907b04ea3fd2254c489230d11ee6968098884b19848a99828872b352426f42759a9e3e6a0dccd6d21323cfc86e90d1027e529207bc7270951037eb5f8fce80c32dac06f80610b022d9c07b955f1066230c0cf84ed0b5e138cb0c875b0d4621744d6816d29b64a9cb9981710012340445592c703de5ddc132839503722b9c5cf8d37155503de06f80610b022dac27685af09c61a8c0b891d7001226b4b9980f680c3018435189ac80c316e406f8b6b0eb61a8c2c08b6710ba0184aaf849504ea121426d91f9098a1624b99869d0b5e1f9432d815301621e6c6e883bd02e200340f7867f214642e430b901c84eb09d43cc85b900c212545b58b67059e037cb0c86a302e213c423d892f2946054c05882fd050a2b140f78d010d4a33cc2e08ab684eb16040308b6b0b7258642b792291b4a10bc24094a307a220b43f990f91fee170487840618b5e037c167816d16d616040b891d719c61a8c51085b92c321d6c21280612e665bcc13a8de4884b1a8c51080df0b0200245b5817123ae03de2b789cd01ed065e0d4961109e103de33f8ac881bf1a8c4d6819709c6037c2658481294605d421780050eb6160429985af01ee1e5c1da898881ef2dac0cb819f0b5e037c2718b2709961204a518175078213b4b99842f2c321e6c3918b6b0b02557c002875b0ade1a8c57980f71a0219fc573817b2191065e35189ad01be16e4b0c8b6b0eb615bc0cb967909b616040ba97332abe2174004869d0b5e10943cb83b50b062cac1f34583898214ccb7444258782557c3cd87230fca10bc1e880f7905a03da0cbc0df084a05d45b58581092a557c0048af10f42160406f84cb090216240a9843b16d61094b0c9229301a0f440cb4425a946120426543958422230c10741b393a23fda0cbc395032e572c0d98dd51a9a17042124197a1923e747a4895d2145037e2c186a3144258645b5875b0b020b3c00485b901be23548c6871d2c82251442e89ad032e0fa43cb84eb0b5e06744e381a91a021a946b68a91159624520cbcde10b5e258206fc8150f321e5c2dc858100122d9c16785830d462884b0c8b6b0eb627342d78197012e6294276819d01920b0c56781050bf6523ca5a8d6d0cfe037a0cbc6a3135a58642c08dd30d4628841ca8b6b0b0600240ba83e704be065c42685af102a1e642dc875b1b86018414186a516c9370e42685af0f321e5c2c0961916d61d6c6e185330cfe35b473b8ed913a2591a40acb6b0b7216042c1869d0b5e1e6c4b086ef1029379656286a51005378638e87750c821e6c40ac6fd102a1f926efcf6b02f641926eece471fea12c47f54dd59cea3fd47cd8f47021a53022c1c6a31ba62dac34e85810eb605d41ee83b507720f64bbd86ef0dfa1f9467a85829ba70b3cb2046a59a0227441f586a50e4d37461b784c5295a0ef4b744dcd819e03547134ad9a4e22b645c14dc78b365b026e2c10500120c6254fca9f1831370e4b096e9301a271a393c7271fd536de66f8ac49b6b109c29744cf8d4a434224bc4cb0cf2133c24b84429b6730ac6d8c5a1183d36be24a94c299fb1a8c67e4411882241f2579caf329b625126a4c0db1a913696b6887e50f35037e5cf90a320fa43c487290d71f3a04e406f89349b473e747b586a51f29104681285e520d9034620880d09b430d341a4908e9b3f3e1c7b183451eed2b2687890b91e92428c1908ac89b3b2c2c1e48b789b37591c73a4d879ae6285c2cf8a529ae7281453385a3148535c628c89a89ab3398c73b86a51ce13546039806f0b112b9e33f8f9c9557354478b4a9d89d26152548cc5315ce2a4454e8d75155535467a486a51e7d353e09b8e750fd23b5a562d0ef20f61a9487c44a9a1de2b6c2548ac49093212483e4acf8d46174cc3688129033337c87748039032200c56785a1158d35367ca8f3f1a6f04342a14d21955e13e455b453f8a7e2102680d13f1f7533ee2d08cfa99ff3d540bf8e9c99fb0b6c96c85a130c1339601d926a99c7024405945f18c86194c26442858676348419b427584ea0a142f84cdf981230842d28c2a979b0cec19b870914112e8e0f1803485670acc17d4b9b831e4682493c04b124d2e4624096c896d7)) (q (ReplayFast.packedGroup 6 0xc6c0da87ed0fa6043c794499998a630c461f8c5718aa616c2898be918aa0f1cb6c8b0a91571e8c3598dd90b761acc6298c31187e2fa462b8c55117a22ac5bc851906061c446498129189d1ace62a8be9078a2de234bc6b30d2d257633b91ce926b191c32786d285bf1a4c28582df258122f65da81d717d122ee6358bbb07062dfa455cb4516f2315cbca8be890d72a8c4cd8aa8909b5aac5f38bb3070e311a419cce1180a0e1c5e9482d800a12cc2568d049033329c2cf8c80902b001421780b10545204e1fa879090071e8c6d98e168f9f23c494387af964644323c8d5050eeb4454a0447638f52598a38fc30f0e3e0dda39bc15324191c7e0a9839d2b1e563452d87bc8d2f1afc32d437b81da0dea313cf8d1f3a17947b1461f953e16842d28c0c8c2f09944b080ff0f21182662285a118d917ee5f985a117cd14ce33785328a7f122424286d08a6709143d745318a6205ec0bc8ec28a633e0c0be8e908667334c1998cd4899f21ac39b44c98912121436a44a9800a11bc2318df6892f0fc445e44258e4a1c549f28383273d0ede5f781d717750e5630d93ea86df1d0cbad42e58e2a2e6216fd1a509e10ad69109058855f082401a42a585de0bc4044429faa0a2c22141cac1045f0fd45f941a78ede1d8c3b64191a426304a094c7530e5a4c4c909410d885e2c7a07bd213188503165f783f3169501963338b0c8033031432180650d4600649b082df1156463200cc0c50ca6190c00c8005085e13242da85d30d461e9470181292f4100662da83c100ca0314c3a95870d461214a5885a9003213cc002842f0ba61bcc16985b5252a069c3428e1b1b32572c263842506de1c442d08cce818b03143ac80650d460f741f183e505ea03dc38e920f021a0ae438f85a9018e155c2a783731b89043606280f711561c743ba822f144103de06280650d460f9416f40f59542362454c40c580ca1a8c2da87a50aaa154c07b857d0afe0024086805101ca13bc27480f50322182411a82a50562031417283e70ebe057c1db81cd291e2702086c0f70b52155c14f85b50d461e9403285b7087215041e88171021a200c4a240f780ca03dc2db829f0d4616d43d2855509de13a42a980e503220a9415a8557055e0f6414187051bc60df46e042af80ca1a8c16f42a58d46502ca4f82f5159a0a9414140f78b52154c2ab85b50d461e9403285b7087208bc2a08395298636bc07b429f80ca16dc21c822f0d4615042ab85530b6a16a43d284970572530c6d780f70afa15fc0048007053d03de5c88c791dae03dc7cd8ff521aa438c069817908d61f343e787e32af904a6ae584f90c2d043603281710872154c2aa85570afa08bc35182af025204342fa81b2853f0ed414f449785ea0f6420c443982a246821cac0650d46502ca4f858a85bf187c9b392190b150abe32786412eb109d633091f4845f1a8c03284852962125411782750b6a0b7c3d3929485030abc15d865a84eb187cbe3940a845f16dca7886a300ca121411785b50f4a155c07984f3078216a427183d104ea2a442bf8609238e0a0213ac2d30ade09d456041918e7e471caae8190850312a434b422f8aae1a8c03284852962129c657822f0106187c0a8940b2b2a0a04a6d8d671b06343c6948d2e845f1a8c032848501e608bc8e385570b6e53c4254839503661a5a1cac2b9250a1394afa916886df19848a9886085bf1c742c542a58cfe387214fc3e705ca106213ac6610ede238c47288a10f5a1aac2e2868515d508ce7ec829f054a3a920dcd3570edd02ee45d87cd0fc50196351895d0176174c032861d1025062ec488a4f1c2d019605d8005085e25742db86a3090a01940b982a328c10196c4880050ba61a8c6de8e171b025e84114800f00ca20b426381ad0b4a24d42a98df882532c9c313861d046617ea086c57f0afa4fac34b40bb8aae05bc1b78129072a043413a8171001251344ae818b01763e6c8778f4720f6428402580f9044e10e46b740bb8b6e2574a2680bb0d4606e42d4853e837351347ca9073213239c47f58f3f02f6089c07c8f0f298243042a987d7076a06e43fc83e72bce097c80b947729bd02ee0c586a3155e37746b695e71a4202ea13ac10d09120e541b7812912ba16dc35193672c36020c31288191a4205c466f8ff51f3609d40bd930d238e0b0c863410d82e204a41b78395092e002428f895d1b46012c6808ac50a82062c6ac8aab01f23c3c3e887d70fba1f0c42a85550aa604740868343301226641ce84cf0a6621341f3825f05be41cc1139098892f25746db439586de04a43518ad312ba0e5438e851f0afa0f8c1ee87590a82368c555853d1e1e1f443ee8555023a0d0c298439582e25cc46b68c0886df05bc3518ad3025225741b78da3072a00240b8851f094e062c2658d590a662aac78787d70f861554053884d04be0f9a1cac17112ba16dc6d18d010316132c2408aab072a05ec2d493eb088619fc56a8960872b1504419436f82e2557c24b84ca825325742db86a3090a53c4094836f2bda032c0738ad327d619fc7ce8ff720fa39dc1ca8ed882531a8c569895d0b6e04a42bf848527d62b2c34bc82d0d2d04a6094895d0b6e15042d493eb102a2b2e27181b38cfe06ca40aca911fea3d1c83d8acb01b62052094c48512ba16dc35183dd2abe19e49b385a902e22584221812895ab) (q (ReplayFast.packedGroup 6 0xcf2649c7110e9518563a08615192534161f78bb281830c0c060434f86020d3a439c8730d4d32761f98c9c9a03222c472940299ff1c6442d4cf78a464dc2679d6c706f9339e30593e68c770c0c38a87570c7514d637d853488f31a3c3a08619297211e47d94ce1a57248dc3b54cd58eba14846af4ccf84aa5f52660c69505d25ae216dc2db18a132febbe911515d532be70c8e1729b53276a0b91151a35326e5f48c5707e62d121b4c36923dd1dde38e87769903615cbfc4c078f1a18147784c05843a089c8124bdd9b9a03347504bdb8b3e307a5ebc47d2bd234e25e9cd0d29dd208641085849793041c6e34ba38cfe316c8fb8c6a973f326c65f45358de61c243838534973730ec5f283c516e92e461259144838f071cb704b8f89b21b0c35b91a4945703c489a49fd93fa28aa3bdc6730ef52dae285956896cb120c69c4b5ba16e5ab483d4b59860e0cea4fec5a513f92b1656290c285030a0420c445388a61e925abc6490ca21b422fcc31b0bf235ec13e802b2c4d2c6e0758b1b17b12d5654d8ac1078a2aa24d5c8ef112223c4943860b13561c2cbf14b538c1626aa298c53119fe5d12593cf471ece3e6a591c7112d15000e26097d68003418400087b10f96000ca1745a78b4e329a579cca905ed2bc687a8f9b0a8a438a382c6f90e0a0dda575c3f323212b6e33e8af723ba1344128824d1ad10cb61968fb915d63ed2566cacd15b52bae2de8fb6926324c4c1b4ae78102604256dcbbb180e2bd2566cbbb07de2b3256cc17b1f1d2a461058372949f2a4452785bd0b7e3f4256ac00d2a112b4e2b88956959b0fec5564acb86220de2562ced102fa3fb2550cb590ae22d4a54cc47f08f210b2032c66f00c9024e32d809317912a4652790bd0b823f4a527d0c3217e170c7ea4a218e224fba50ac6490595267e39294e30e992666389874c90072e3c3008b8c8027200c00988eb8de61c1c38487010df614d46104823902a31e2401c0130de6190c3be88230de61c1c38487010df614d4401482395be004a05ece171c1e16fc6c04013817a308400980bd133e288487e9677104619743398c31187e315c6268b0b181e314439787550a32173c247868511d654cc12188ed168a415c4cc8bb5142a2de2510cc2121fa59dc411865d0ce630c461f8be918ae31345858c0f18a2123c2e7824511d5267e05e8013050630823dcc5cf0eae0c0cb6a910c85071c74bfe40bd817a056c2dd8167017b004c14185b101790ea63ab8cf6817b02f45f38be517ea2f8c87e96770ce62f844cf8bee817b1d9c05e86790efa114c387800d185a30743dc872f183e146461185cf0eae2dcc59f830326265df205ecc2d183a480c387872f017a302460f859f25e2381c445916319160ea4859499f8b3e34ca4ccd381122f148c29b91b314d9226605e8c1c8f9b226454c4283850616ea2cecb7725e22dc2229c7a70ef50a0e14180130eb21e9c3bd86092cb61904324816506f605d2141c2830b750ece64e857119810a0e009867321fa30b400992030ce6003487e875905061cbc2ce86930cb62f8c1d983f515610ece120878511da444c1d9830316e50a0e5f28ab318722dd41fa872506061e44c298b072ee22d0205ec5711851004e0098167002616c414180bd18622fa462b8c5518a22adc39783f50d0a19844cf845316161f345bc42838026059c05e8013050616c43d28609133242dca2394e9122e30b24ccc999288e53a4455cc2b160a0f1c5f14283802616c405e87a500260a0c87a985f09b6138c27090e31522452468695eb13aa3e6c2a28ab2850702f43d282830b4a2664b6c8b5d19be002460a4283817a1e940098c6d0b620a0a304c8ab30bd0a0e61d8c752f4a23c4450860918ea0a0c4558a4f09b6138420c8417229243ec60c8c6719ce541a05ec01302ce02f24cdc25330550eae88987ab075502f6510899b017a31545f486b3078e2c2c3e6c7cd1841266e4cd8a211542315462b8be9156e0fd441c4aa198aa2fa435983c716161f34a218cde922f245c55084e313aa0c1c6ab833a9543245c20b8ae9218d2a668598fcd0b8642b2510ca9914421e8cc2f4a219442142c2888a6c9533004c0b387a3133222ac5108013288e53a42858cde913322642df85c12155288600981671336288400987a30eba127c965968d15312a7e126803495334c34548c4191dae3fd486380bf24fa2b0a510c0130eba510c4cd849f2d1a10643d18a4f017e2882527d0c50b7e3f5a510caaf0b4a2b024cdc5b1002522aec2e8ff10b7a3faa3d0c75d23d9004e3d080128bf72ddc1e48b08836b4bc44458c8a802706d400985fb187618263d1972318e117ee0da86090bf522667e585bd1f9118260da80130c111f369c0870b0a4a148c0ba833f01222e8a304c6090f462662304cc3b0c3e129c6d987a318e215c47f885bb0b8205dc875850b09c6182476980092c8e2b640588e72802706d4455801317ca2f9c5fa985b17e102f63d190b6802722ac0098c3d0f465c8c63940139156004c61787a32e46311a009c8ab13021e8c7fa90f5028a170c87784db09c6438c76b8467019e02f40d880130fd61fc444c88590f9a2f1422748ab915617ea4ccd0b50b7e3f3a455c7a30b42311c6d9861f185e15c47f890b50b820f148758b770a16002462241b58f4622ac4cc90b50f463f3c0a285bb02ee) (ReplayFast.packedGroup 6 0x6e00787010a6a286a007c7010a6a002c0008005085e194c321800f3122622c0f984d1105a3022007c00b15be1c0429a8001000a10bc38485d718f2208c2f882a32ede4b4c0b9897b1a7a2e545cc85a11725002e005800f00020544325864310ba162c29f801b2341003e0078e1310ba27f2007c00102a22174b0d400b8016174c380853515be003c7098c87000a3824236803f0b9a351450f8141172e007468484af1bfa385c3658db90a0e042c06b85431ac201ac66e8a29197632dc65394070f6e176439980fb22c501ae00081490c8617545118237074637e419894ef024629d200ec16d0001003e2fe8e090e0214d400286430ba635140a0800f1a12385c0f995af1bfa36e4257801d18fa1efc11094970a36320a007c7010a6a0004c4581731c2e174cad787a30caa62bc00086fb0e12174c2eb91352c16509c5008185081e231c0c78cf2801700142178b1f143d0006002842f0ba6175c007807100aa015c1b180011afa62346bf8a5d14d655fc0f493611506169440a8a0a8003003c2e98ded001e0d8c0298d6300a234ac0bc813700aa36a470980570952002c037804700e20014a2f8d0b19ae00041a183490746372a007c00f000a10bc40a806b0be2121415184a70c86175c379885d03164e642c585fd03d2054c0c08afd02e21df469e94470bb5062e002885d2732162cc59814d1a8e358c4dd886c801f003c0c5885d017b174c05e8c8683172174007806b0bae16049cc98b31afe062c6ff84850b1616a40a98c7926c206040f692fb16e5062e00284ad0b8231ea007c85d001d042e002842f30e60a42007cd7d001e01ac002842f0b024d9c9cc85413166062c04482bf090a37d46fe804f083e1aec6b0813703d617c408541eb809e0014709846f007e12bc4958d0910b21ec4114822519ae36e45078d948217384c6be800f0c96190c08586d103d60014237803f085e61cc6ca8435044a4c7a0f5c1eb289605d20c5c0053166384c237803f0ba6175c0998153029a35146e48d6101f208ac4998343069208446d3406b800a10bc03587010a6a062c58f89fc80d7174c38085350316321c03580bd972e167c05e8adf1942180465140bd95be2062035c18b11d611449b080050ba61c0429a8c87292235f470484db1bea107c0278145001e02f4237803f085e175c4fe86cb1b7208a4035884b086e61cc0f68df9063633743834451800a174c38085350316321ca488d7d1c12136c6fa841f009e051400780bd08de00fc4fe86cb1b7208a40358863109610dc2d38541280e180422845a7831600142e987010a6a321ca488d7d1c12136c6fa841f08de013c0078145007e02f44fe86cb1b7208a4035884b086e17645cf8c9725d22b7c2d348eb8e0214d45cb418b83161c0429a8d7f1bf630820c5c005085e174c30e8b1f0e0214d447581f303152e5e2e98c7e943f174c30e87010a6a27f47094a1b93fa386a500c7090bae5dbc19f958093fb174cac585d3196921fe6b98d8724d21694500444b8896015c0298a1b143e27f443f45db8bb62e5a32acdc90e120cec6a2957530d62dca148c6550c860a44c568b0c8bb700146c585db1bad2c86a1081748e0f001401f8d7d16423722289c61f0a2507ae37d87070e02175c3798c8503d523aea4888ea9c032fa458583c718a90cc637d87070e021bcc11b833103d537ee70985bf1c1937e62eb94529bef26544af83c513e52c963508b24812728240494df384fa5492643cc8718a537c62c080129bdf19cca944ded93ae27ac30089dc9bd72afc5598571156d367e49a97f88da713a434984e3234a1b4a6cdc89921e91ac63589826868f367c1a38d9a9bbb0d1c7cd4d1d860e34746d54d859b0a37726f4c675297655a436a420d8c92072c1064de794be14e21b6c419082e0db4bed4c058eba452a508cc051421379677381791d09378654d8abf07062a8a6eed1eb0b753766349865b09ae1b4a679ccf306ed37569db97689ba70dccaad820e9ba3556c3024dc78e9243e26e2c4d70d2d370e7df83491f5536f60158021005209445684da1a07636847c34db7a16e42d42de90b09b4b188c36a4d798032018257ac45d1af1262e160898a955b31ac5dd8af5070e2ab210fc21f06a9368e4a896aa9b370d348174d999a5a2dc2531c74314c536060d083be9ad331c45c18383177d35666e68bdd1c8d25de1199065204a0a9c75947778ce61dda106c977041928b6324929c92ef25dc10a484f8bde28b21a2c84f068a3dca603cc531ab22de24a8c7250e622ef23c6c51f0ad918163a189508517051c09f8f2282771e3409d427984f20a2c32d445588aa31aa09dc605180e04ec76d4d5f81f224ca5ebcbd70bde61fa3fac7f51e992bde9b08af69ab30e0c5da4d4197e20e0c5d44d2d982e0e0c5d64af7849e19ec27b8af70cb509be0e9866b04dd0f6e1ed8d2c9a274cec6a047fb8ae2344a2f4cbfd0bd2232c31697b4856b0fcc15a87fa869f0d3c61a4d578e2a344a6a7c7530d1a090c8de4d4d8e4a1c444ba4d49b0c231123f4c65f0fd134ee60a97a7182d34e628c8c1c9a6f0e0c5d74d3386fa0ddcac68a5a9a5b5f1caac8a6488bf00cc22f42af96ee2ecc1c18c46812b1d04b8f809508b20aba694c7112f75348e3368b029a432bb45a54d1b85aa2d02576caed16992bbe3058aee825317440944d0f860e)))) (q (q (ReplayFast.packedGroup 6 0x5264ad684e909da0b0c1608f1720da40941078219200a1ccc67184a7097e2452107c0971ed606ac1f58f1701f2138c839814b03aa012cc04414b88ca13b48364097ac3241dc18f961920ee025c2b3906d1e2e00ec1078467009e04f40a5926a841f0374067907309c63aca0a5d619012e1504a5e9076812f025c83984e32c3241dc04b9073059205dc07f812b02963c5c098805b1d66033c0be906506d62844107831f8b7e41ea164c46709b641b2107c03b027a49aa04bc17701fe04ac0a581312c3241dc09e85c308e2025c01682c900b63acc0be906506d6284410742c9a0ee11c42e1814b20a601f40418085027a0324276906d21f6013c107822b0c4641f204bc17701fe04ac03e813100a60c7c832817d1d66025caea930d059200d218fd61920ee11c42e1817701fe04ac0a58131027a0dac8128a11009a083e06e8ce51e2d075606e84e320e504f609e8f168217135c6df80ed098611fcb1a825f0baa09e439987bf20c6401412681a9088241b420e81d5010604cc78b8325021e1f443eb87d910b21fe441a95b1204a042c10783430bc6113c034846720ee054c1c6905283ab130c23f8441004e418c07696352f82097ca388b6512e6085c812905303860c7c0ea87f90fae521c78b4727ab5a13642ea9444833319dc43640a3872606641c980a28c9f03cc50682ef2bd90aee0d587270b865d3a11ac64b0c9e0f645e09559268a477c15d83d9049e22c411a80f30d6e0bea5e0c0b107b2093ca2b48738d0e180c43997aa8b3b16745ba4ba78ce6190a5ccc3b51ef5287e29883bd15c503ae0758df2825b04b41fd8a1e972f36cc61047479d4a0d2474a435186a21d1c2a44b95822e25ea286c50d24c92e4e08b92dc84d719bc568968504d52e3e28681308de7147c38e86f288a7114cb2d4b6bae66322259cc3c3095526ae4d58c0b0e5e1dfc60b8c090e3a2354581920307820f8c1ee8b7117c21c54409830309562abc59e8b390c2a304a59cc1290a322cd62d88c0c9357302c3978bad18121dfc60b81d717c20f7438e88d521fa2c0c32e86731822305469d89ab2d0e2dc204ad71f00ae02524fec72516a6158a080c131020227f258dc3f5078a259c1a588db11da442a57ec5a10c7918fe2e7860b0c7d2b7e445957095af14646b249c38616270a56ac6b508952b46337876a954f26544f983c712392a7e39795330a32461254ec1d315dd11ae238846508d641dc836906b19e212b254bd11124ee339a538c1612fda09461288a9e8983130425d844a94d71c44a9e4a6397ce0f1c5844a298cde348a513cbfb17e928962fe8c92944713246d24a1f87da2fd250dc6f706e9283e9a88c1694130f145bb4a01801a5a824fed53906750ad633b845085470a8c1fe82b493f334145f349d99982175426c923481f703ec5d349c383c60ce24cdc3f31685262e1ea89de92f71cac9fe496987fa2cf2374c24727aa1ba41a9495d822e2efa499d75f116500060008c0491d700044c546d380021b4a436c0011b79218e0008dc48d630004358485d80023612425c0011bb109e60008278905b000458d428180020a02414c001171d000e000800290470004a8b48158002266a16fc00105bd1a5e00086968f4300043d047bf800225723dcc00115a9024e00080928c2f000430b437b80020dea23dc00108f51ec60008a9c8e6700045044277800209da04dc00101351c360008d54856f000415b470980022f622b4c0010ad11c1e0008968897f000425f4701800227e21ddc00107751bee000981e84ff000413f435980020d62379c001144d11de00084768db3000456b46bb8002507232dc00126bd195600096e88ca70004568464b8002467a321c0012ead027e000809e8c670004ba945f1800245a22edc00129b5176600097048baf00048a345d580025a32162c0010589174e00093868b9b00044ec42bd80020af2275c00109d5169e00095ee86af00041ab454f8002554229ac00127d9143600094dc8a0f00049f844d18002529a257c001138512b6000948e871f00041c7409980020262254c00122f11266000854e88a300048ac444b8002196a21bc0010e1910d634297a7225e2f7a1fbc3f717810dbe32486510d990d8e34a849886630214223431987f6552a186c17d1ed90b966388bbf03ae2fca15ac3fb16710a8e55383f9152d0a4638c871716f509c61c38bf6844b1434b4f4211a93a2fb2106c3fb177d07ce68d8b0683d71c943a641db87f62cd20e3cd4314c5062e34682b483032dac36a41238e361ee2085d3a5041904160508bdc8207049c1b740fb8cee289205ec6fd020501ae38882e480bb09c40e3403f8b46466c8f886d9091e1b8c4148596803b5d8400dc6331979003e1f681da80170c345384005820a0c62000c00b00e601bc00d80010c861bcc01f800b0e0214d40008005085e112c0b682a28017000432186f3007e000400781510016121400dc85d0b15002e56f800b000a10bc2f8885d18f1003e0058001000a10bc32987010c86175c29a8adf001e006c00e805d26c26244a4b988b0d9607b426880bd184238346cb8dbb1a162064236857501ae08843e3405d8036002c56f87010a6a00142178b1f18f1007638085350016001421785f1017a007200dc0010c861bcc00d803f82de1df200dc7a9003500760078e0d00161c0429a805d1bfd) (q (ReplayFast.packedGroup 6 0x3624359878711da1eac0018b5d272a2e02001c49f0eba5aa49b28a710005052e09f85af16ed04fe0a58b6916aa2e0c359813f13022dd42da8b84829704fc2db8b74827f1acc5c185a116f64d3409ec8db23b655c209cd2790b46340209bc3dd0f51047e44488f11472165a085cd6b245634d2082c3c10ecd03feb3b844081c331745bd8383176d03565f388131611032e22a8042814709c4646408d957a0fb45f7404d987e2fa44428c56807b14342ae938a807318e4aa640119d0a00e401e80111d82014c02683d1076a265201cc0391d7a015475280531d2a01b489a8177032a032c0298e951d0a00e475e806f00e20232026c0531d2a00e475e806f00e201341a1808dae1a0c6c1d2404d80723af40378071074500f61d380111d8200e475e80531d2a01bc036807100e634bc01e8e2702de3a147508105009a05dc1e88ae30b3602344bf835f0f720e92046c1770686045c20b85ab1389013609a80f922ea60c402687ea807b00440b88ec080230044750816d0079021e96c8042807b389c01c8ebd00ae3b2402a8ea500a63a5403780251d0a021c751803d011a55cc76c85e5173a5c1c4ee408d80a63a5402a8ea51d0a021c7518025004e01c40398d2f0636134c3eb87c303d2110c220825f0012129c053839301ae12ec021827f0d6e278a045c6a32ec900f60298e9500aa3a9471380871d460094038803d063650ec045403d80a63a5402a8ea5010e00f2045cec700a63a5471384d30fa21f5c42c87c30146015c764841f08c6014c74a806f011a1132043c2691659004606a8011007b4b14751401180a63a5409b80571d920154752806f00e200f410c808b1d8e03847428b2d010e097c3eb8011124a3b3a070c0551d4a014c74a8e2704d22cb4742408b80aa3a9410c80531d2a04dc02b8ec900b6118c0458e271b9a09a488784b31dad022e74280551d4a014c74a80571d9201bc036807100e62cb412f808b094e26ea06ac0571d92015475280531d2a01bc036807100e63a1406a8dcd01b607dc02180ff1d462cb412f801101c2022a07fc0571d92014c74a806f004201c413e8d7b0022038625389bb1d8d035618d80531d2a3a1426987d70fa600ec09b81ab078200e475e80571d920154752802500b6087c76c80d51d460cbc07087b304362c8402140e180ae3b24037802700e234bc23184671d8e3b4cb0094850959035618d80531d2a3a1426987d70ff200ec09b80571d920154752806f00e2016c10c9423124a47fc7138ecf08c651c476340cb869a3b1201cc05500a63a543a380cb0072025c7424039804a01c418d83711d46079c01c82871d820c84742403980e20c6c01283711d46079c065805500a61d1c752821d1d2a04e402b8ec91c4e00e4742811d06421f8c760827b0086035c1aa95731db1001e03680730a2a001a065c0531d2a015c76485451da615046a84097a8360472046c5410a8a588c7694087864a134a021d07b012e021c836808d1f76032c7b580431e2e0354839846501c23accb2790770a8a16f4aed40e1a0f602347dd80cb1ed63c5c0b68e6301aa41cc09a8097041d03560468fbb02da398c0b790631e2e025c043906d01963dac025804309c653c45158eb320ee414c06684670a8a332c6b785790fa20e143ee811c812f023407f8fba810f02347dd80ff011a3eec0ea907b09da3acc78b808d1f76032c7b58135041e021a046c08d09c6010c83d80970c1a2ada046cf17011a41dcb0c8f6b1d66033c09e80972c75023604b8043063e2ada021c043033e3aca026c31b0fba0e6c1a195b88087068407081891f7605dc09b80cf03621fac3ee8111009a010c78b80f9306256e418d8343258e24ba026c1890099021e26d907280f711f442785ef08bd01360a58fba8087066c0c48fbb1ed6010c1bf8083010e05dc0a5819f03423acc49780cf0ab2047a021c17720a601ec7dd804301aa41cc06e823f011a08dc802803d00fe021c0418a5b204a013410b907b0c1a04f48a140d5a0a608dc11f804301aa2124835808d20fa01fc043808314b640940858515094e136c836841f265257e2085c07f25821a4cab38ce281ab47e4349810a811b41f4239846f08d241cc835906d23f2108c0c04043a0a6068403d8fbb1cc608dc802803d00fe021c0418a5b204a070c11f821702ee41940218eb3011a06947b5408d82ee01ec7dd81371cc60354b1d8f1680870354812804d20fa023415395ff0f962004a7081fd06860d342f184111ed6010c83b8145196101ee03f80870106296c812823702ee06140b6818702de3acc731807b03f503fe0658f6b01f23c5a065cf17007605246df86b900b63acc07f818d310a62c4a7780cb01d250ac8398e6320a604fc912907b06d60d9c72b8a110f820b243da907708d64d9a07fc18f01fe0e260a4922481ff052402980ff2ca6060c0e094ef02da05bc83d83890b520e321f5c28d09ee2e421c6d06320f636fc1c691d7234e1dec3bc8ae7270a261461092db10310e365cb85130e0e2b6ca234389861e44841df8167297e144a164c0cd00724a6c72b42c18fde0e2492c420fa8ea395a0eac16d1cc5052e83d90770b7e025c78b819f1d66033cb1680e183363daa04bc1ab012e0fac27190730296075409e907b0c1a03840dd8e630fe212c442f84fe81c3025c7b581ab07d6377c0bb8dbf01c2) (ReplayFast.packedGroup 6 0x840398515026e1ea4b3b89be802327ecc2c802100da01c403980230b6a16bc00885150b7200945418a87147e018401b8a78804b01bc036807100e65d3457140118b5e16d4011802109e601bc036807100e6142c2dc80110ef60f74571401180a200440298a1714ce28fc529887f12224bc47cd91db02f2485a011c5b5004628ccc2c8a5d004201c403985af14860094934920b14c2018452c80378c4217fc03b4025804a28ca011c5b5006e008cc2c8a3700e201cc2d7920b1462189413485a121f1008e01b8c0b0b7216940118904806f008401b8541004b01bcb118024806f1504010806f2c4600840378053008e3e5c2df80371eb1011e2d08761008e1514c2c805700aa01c403985af10fe292490586212085011e010806f00ae014c86f85bf262a00de2dc94ee804b015c0298af080470144010806f00a653bc4ea4021804227ec012804713c6274c4eb803713e61c5c011820113964d9443889b6840301542d0954712ea271439691c713b900de01188d5137d008e036805700aa014403882fd00862c943e24021808e00941198177006e008c01085af02d501de02b805500a6439482185450c4d00de03b8201050e09c4143803730b2297434e85af0b6a29241648a3714162484540403780ee09ec01b8055272d0a1e03b820104f600dcc2c805514fa4e5c4a9407784f66164204840700ee29f44a981f9121a01bc036805500a2014c0e08ac880ef101c4a0807104f6616402a80730c4a17ac03b89dc84f725fc10cc73d08060c7a01bc9e304320fa4c2c807100e6189402a80510bd600da10cc3e9043208044a982718d3a16bc2da82c91292251c4a5894312422552100c2011a6218ca10cc219128226541f882338b72240210cc3e90eb601b402a805100e20b1c1008d310d3e121c2254047804a0a1c0238219046609ec138827f8b5e16e4011802102d509c681386ff00e261640398da527f609c213dc06f00da015c028805300e201ccbfc849f040209ec0ad827f14aa244c2d18ace84ff0cbc480427b80a2015cbfc8201093e09fc13d89b312761a341fe88f90b6e10144d0427b80a2015cbfc820100de01b40388073057609ec4898a8d0b6e4bac520427b87e62502119d20b136d086614380251e5e086418d8287004a430402b90bb08ca014400880d300a63e1c02386a309a61f5c42f85050466140210cc287004a086486042338b4a431a10cc05721761194028801101a6015481d80531f0e4b1480982190a863cba023c287004a015c02a804700a2014c00889f30ce65e2c96282331f0e430481d90bb1e5e404c069846501f204d410c87b68467015c028827b13e60a9c036805500a201c44fd894104660fe41f9804312fe2654b9d82f2865f0ff44a042bb87ea0fc44ac427180da01c4667827105e50a9e038807330b2188c6764287865e0094037805700a2014c039869324165fe4681848d093e0d541b385b50b7232642c489c5050e4c5415d82a686cf482c5468a1914aa1c442d1937725d90d7e8ed859486ab014402b8c8100e201cc4f99141145e6164311432f804a014402b920b2ff2123424f832f06aa2a2c3928a5307d221fc9a9435587d2482c02880572ff2127c349835500a2015cbfc849f24160fa4a0489b72336272a1aaca511426466c90987850e4633e2197d141137d0b4637185190f0a466c605402793a616840ae89ca804b009401382d0863f0c3c96142d18ec21e8a013c5af004d0b2602b805111bd009e01287610f5216d4905802713890a9e6298a0525d6290a143c90f12064bac483402793d61c444e592e9136d00964f98027004909fe52a89a507e6252213dc2012ff1009e01389be84e30154028869505a1009e905802700e6110438e806f131a2082012c06d00aa0084013805100e201cc4f180250f4e1e4c4df88d505fa02cc22082c70f8a140c4db425d891e35da012c7a70cf21d6403680550042009402880710f261e3c13888d52cee0bf409b82c704ba12542254271804e01cc221920884d328ec3018a3c81ff2354012802700e60f8c07f87ff28a9087e8e385ba83fb4b8c3b741fb85ea61f402141f7991e33249788cd283cf1e748a041d581da02ca0e1c72915a506c6300930506fe261a0d2d5b718b5067e38a871300122e920cac00d14f610da0c6c0b1165506165ba8bb1070630e20a5cb672cc102d605a944713e6052c0018c2a829716a405a81850b5e052c68689f3078216c4b118bd30b52004a0c2c0b5030a511c3ae8b83060616c45aa849f0baa2d3c1f89191244223d40c283f10b5e16a4c5b8b9b030f1a348cc414b8b5e511c05a818526ca1d74c5b849f030e21040a58c6c830f02d4c5b8185288e1d7424f81870297052c2ea8303169e16a45cd872f197d061e05a98b70b622d5411794470f4a430420c824b0bb2197463687a5316e2d5411790c11262105c20c85fd293a131a0c2cbf3016b02d42d798b4816b052c1e28df7288e02d45ae800317c502d624f814b078a1c64a23875d0cda06145f785d50b5216c43598b9b16aa169439780b5277506160a587190d6616944b885a91735060633b82e92fb60714147414ba88e2e0c5b4813f16ee1d740c0849f0baa2cbc359814b30420fcc346878711da444c3d5944316ba4bbc36f8aea83032dcc5bf8b691706052cc108685027e2ddc4af94470b62))) (q (ReplayFast.packedGroup 6 0x10640688af68267080cbed40d185de057c13b969680ff0f940f2808300fe4d8c37786f71a6501d620880670592000403a80d126c61e7446a83e50dde1bdc006818102660df41bb968f029a0bf42d482652f3106063ce88d507ca0ad40b682fd09ce26d2099c1330f3a0f9433d87590832092c174828f28ca1c9c0c084b282d7135422540d18822019c164879d07ca2fe4068414da8a228aca3240d187ca19ec654984b0dde1bdc068837706f210641a092b082671e741f296ff0162584cba082350dde1bdc20c837701a326140ba407591aa03442c5959f09024d5446a807519524c1a03ac7590cf62354068858b0a7e0ba49cc865b09021604bec9367057e567c3a193850f3a0d0c1f2825f0ec2181420c8167049e0c3c1bc8075038a329414a81dd0299034646a85810e864e149cc879d06860f9433d825f0ec21d6409989e702a60344019802b049a0c440b581c706f20ba4365865b038a1064458829502ce10fc2a9814d9df60e9c2a089271562053430784cf1732087c0d79593079d087e3078efb0bf23d543ef8e9d1de6357c05b8b32829b087c2fc814c84a3167c604421f8b820c8c0a6cbdb16e103460a988d5270a4e642c0879d07ca1d640ba80d127d605340af80550569053626b85d508321812068c8d50b0202a40588743273219ec3ac86d105d220b406884190c0a071c22d8fb281a3057c02a40018592019c20888d507ca19ec229879d0d8e00042c093992c3605343a1815302d60344579416b849a0c44b89828e81a302a405888d50b021d0c9cc807101a205ac37b936282d723541f2867b0eb210dc1bc89af0852544ca4d842c81a31d0c13481c7006a0de40af84292aee43ec20c40019952104422986c70f3a0b2403380d1000205ac46a83e505fa62c40b682f682d71d0c1f2984b0dee4acc4da40018d8e1e744c2958d00020f9433d816b051e612c494821f2c1505ae33d8759013e2614ac68001049e092c4b0816b083209a408388d507ca582c3a0837d05fa10a42b6400191aa0f9433d93630dde1bd417e960b02c200042b6845b04a10346b1280d0858f563c11fc23f0089034620884530d8e1b143ce82c900ce23541f2867b01a2059c9b193650dde1bd437b97712a2610641ba83410852526c147842d049a03fa068c45300ce19ec3ac80d1058d0b8e2dd85672ff1034620886c70d8a0b2403388d507ca097c3b08759074e5ce411a8af72b5a05b43e6832d01a20b8c60f8c090b3e425484d85c31f850b8e11383cf05c6205c42242c9890e1dfc033841107ca19ec3ac84ad0d2a092c9e684bb02be0b2402a88eb030112ee1f282e90d2a4f34a4d824b0cf6105c8f49161038a12ceae69362895b019c243877f08364174243877f11aa117a229c4530821121e208965d2d5507961cb81e51949113e3a187b880cf113c46a8066889f113c208446b8d1a0fcc4848bf0889f11ac0ad965d11aa2f8c616847b167e113ca218c0888f7092c174840b018e48ca227c29907e6113a235c15b11aa597422fcbaf17c6075c614445387ca1dea227c48f18462f8c59f8c292fea23c4a04444d9356306a213c3e50cf6114a20ec5b5186d104646a8c26880b0524a7743db822e3dda1dac0e708f50e6e3ce88c287275d8c37583f5274509ae1e3824504d50e4634a8677056a0ba49a38054871f143c028438d97fa5094909437185ea010a1b3c6510c92039c04c4355a1fe5e9a0cac5a10e2217a2023c047155d001e00381948007001c001432f800e193a128c00704a103ee00380fa863f001c6ae4313800e2b7217ec0071be10bce0038de68593001c1ed4013800e004a163c0070c2d0a9600382a48577001c4e04277800e09da153c0070d150a1e00388fc8083001c020427f800e25ca13dc0070db109c6003865284d3001c1894233800e2a2210cc00714ed080600395f081ff001c2b54089800e29d203bc00714e501ce003920680e3001c295400b800e002a037c007071d01b60038a6e80af001c5344055800e2992029c00714bd00d6003803480a3001c0444047956e4e5447088911aae37ac55b939511c22244bf485fd07062ae49828922804f001c33a875b001a009c3c9878b0b9a166c02393c709d629cc285852f084e4822023c00707aa281a01bc037108e370a01bc7f51e9d009e1ea92c1000e1a44184973727ee2a14b7296cd067500963818fd680471a4422540218cbe59fa008c7252a9d001e003801113a6008401189f30b42009c2d289cb120226dc0b3899507ea20e41e096d9154d008e4df80110efe03fc46a895f123a008c90289948047015c18183c3048a448c1d88941244223d490991f313ba43ec4bf40078022001c0ae815b132a272c012888b11e6008a012c8370b6e2712011c057242632ac8f989dd07e625fc87d8940800f001c480402180de01b4b1f400780de01b40bb81c102ee00443bf802109e6015c0288053000e059c2cd8531082e0fa420c90fb13a627748e488f30f5a17142b78023138a1d0c1c840238ae227aa003c17700de01b4038807315c601c4036817700a601bc0288073143e1d7c008877f0042138426b89d508961a5c00386790f4900464fd827f002201bc038821900460e8c4c5402380461e744f9802300421d6c012824f10c5009601b85af1396257c4db802519fd00de9058022804b0f2448e402380da) (q (ReplayFast.packedGroup 6 0x1246db8069002a00ec85a8f7f09b642a42a28ec11e52013c05d80df01e203e409a804b0f6e029485382971255013e01d90b508ce013a052c47f042e05140a7805080d3138c024803b1b6d0126024803b216a00547bf8f2901f204d46ed95db0212364c238846d08ea119c16b87d102ee42c485390b9215217b43ee84dd023a0d0c0b59033069a0d248529085076a0c7c06f4049807642d400a8f7f1e5203e4025854521520124afd82ee809300547bf8f2901f204d408487db110200ec85a8545215215046ed80690af602947e781bb1ece0124842976d044e0874831903309ce01ec5eb82ad0d6101260bb821701ba42e4114804881bb053c00a8f7f1e5203e409a831f08fa42c4276820101b906ee10b8343070a4dcc84240a5802a3dfc79480f92ba206ac01d90b5002a3dfc2a280a480770a2c85880151efe3ca407c8135037600ec4d8816d01bb3b04735820f216d00ee0dd828b216200547bf8f2901f204d401d8fcf01ba05dc06f817b295e429402184ed021242a43eb89250436089c1109033210a40441ad950281bb0a2c8588fcf01ba00547bf82231e5106ee0dd816d1cd642dc00a8f7f1e5203e409a81090fae215414590b101b20544025820f1d82038c27690a908ca25943db90a7042e120402841bb851642c400a8f7f1e5203e409a8fcf01ba06ec06f9638837700547bf8f291f9e037414c80f9026a012c08496390fae1f4c0bd88170fda42940dd82b90586010c819821b301213ec170428bac863ca47e780cf09c6005406f8f7f044703e409a96388283214415f40a5a15213b406f404f89b642a200ac015210a013c0c796532c321504145816d1cd61ae476080cd080a42dc85a90b11b6e12c42bb4015809e029400a90a4814b063cc58942a809351448314015814a3b0402d804f031e376c2b4800d0292594c096961902da159c1a18361216a3ca473590a920660504233965f019a01243db87fd002a5382052c6b9009f3f3c0279619064642d2027c32d231e013c85484ed009e42a4b0c90b505ee3f3c067805b0149013eb0c90b508ce3f3c027832d019e463c052cf29014a42d20a2d08504460ada052cfcf0076051493590851f9e05140dd82c101490ade15b9010865b155c85a856721523f3c0678323216a119c7e781450a8221f2191c5bf216d0bde23882ef89b642c216cc4e321610ade8428ddb043a089c115903320c60adc85c40cf81ba033c85884e31d810adebfb89cf056d0b5e233846d2152108c85342bf883e118c21941838d4634320b5c42309ba17b4b3781cb02d501ce11e8072825b060c1c44047857e011c16483fb18ae312c2d08c74808f04b41ea875f057e0b5c5618ac115360fe43988719152625d412a8abd0ba6011c55f42d787f60d0cb5542c9956e2ad42d08ac0857f0f740964287ae6e19d414342a98012302214ac5cd0f72105a13bce3d1c4e05e472342698a5a00d2132c689115a484a126c69d0c95087e058967306820ba4125978283f7339c42b88b712c5077ea4e87412d762a448ec86152df65c0c254812a83bb1e940fd408f885e023a0a3c525062e10da02fc14700be00341eb86730ef9017e02f8c26828f017c6138147185a0f740ee9057174e095460f8759179612342e9849d094230240af8035038e5394aac41dd967e051c616815b07ba00043398c1f0d1a2dcc6148b051562242412183fd0efa23c43779287101e308c2e7866b2efe4f9c1a98c250bfa302428582a8828f017c60f83dd1842309c3ce97971bde469c3878c0916e630a45d78c230e560c042e791631805017e0008c231842051c3518b05185a077494388a11852606c0ef89632e5e017a0eec8d10d4630a4c0d871317fa300a0a3c1dd028d080e24a870083bf2c149f38b7283bb1a143bf86a318521e9c484860b11e22284a83974d1811051e32f8c290e4a1c4c3058147123e22dc42b85df03ba2dcc0e98b0483bb0f5c1848d14828f30a4392865f137226f458282d705aa0b6402f814716e60f5c18496b116a65e8a0a3c60b0e261c9434281d327ce253457787e9113a051c23890ff2f4a0e820e3c59f1841069e2da8be4800b001437941318e321c445c0800918d500c69c58131025e14dc01880850881052e006982c82672d9c0a584af231503462d081a6815b146409440a9957e0fd45f84089849a5b72016c699264d00a601680290152022203ac35b1949000600080752cb61e4c82e407f8b2a123c604407580fe000603a800080ff23545f188d5193e163446a80ad00fe3022056c00111aa308c32f83e518521a8cc0d8757184219ec2cf84f9091e03440568d2081a3123c1258d6b11124a1c43486ed223a12da056c687048e18fa03fc8d50cf602c42dc948d031a14244b0844280eb1a8c213406785a65cfa000c00111aa3082000c4110d260b24033841111aa0f9433d800100ea01fc092812101a210143bd86cb026602c405680a92a260604126828f03be0e3a0c0c457006904ce1f2817481a30484092867b0da2468415295e50ace122c46a83e50cf61d640ba80b12d9e20b205fc0bf24f62b0a03fc0750002019c208867b00fe1b4406881492341034667688d507ca0bf203fc07500ce104446a83e50a1e01fcb2e82fc80ff62c453f407588220f943bd80010592019c20883e50cf61d643ce807505de519403f83b50266) (ReplayFast.packedGroup 6 0x19dc35f9671020e14bc019810103d22802080c06d0202009c1849737098a00346f7822d046231e487a89d5130503c64ef802714561a4426b8023056a096c0ea817480db16d4288815b00da135c0e2406d81e201b43af844f00ea0e3c0f081f080eb1d7c227830922e601d40e681f182c601c20e2c75f01e2153c18491731496106c22584e305c207c40e28a0081e3056c006823304aa106c036825904b601c432c80f102be00d454c821881e30c240788231846227d2078c06d02b60034119922504aa03c4324801d0efa0602118c237067506063d183d080db0c24006829700da1cfc12d825904660954127823100fa277cad096df30ce59ec0af8180852f01f40429173052e16dc20d81cb13bd0a5e18480830ebe415c50081c50d2a0cec0a784e30596153c17484bd02e9071682b800d0ebe0714899873f03d213ac1c842318d7e0034c0b422d8612121419d833f02a608dc10cc51100a107c6118822d0671072e1cb839900a106c66148be3036230ac3889547206106c6392867300022c14122949716e60f0c59c8b3f0362484c30a8c2483630c0c0a3c8ed22260ec2023c01d18a63084023815b0b6230fc5f4867322820ca487e879d16f20f0462b88bd0e2a0c0c392945b168a16dc61880ad0c2a313a04dc167187d011e00e8c530b721e8c0ad80470b6230fa023cc5718aa1c442c680470a264d0c2db8c30808f22f462a8c5717d2011c5a2840b0e4a31345f48c550e22051c58583c715a2005447083e711220c1cb5981b1189d011e5949443161500760e583230432026c55e81f1156a2ac40238673065243f454d83dd157e1c5455487250606007428b8584808f0c8c3bf87a315820c8c0f88ab5156e072c3bf821901362af45588abf0e221c94c2d9351058a2acc28b889105922abc8cd93f92426242455d868d27d60e54bec8af508ba2a4c55c85fd0186476414b8999008a2a8c0e78de1008e0cda164d38106222c7c96082f9204210f411e91d90c45072e191877f01362af40f88ab515622adc164859f0e3a19cc901800106522abc1e081ca864b53e498e43239586065604d8abd156206540f38ac086233784166c39d214106561888ab703e22ad40ca8abe84332adc55f81f106460b245608ab5059a2b0c2b788ff11f61c44392985b04320b145598abb112228949f5432381362af455883232cee0f0433980010652072e1ee8a8f15362aa4122809b157a142cba392091572028421781cb22190c8e0f88ab5059a2b0c04d8abd0eaa2ac4557848f0b3e2afc392800106521d9c5478a9b07ba19c438a8aa910d62ce41818245152600743738519156647641328aba859b026c55e8ab103ce07c455a8ac1157e16d45598195859a17f40ca42cd83e22ad40ca8ab92b6e18044708abb10ee499cb99409b81361a8c0f88ab515620b3455b83231566018456186852a6623b48db92f1155e1e9caaf432381362ac41668ab70ade07c455a8019157e59dc557859f222e16d456142cd83e20b24560809b157e353456181378b6a018204dcabf013607c455a82cd11b604dc16485b5027a2aca17bc42f0dc10b3656087110cc207c416487688137026c55b413786aa2b0a04dcabf00022a3c3328ab10e3a07c455a809b155e123c490859f09f22acc995842f096a0d7c433409b8d462afc0008a8f1562002454d871d0eb2557cb3b86790f4e04dc1e08aa915721ab46ba86e518ee13f41f4837f1bc22a4c169873d0d3e026c29c82ef00a507c62d7809d813a2afc55e8ac30b5237ac17b409d95862ac4290875d157e1c941668ac10e3a19cc87e83c10d26127c2d4844b1bd602741dc8aa910d63274000832902c22a4c5478a9b0a7233d441187911b1e273417383e906e643ec55c81f10a4e2aea166cab10ec20b345578b1f0f4610ec17c881501fd0b365618ab70b4a0b345d543118b6a2aca17bc42115710b362a08deb156e2afc388872911fe23ec99f85c70b8a0b144488bfd0e9e269c9cd42c591c223bc99e42b9a50a507caca82b90cee196a04dc25701360b1416642ef86225e02170c64114290b661fe8c6e85af61ac804832521010b0678a8f0705423a0215fc0550e010ade23787c6855b04b40ba42979572146c560404b9f363fd44ea817b314a431a011c75b004500de01b88530b82012a147c35708350a2e3cf8014850f4454c20427f8d220a1a13cd21b24560ec2111c245078e44c457e83b111161b7c472887a8443503c10fd13111b6476c57e421d995623b48898c8b11160e4a10dc72f0a324cec46d876f0c5218b49914219a42623cc3d685c70b8a1cb46a6871111de23b444887ab272a330a10bc3a5241a08dc147420f9112223491086e8810f0bd4043420187ce511c00a41cb901209ba0ddcab51766045c617416b801a0d5c5ac40998d260262076c0ed04fd051eba4821e828b07cc61b410b87da042a06fc4ef01bd04d6389915a81f31dfc05f402987be00a2016c033005903c632b836681cb1d7c0a340c18eae030206fc0e50f61037613c8bcc81b3556482b8dd2819f431c6ee90a0819b0d1c6d0404b868a012a05dd08f218a1d2486440a58dde286a034d0a11b8e43d2027c4e50769012e81b83451f060d2484540498396213a01dc4890431005600a803b019e3f3a01dc01500763b04066816d1cd500ee00a816d1cd6036416c40158076))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1c27c837506e643bcc0c90f886eb13e439e875903561c342e48831112e22545f29813236e444c31e4373981630bc24784f900022c1c39e86a30eb21e4c254812b1fce42fc0be839f1d9624f4b9c87e08257138c686812b0a610d5604780d500c21a8c1a390f506aa302c27c90e717a6138c3c98ac486ab023c87a86a3068e03543c9835509f2439c5e984e315890d563948e0b1c0e1c54606851906aa2b7c859831d10c90bfe1ab8001011e09642b8872905fe2c0c54e8c1086ab14643aa800116061ca438a83c107ba2f84164c303048a0b2217fc3570636167c07e42599816167c61741ed86060962047c0d506aa079c047417982f23d3474c817f1f7d023e1aa80d50e2a00045888357188a1d540478c370e5214640f68bef060609141e182c9876218ec164883a83db0f74b3b90fd18b6305432485cf2ce2458c1808bba811f31140008b1106361bcc0478bef0d760f7418a839d117659dc62d81ed182a074c2cf9008811f1bcc17f851f00022c4412283c3076220f4943808f30090d6e21d980486ab0d541ad43678b5e31121adc31b01fa0d5e2d780d486ab1d542c680d50e2a000402f8b0517c60c0c12283c3076220ec41f888b0592300a1a3c19501a90b9e2d782ae81ab035490282e681ab000406a8b1717ea091418183c305ce1c741a38c4b0a420ec429e883d085e4a1c8868c60868f2c5c1e183030eae091438a83b1107a20ec41f928711160b2461e851f18c24434217980485cf30b406ac01d068e00041ad83c101aa082618183f5281223b488983ac81ab007406a8383068e00041bf87150eb22ea4580835706aa1c745f5836717ca15c45fe8939026a17f45f78bed293a1d04bae8fb30832082425485bb02ca0b9a1b3c71d0e4a147c3e793df242634fc59d4355803a0d1c000835486c316a45f2435b8ece0d5206ac01d00020d1c06a88c921fe50241fa83571601035606a83470002007439287150e9e15bc141835481ab0d1c000801d0e4a1c5406a83550e3a1d9c1e0888516020d5c3a7856f0ae24de45f243578e4a2344464928721fe4f949ef940924262ea459d8bed293a5a54c0e435597c6204c582434786360d1c0b380fc868f16340fdd20500bd03f61aa8c41188e03f45f38c3f03f6312c392834706ae30bc2b88421188a0d7c2fe8601066e0d6c6218b430dd61d047d9868d089247321afc7152a424f9a1adc7250ea6180419b8c4316861d04346878111de24b402f85170e3a141a1abc6bb00bd0d1e62381fb1896310407e8be7055e2eccc058c43068e0d5c2fe858686af4fac6174347987e15c4212832782b600720fdcc4103a6097c62380fd17ce07ec1578bb306021cac4a68c45064e18041ab873918850c9e3ce896f07821ddc60f41fb84be310462397970e7a0d1c622835703f62d0a07ec35504be30fc6238c41318e03f419382af0e7a0d1c1ab84fd2b2260046a443579882311c2fe8cb90c02311462183e1114e33b494880f32fd50c9e62083c306060c9c4b782d30bfa32e41f08c44868f30fc1cd8337188a4f9c94388d112721c8207ec66b0b9e311c38a89c9078609141818757074e213462583470e4a0cdc9f384fd12de228c44e88a5250e089c1c587bb101a234407e80590e9615cc3db43378bfa180419b435580022c22118c75504610d360008b0686931a1449986a6868f1c941e1830328b62d0a1a2c2f51a92010a19dc5b717c90ce61ee8bf0866f5274621432d8c2a30d2191d8372f4e02a2188c5b118890c365f581d7176d0c2e5f88bbd05df14a4632425785de12a41dd8257006900e618087150eaa1cac08b851912f620948db8039117d0b2639485192dee5532162c7290e2a0c0c6b842bb8486091c58042b58eda1dbc36e86df0c5e156c1d842978c3a1ce42fb4145828a010a12dc30b03c6280212cd1db0a32553431c87ba84630c141f68230846708b462242318a3244acaa685192de108b60048b7681e30f5407842198d3e465a0bcc41302f20c32105c551089d07c61fe83f683b7076c5a841e1891e09142e787250ea646f20eac0a104dd07161818ce7048a0f0cbc84153885e048a083cad711b504062b8911681d715bca7440a58e721d6c20690fb04165274b5d869b014a5bec2548ea881232d44041d40916990176889834b2a0a2d3c0008af88027008c184800d00ba1b5408080eb0106041c048833f26f214dc00980270471041e0808023039903ae080802301d60732048c0230daa24d433b96b9307613dc9a3868f2cf60244311918308fa0aea075c0230202041c184805d0daa341c075895b002503ae011810100ba1b540068623090603aa083c3090046017436a8d07118a0c241d19374820301742648309004628b48b986d5001a1d7c19d8d0702a60144b0a810681d71824009932b1841017602e83092e6e03ac19f405d86120cfc080805d22e50406011800d020207149bc81cd8c1230820e2c1010ebe0034184849881d703ac0ba410786ae5982080c3bd061236043cc402382b6008a036c95d1875008e03680230f31039e3af84d901ce190c04c4023804604043cb934a8203008c39e830906765b5c080802714d90406011873d01e30c24baa4023861208b4006875f086e03c403b852322e61e4c26b80230a9e37a429b40f18ebe003418484370b36056c3af800d061210dc03680f10c92) (q (ReplayFast.packedGroup 6 0xf0c1fa818b2b225c6c5a6406380363194639800116262fc41858167169a16ecc1c93eb00c623c2041c04d003a006c639800116260fec44f88ed22265e6c0418bf0809b006c02e8c6502b62fc4181800116260f0c63980011626062c0268b4c80bb006c6398001162627944f4805d02b62fc490985e118b9017600d8c7300022c4c02e8083a40a30a202ec01d17e202a4952979a809b185458e8bbc8037006c2dc804c803700040958725009a070c047805d0106006c58080c117d602b41af40c18ae20cea056c5fd0c02084200dc12b0106017404780010e4a035402687150606006c5848b0d0b9e16dc58385710a3202b4060971b161d006e0958083011e070c026801b01fa06c40e28c2681fb006c06a8c1e8037035418d80fd0e3a0c0c095804d011e017400d81050a2e1b9c28c819d300a0564094419d848a1d4c24786710b6e18541328c3482b31c743ac843b1866056413d41298b6e26aa082c12b0e2a04a4026808f00ba185462c401b8786091418187250ea61c542e781d30cd604143c0819d0f76006c091889d100a206c9f3826f00b21e0c309838b056d06761e182450606145c0a3883b0761051e42b87ae820b173c47788c10f9d020e0e1800102560354026817718422c2c61f8be9008e1e9c628955f0d0a2c6460781e1189901760e1800102561c9402e8b0b17d22ce45a2405d80ba070c0958725010604142358b3a8107505c041410586060174095808f00020354026871513360fcc4848af9127e484c31b86290c620f0c5a48b47020a21d446581470bfa2ff42db8b40828f4facb8f9267168104160e987250ea61c5444d8807103a22fc9f380590f060cac28e86130c2235ba02ec1c3000223b4889805d16162fa464d950480bb070c09580d500ba0414086c99b17cd041602e812b11de1c9408283f3167e04345a0851907522d1a086c71d00022be428f87cf168d041609581c300022c0459d8be30d1a0aec38e810d03862f8c3b383c100022c044c9812b11da46dc477889111e2202c94387250e2a2f942b88a9f25e22ff45f5874f08d2067202ec12b11da444c8db88ef112223c440592870386000439280d50e2a051c082805d13262c0459d8be517c61a3415d8571153e4bc45fe876717d61d3c23483c1033b074c3358613221a0e2c02c841f1b190176889800100b9051e14f8be6820b04ac476911300021c940a3805daa0a017458281050955051e0e1800116022f8c38e810d8a3e1f3c5f5408f838622f40868571033a023a086c1c308be1d9c1e0800115ca07b46a08303048a051c08641f38b6e0612086c1c303da35041818383025622f40008ae501aa2134392804d0e2a5e9c48483b70c6216dc5d88bb722c614644d5810d024507b609581c300022b9406a884d08be1d9c1e087250ea61c543a788cb1192207487f89090c6207b418181d70f062eda0f6c04d1752253c46c85b72fe5070e0ad804c825704ac61e819d8b6e0132095c04d02b62fd418180d51896315c38a87290256306c45791628257035462585190e5201340ad8bf500022c5c09587a7163e10bc0918c608257557c61640d58b620132047cbe503ae2ec2026c08f156e035409583c1009a059c62b820917d1013606a808f1842481409583c101aa023c0268ab6825703540478767184103560478c2103ce314404780d502560f7461080a50e3a5ff429c85372952149429181c30f2646340d49569033a271a0e1c69d18420f7438e87592ef61dcc32a412b811e308405280d50386000438e812a838760fc410412b922e14e206ac08f184259dc1ee80a50e3a557c14186790eb21e2c3c78654815702ac8ae408f81aa16d404740a59af207d48eb408f811e307404787291132070c38a874f11920d5c39487150636029407e40e586060f0c12283b0814b04ac02f8be2811f039439481c3011e1c542b8874f11920294b3b83c101aa018418d800105060f7407e812b16021b945f5412b8eaa07b2072c0a52cee0f040e18251011d029607281c3011e035435187150256302c00084f9160e30cc30581d330161fa461a8687014a2d02095c71d0386023c06a80610d460d1c38a831b0eb215c4394874f11a2234c94387ad0256172c0f981ab2b1a563c28a90eb0f2615a456c8a4e83e742743c990892126138c0be8eb6825713e40008b0319ce3042072c71d0386023c06a8061068e1c5418d8759073a07cc07285710e521d3c84e88d30f161e4c3d68b8f21123dc40bd8117148e172a072c6a318162ec400084f9160e16bc605871d185e096408590a1212a2f943c5879317a6039409541f3811e035403081f284a3000458386e5186507ceb3b955f0cf21c743ac878b0f1e0a0c1ee86548387023c06a80610e2a0c6c1c180010386061457f872903e609441419677055e0f041ee87550a320b245d4425186360614696892105cd07ce69b81c384a219e41ab80d50e7a00041bf808f00c20d1c38a831b0eb20bfcb0983c107ba0d5467b80fd0a7214dc28b842f03860c0c0f9869f081a095a0f9c4df15da1a1c4d483f11aca1ca43a288b303e61aa20e1cbe503862faa1aac31b01fa1c543aa8d39183a2c145f1872905910bfe000871d160a017c5f181c5838a308a128c35706360bfc38e889901fa09441aa42ff86ae00041bf808f0d460d1c06a82ff06aa15c43a48c0b185e) (ReplayFast.packedGroup 6 0x59c05a42238b42088a036c26506e100be3518056800f1d741348006805700ac017822480030004036428b80020a2a0d1c0010345077600081dc833f00040cf4359800262da0fbc00103ed02d600080b4827f000409f4357800235a21aac001172d0836000820c845f0004117434d800210d2199c00106650d1e0008e0086730004931432980022e6a193c001173d0c5e000944680d70004035430b80021d8a17fc0010c3d0b9e000851285cb00044c442d7800233f2164c001098d0aee00089ee856f000452b429f80022102149c0012f9d0a0e0008b5e84fb0004659427b800231e2137c00128cd099600092d884c3000496742598002493a12bc0010f45094600087a4848b000466d42338002317a113c00113d908760008b148423000460c4209800227c2100c001177d07ee0008bce83eb00045a741f18002323a0f6c0011999079e0008c0083c300045b741df8002334a0edc00117a907260008c66838f000466241c5800233a20e1c00119d506c60008bf2833b000463a4181800231b20acc00107cd055e0008b8281db000466840bd800230aa049c3170069015e00087a8805319dc01480570ca2217202bc3df03c619dc18380930ebe4d74228805702d5024e1ef809316b1013e37c804f06d9024e000809300521e8c1ef81e30cee0c6c1a1839901da106405f80bd1e5e378c1b28f8702ae5ae4a2885f103025c320abcf871e5e28acb8684e307a103b65fc896b01da330205ec307001a106405f96c719e6378c05e83588127000401487a307be19dc3a08b590732024c1528619166e1b32049c00116b21e8c23c92cb039500a61ef84af24ae1a443ad81e313ce00a413e8733012613a4463402982ea078c33b91a10052014c5e440938d221d6c33b80570125052e0008c54828f00046244145800231c2095c2d70d4904a635a86c1013d042e187840106ed04162d08711027a5eea065c00124c1030600088aa815300045138c74814b0004100408f80020b92043c001187501be1038aca80c7000466f405f80021e94043405d987a2ec41f78be480430bd406540058e4a14642b88d12800300142da8000800b0084031834c800300840008005160a042c57d402180be018c0108c1d0b6a30b2010c00500be018c010800916ea16d40374021811e01743ac80c118de31446228c372dfe1cec28f8707182a17345dd802117dd023e38e83292ed201ba02fc0630efe02a40478005014a017c38e876707c62dd45b485b70209017e002805d16e6307c61396ff00be3022052c77f0149023e3bf8c21011e042e1f18766820b041400e80051b12221410e83c10b3e584c5b840a980c6042c34286650ea6017409496ff0012307c604848f038e13e408f88691142603cbf38261015104a6002877f16ea2dcc5bd871d0ece2e0400c932d11ad042e6108009011d041602e800516ed03f62db801c81eb0bd40a240c58bfa3442052c05d03f5018e031808f184200241948c5080c70014052806316e50296bff80a480bf017402f8c2d08be2f8c0d8890b1561029603180a52dfe30a461389211811029602e8c1e80c7001402e806304660ca45bb4063800a018c062806f03ce2dfc0528b8116f615c4394930f12ad0316b7f8009065230546378c5b25e2221c6358877112215c409a943d0e262ff436b8c6280c71cbc38e80050a8200040318c8b11164bc44d596132dfe0f041ee8afb16d21e1412288ed22260eba031c00500c6031459783f307fa0c9c5b440c587d20024194905b0189018e3bf871d0a82018c22692f1110e222c43b982d0e5e23cc8f8877f000a030433990fd240a2e041e08bc516d250f44ff8b7d089243ec5b140638d421dfc00287590cf25bfc24a8203013e018c225825300a60d6c0ab803481ab2b5414940c1800a2dfa056c40926b902a6bbc8c22811f00145bc408d83e2076a031c06301e9020e0468bba80c7018c037c005170901762d780050b62059c0a58b8516d2362402e8b7280c70fd45b4405d800a1d9c1e085b10296059c0008b81013a2bec5c28b690eea610202cc9f918950136006806f2695006e2d0982f11b65eec36e86df27a6164a002c01b000a3172010c10b001d001600d80051851003e2dc801c800b01342dc801b00ba311c38d85cf00022c4c02c83c3074e00841a1804d06360074002800f18710176000801b1626016412283c3004201342d9801d11d220ec614871d0a42051a02cc31b00420d0c1ce804d0002006c5898bf10672059c6238c5d03a60164031805d05a6006c18d81c92a2a5cdc1f0845480c7006c19c8bf102ce311c02c804d00020c6c03195612a2a48bcb7983e1174641e2031c01b06722fc40b38c4700b200045898c5d03a60c6c0108343073a017616b8efe80b3314c2cf8c172cee30a2010c04d00362ef40108bf1067259c432490fd1851008600d8bbd009a0004589875918ba00842fe959109fa0fa46ea861d03be1152010c00100362c4c62e81d30cd609141e18303177a01344f48c5300ba4f9cac884fd114625bc452885707d2089c40688b71baa016463584550b06527427d802118c90176000801b1626317412283c3060627a41d881d30cd61c6c12283c3060620f441d92871016207c886878900b21e0c195846f044e160a026c01b00ba01340418c5d00362ef400e8c6518e6000458980630606))) (q (ReplayFast.packedGroup 6 0x4ce05a838c820f0f7c112407187a601c2051c711033d0226203821881070ff40c3407f8cea0b7a005c0cd0615000e613800b17de000c04483d50105000e0058133030231bc5bf8bef0e320db40838c5111c6238447287ad034a0f6458880a300062d2c00bc0570785000e405928717760c040c080030b421c644f0808904864f8c1288c5b0de24f9c501878900fe08a42378381002e3632128c181000604cc637808919f610720d2c0890105041e044800303021db43b585a107b5002e099810716fe002c63741078112000c0c08303020e18bc31683db0b4209e2083c181000602249e288db23b644a457e8c5080170224005808307be1d6c383873d0006060402b81312ef6230c1eb83e9020e03d2041c0570029002e001800b074e02240bb81811776020c182938d18a102260018181078206941d383c5184e0e8c09f800d18b65a8c60a867d016202240ba81ab18a2168412888950b8e17242b784f309360bca0d2c003030206942d08c50834b06945f7836d18a21074128887500162eec0018aa518d509460c087ab269a316a0d2cc6f0267002c099800303022fbc4c08c508267000c0c08133034a002c9ec921307c106965dd800b000606049f2813391da1eac0d28c5081fb1d44888953b11b5002e07e801d0b72002a051c065030100c62d083c50709002e61b81810eca314400181810b424d0c6374003879e30dc05183e300060d0c1e78c45184e00c41e6817723a614843ae811700ae020c0998f87001a1e5c00540a387c6000c1a183cf079a05dc12883dd159a105c16c403186ce0f8c1888c2718d60f3c001834303020944556883307ba028c08b85a500623e6a1f1c1671889028e63580a300050f7663583cf00062ffc1c38cc6879b0c4400e42d98686045c8e98f86813b476420c4003988a16c46138bbb0b5e31bc04e818105b230540b3800317de4fcc1d1883885b3314463781810cda16941ee8c6b0e2228841e682d907c3318c2948b4a87bb06049f98a2118d50f6e0c0866719b10f5e6708180879f16a462243cd830254ac3b443c3819a470a1dfc51925f90eee392872f18710ee68ea957118150edec5291c0876b379477b43b1a87e05121d7c0650ed10eb634a875f288a086417686c10e110ea617390a0874b58641e840d781ae0f32160cebf05820c8475c902b0542413a19cc33903610e8e1e38b108743015c021439f8e8217d2193c32718410e6e1e3853280ef01dc9e343998f0e466c60441b98cda16940dc40d1911a239c068439780ae03d42b8802080eb00240524071849e1d7c227807503c601c20ecc309001a1d7c6e781d90e0e147cb308538856f0adc2d185a517410bc61789246872b00342908cf529d2279c23b858887274bb460f43918eb6003439e8654844b148c292822500a50e3e0048234871b04fc5bb438b82e62d621c2c13d281d0df6389860107190d2e36d862a86570c1c3ad800d1b5615a41be429da5724c2c09a429b869623b41e29435243e442a03fc1d310ae207c9f3910d0f060cac115846f1add01e61c2807f17021a8c0a280cf00ae0b4c8ef8c170712007c471815b169a1a1c33082d31c2a0d4c14d829d208e3b5cad6834100f10e262d1838582ce311a03fc145019e0b4c8ef800902ce311c13d8385231201fa1c2d34d196d033e35180ce86e746dc3d580d0801710dc0b2800a86db015c0bf43659fea605486342139b3a052a0ffc1ff00fa32b20bfc40324a504ce1ce8bbb11760f6a066c0cd2ee61e5c39c80cd189e1cf462986ff27f62c2c09983d5180e2de4c058c4c82671ce40668c4f0e7a2ed40bb83650e761bfcb9b83bf23a60dcc5a240cd819a1cf41b6813306ca084c39e8aff0b721cf439d86ff070a0e241e097370f161e5c86291d31f2e05ec0bf8ff113623b4a1c4c73d0e720e241ea8bbd04022ee45b1911111c64a1cbbf8bb687131e2c00a43858e7a2a8a109c571177904ce066873d0402059c3c585b9019a1cec030873d17764e2c5b387390eb6574c3cb8aa307a2138c3698a230cea012c2d285a11785033e02b802080270f5400940cd8f160e1439d80cd019e16843fb40cf8b02366a066c73b0dfa1bbc06683890a71033639e813307aa0e743c58797070a1ce439d80cf019a16942d0838b04262d9ca54438b8e7a0f541ce878b0f2a0d943ad825502de056c0b387e5055e3ddcbfd811709822b1a099c78b0f2e1cf439c873b0dfa1bfcb9b935d2ab25ee410a80cd02660e74b6b93812dbe056c0b3930d12ee0b9455090f4871333d46c7438582b61cf439d91d3070a1e2c3cb83650e7a1ce437f80cd226628741ab8f77022e00721c2c78b0f2e1cf437f839d2dae44d49a583d52e6e004c0364377a5924c221bac57102890dcebf88f5a86e316bc0a343658e7a1ce439d86ff186a30e41b68b0706ca2d04b9b83d5030a2dd4c058c3286cb0d9439d836d160e30e43888739186a1cf45d8837107822b4447188a90e6a30ca1b8c73b06da0d9414c80f5160e1cf43c5801507922dd4078801286db1bfc1ec879726b907e630186612f5621cc0fc88a913ee23442de8c9286cb1cec04340f580ae03d2165c6490c8e1914a4e86b129b1013e3b592b90e322db2003c75d0d2a19dc2ea824b05d233044ec84a3094a1364165804f082e081c003435f8b4225d21adc257002909a6522820084cb) (q (ReplayFast.packedGroup 6 0xe40b383d903460e4c46d90ff0386024407d41c380d60e4c470889111c621a41c09057014201b43a685fd06c613ccb8a8c1e834708d460440ed81da067208fc03904420f6412790a1029e085a076c29105c2059c0768c4a80f3275400e403982ce002c03c8c4b046a00e4148800b00f2306c076d2ed0b46026e46d91db23a901e601c823500f2305c1c4816704ea311a03cc039052203b403c815b003a0f6482b816707fe059c34280390cc2082c441407980720f6403c809b07d2056ca8c8167007e0a8a04dc07900720a442b188ed0f564bb49ca809a80f300e4148823500f203b62b188ed0f565eec0b3820a80f30f641f4815b2a322a5201cc0390016067201cc23504220f6411a835f02ce01e433180ed03da123c01c83e9023e0a7c1a4411f8c16091201cc1ed0e4a1c541ec815b2a3200740ed838307f600e449b9353038e17f430193eb034503b61ec823502ce01e408f815b2a3200741a688f111da22848db95071a4e182c076411f87b208d40b3807907d25f8408f859f01d9047e34283d9046a059c03c825d028d01e600581c303be07c46298685091e167c33184f92646047c61c88691142603ca8397e7014217f4169807909ee0a341f582c905864eb21afc1571702002c11a835f02ce0adc69488db21fe158c5c2435f80160f641f4815b2a3200745c283fb16c50b8611a8c1a841708d41734091861e4fec1f483d920ae1dfc048815b27b2007201ec00d041600f20e7c42f0319028e5bd8235014600bc09980148147197c5c0860b014602c41e0835f263a177c21781cf09961f2427982d3082a22d43d582e086bf0f0432f885711c20b863b5815683c31c4438a81e0851b4f44146834105c10d5e20c841706d6101219fc21f10c10b667fa8f9b02f6431a157c2d51601081e0ca920883e7002c013412987be0c1c0f1833e80a7081c02981291ab50616211878c81c3086410140ad81e2004a049cc4b17ce34945d9406d80da16bc1578093015901b6b5583570522301c03680e1030a09946d1835f055d06164a8854a80db5aac0368de1180e095c1ab8291030a551c1578167016a2ba420b883905b235045b040e184ae16a4157800301c2301a036d6ab0b620abc1ab8291180e551c0f9400380da000a202cc950005002e351800a80bf1a8c02f43ad875a000a010c6a300410b2e16580028027004c00142f185e2000a003c007000504a60948002805300a4001436386c6000a06ac0d500050d1635183448047008c0014047808e000a145c6a30515039e073800284ff09fc00140998132000a1b7c36f00050b8e1718002829b053400141318d4604c20eec6a303b90fe623d8002804f009c00143f78e4e000a1f9cd9f000503ee07d800287df330400141998332000a1f3c84b00050f96516800287c7320400143e19f66000a1b4c36900050f76bfc800287b71a8c5e943d79052000a1e9cb57000501fe03f8002879f1e8400143cd8f7e000a1dbd7c100050a96152800287472c7c00140c38186000a102c20500050e864c88002872f1bec001438fb0ce000a1c6d85700050e164b5800287032fe400142f985f2000a1b9d021000509c6138800286db5d1c0014367ae82000a1a7d44300050c5635196908623175c001430b8baa000a180d69700050bee2e9800285eb4b2c00142f3a4be000a176d2c100050bae91a800285d3186c00142e58c32000a16fc2ed00050b6e364800285af1b1400142978d86000a13cc6c10005094635f8002849b1af400142438d26000a112c6910005088633b8002843319d400141f98d460bd20ecc6a305f506ce1748002834b1444001419f8a1e000a0cac50b0005061e175800282ff1b44001412f8d9a000a082c6d5000503860708d98812716d404940e181c2041446d91db1a4d0416adb835681eb13d421884b4815b16d41ab8185015a301c2d0821b020902b60c283571bc2301c1b98875015a2e045528b62815b168409e93a08127024c1ab8185015a2e045b1871101ea36640978de1180e168455288750f5608d49d98afa825f0d5c0568b810e22301caa381058b725aaa07ad2e906ad02b604983570e3202b411a92e91b3102b61ab83c916260e0c134409386ae04fc1e28d4080db2644a2180a480c34f945d6405787aa076200bc3150125002e2d780170016015c5a181f5167a5a8c5a34057802e015c030824d00060bd4036802107421c4416d97bb11c2239444887ad1a3e16d407a40618016000c02b83c30b5e0b941c782f505ae0e82016c15f2ab2058c01a80cd0059002e02b800b015a000c2da8061053203342d785b90d3a192cbbd93f707d20e74082804328163264a4f812f2962182455b8c07076d04161ce8061053201e400e810502960d5c3678086820b0b9c38897bb020a23846188bb516f2209c5ca41058e225eec47088db23b604140bf859c820b2ec40828bb282ff2244388872b03f21fec1a7400b815a000c2da80610532033c005804305aa0b6cae7817f072e0e74aa18afe815b000c05680cd0b9a16d403082990b725dec2018561019e03d4005801d00860b5416d8b9315fd02b618485b500060a6492b83d32696096c05691d32f3a06540b3869d0c960b9c0c394272dae5a4489a95f72de606ca0c3c00324ae033418483d304b65e7445c85f7052e19fc87c41818b42088203fc49500fd) (ReplayFast.packedGroup 6 0x16d460b8c0b0e222b7c992402d842201543af807d003a02540308969005a2c0c59e968916e20f5460483950e0e0b9c60682d1141d018602a8095005a5964294808911b643fc0c8402d8efe095c04a807b00aa0844056802d012e236c87f807d00c2007204bca2901e102560118054811308441488211005a2b44581407d82b6015203dc05502b601540b3801d04221a146068089175a01f459e896927b20e6403d88ec811308446088717003a0c644b688ed04f601ee3d5807a80fb084460887170cc21a1402a90570a520f04b248c1280f70024108866100aa008c01680f080ab08445f08c170e2201541fa801d00f6303c1fa801d0422551c59a407b8b6e302a02ac21117c2015414d834300fa01ec5c48b81171a502447888ef250e22a444880890aea2e2c33388030bce4c14155931d028220ba044c07b04222f8414d807d171a2e04a0488ef112204d45c5407b98120154006821117c20a6c03d8c0b06861dfc38382571a96022404b8d67024a57949bc407d84222f8402a829b00f6302c3bf8c0900fa1c1c12b8de3013a02260bb8127135901f603d8c0b04222f8414d82110b5216dc5c382b705ba007203dc05504222f8414d872f0f0a303c477889100f62e041488bfd2a8e17f45c3816102ca02544018b8a80f701541088be10e5e1e1460788ef1122305c38888f706fe2d641e0883880ab2eb45f08387182d012600e83d1032a0b8a01bc3bd05f500d60ad8316805b2dc45708210802f0c5c005802d02b6058c01a89b101c6593cb9b827f09d213b40e091e30e16005c198842c806b0c5c005815f006a0f0c12a808904f2026201ac02d062e056c4c298b1006a00dc0364035805a0c5c0ad95bf006a2be4016831702b6261410985af15f62c2410e85a1025655841604035805a0c5c0ad8985316216bc01a8037880603642da9652806b05b418b815b130a56fc01a801d025a09a408f80b9016e00dc7b28e55209e3c3408a811305ce04242539468806f099c13182a11c96558472940359c46099c753402d862e056c00e83170016033411285af022e1e6c016905704fe0e7403683ad055a0b9c7e1908b02f63dca016c317022e5564066800b044a1e6c00e82130b6a00d41ce806d005a474c10a817900aa00dc13440358b6a058c0af9559006a033400582250f360c3cb3888cf009201f44188cf32b1e01ea03ec15f02c6002c112940103fe01f41898175032a02ca03dc07b0129047e59781f507922be2024c4db009211642f983d2822f0c5c201806d073a0ef40b1800b04260894a24829302ea0decbfd405f8016561c011805f03ba353401040338eb61a7c268402b806600aa01ec03d2be5043e12b812e811762c404540fb97d206dc5a240f185221daa076c00d0a7901de03b84ae81cf0c2c27482ea80530c1c01483df23c101ee16b82550e7a267423e807b123208fc3de40d78b6a1cf434e875b092a07cc0ca82fb04320e5c1d1836d087a56b41ee88cd040a035c0bf807b12320b1c3de40d7b09a333a06ac5190e520c14118811707da1664412887506a1034ebba8b76814f05146298c470b42002c053809b067d029e0058bf0813701ac0048c2881231a0c2e88663091e13e4693888910d222841a997e5301e5f9c35382470492181ca91407185221db2028c2e905ca0142035c3c50265015612880e6809b52a429b878d08464dfa01cc2570749008e01c83d9049e008c0059671044203c412d804d0025008e01c815b003a059c12783d922e6057c0358055013636b401180b102da05a40f1828901220afcad64023849e0f6401c917302be056c04d8dad0636097c1d38055005e00541e588450f86210c3ea806b0046007467780a7314a01c407880ef20ae0762053c0150086035c71984d31c79026e01c83d913bd01c66ac80a704ed015601c824f07b2057c3af822100aa270c138405587b200e4127806b02c6059c0ad9173001a057c3af80552d3a0a3c038842b079901561ec803902be1d7c82b830b04b60152035c2a70071008e01c8163049e0f648b9815f00465a74078825b006a01ac1c0802f094e0bf422b973d2e620732035c03902c6057c1ec802304b603c4127917302b60c244d184a706361d7c1d3825f131605a411b94272cc20a246bd8271027600740178315002a0f2c42187d5021e0ed42d38aaa8047129c01c815b003a058c0b3824f07b2057c82b807113ce5004094802302da56b40b4828900d60246017827b13a901ae3af8270804700e40b1807107b20bf41ec803902c601c4253816702b6093c8b9815f0ebe05ac6da842b004600bc1ed8d6c8047093c3af8221004603546b6403980d6093c1ec9671073a01b401c8221046a057c04880998ebe0a4caac82708123059c1d4406b84ae056c048806b0072059c12783d905e2088411a875f0136026402d80ed00da0b9c2dd8ed70a8203ec08f90ef01a6061415281c108c215f47fa860921ea050ca5e86ae830b1d0c042857f024214dc0c2937c823f0b6c87c874921ea15fc19740fb8442093c3af83e681db059c11a83d901da5564173815b0072026c20d875f049e0f64178822101320074850811f06ba2752076c75f049e00e4110815f04e1026e11a83d9049e1d7c0d9838107de0c041fb8341080902460a28167046a0a4460b8c470712026c976406b985202f4076872500d6)))) (q (q (ReplayFast.packedGroup 6 0x8b49e284950b720074bba891b168600cc58440218b5e006460f401b97c600645f3836100aa198400c8be70012099402788db21fe5e942d78bf48033006c00c8be901160154148802f003e08d403c868500be198404b85b7003a02747fe954500421cb4177409d805e007c11a80550782415c0fc80cf023e010c1fe950105aa5a0c586409781160154148801f046a01e434280190cc2254410995448117002400c8c2080f3002c00c8c5680bf002c2c6815b0b75006600c801d02b6006400e801b00aa01e42dc8bf52a8e0cea00cc0550b42006c00c86350d0a017c04e8bf511b6476c2c881a680bf0064341868500aa002c02f8c690a525aaa00cc0550b42006404b805f0016561c0bb801f0ebe176c3308ff5011605b40b7888316b62c5a04bc01900aa168400f809d092a23943d685c909e64d1404e88db21fe05dc00d809706462fd204bc01b003201542d0809d11ca1eb42e484f302ee025c0048be2812f2c045b4831702b2025cc5881ef201e074c5f54097803e1254059401980aa006c00f81ab012e13cc2e18019092a028c5fa80b397c600249a2831702b204dc3e6401982ee01542d0858d003e1d7c005805f2b0e176c2dd80a3185a2c5c0048b8521ea0f2400c828a8147168413a409782ee01542c68661012e002c2dd80a311c6228435385fd27d619fa04bc0b3092206bc0d680550b42198404e88e311ca22843d686a70d56171423a82290036264c4c780550b42007c2538be31b1a002404b8b6905322fac378916c80f301e402a409d803601542d0809c8167028c02a85a126ed028e02a85a12b6e5eec0988c22813b5eec03cc13117c500fe00f80a315f5006e00d83a7007e16342dc958700ea0d5402a80c1185a086c818403f803616e400f8495074e163402a8661007e16841aa934518ae002405184f30d0a01ac692844510562ed45a286152b9500fe00d85b92b0e007c02a8661007e315c61080090146386422285db168900fe00d85b92b0e0e9c03c85b900aa00fc2db8c1d26861c5c6114079803e01546578096807f015461680090129006e00f84950b1a015400e803f00120d5413a80790036088c6168b3f00662c1203cc03f0012308201fc055074e01ac0488b79003e125402a801d01220c0c38c83a7003e221407d839b18ae00cc585401f80aa00b401f800b0166002403c801f013a01ac67f8b78813b007c01f800b17d1007e016805500f2168c0598009007e002c05b8b69013a007a05bc055005a01e42d180b3001200fc005806b10c2236c8ed8d6a80f301e461f803f0b72007402a8079016608b438c800900162f9c504802d0b4a125c5a180b7176600bc46140b7a5de236c89483ed271d02ce03c8c1f007e00b402a8c210b6a13e444c9728812701b4166403f80aa02cc0498079005a00fc60f822d1612311c54b8c408167024c02a8c2d162e00245c28c73152e3182049c09300f2312c6168023001201545fa806b005a168c5c287190cc21dc446d91db2252029e31e8bf48127008c03c80550cc2029c0598b7717ce024c2228b43049602dc58d801c816f015433093c511b643fc47188a1088a2d0c342921d01ed02ce02a803f0059029e02a8079005a002401f8c1e81332fb49f58be480f3026403c85af1859026603c8063005a30842d48c1d020230a203cc5a900aa026461880790b5e561a03cc02d0b4a21c40c185b12bd653bc271807881330024132802d00aa198404c85af2b0e315c137887109f207f426d81830ade57ac57840998e5e059c02a86850012099433085b1003a551436f871913a22da202ac0bd01321dfc0058055005e0514004807502ae1c5411982bb0c16029c100806d0e56073c19240a7828a0264005802f0012055c0d888c303ea16d404380a7003a0b141b840a78b7202660a2819d017a00240ab871502965e9c47892871142029ca83802d04660aec04c40a7816615040a285fd0c06029c0e440b38296021c0a2819d0ae2108411940a7a7d6021a04cc00902ae17749f3842f031a087204bc0a70782025c04c40a78b42002404c80a3003e236c87f805f014e0a2c04a97a5306e0ca42db80f8814f168400480990146007c02f802f027a00542da8328812f19f405884a70b42029ca4681770b72561c04b40a78b42218446d90ff11c6228404c800900be19842c6801d01222cec34393d9013a00b4058867d291a13cc3538beb0c16029c04a409d91b6476c2d091d48133002402f85a102b20c5c0fc809116760abc82f405f8b42017a04bc4e30fe502561ac85a118c228d446d91db17ea44a457e40918b42087c15a4089a426072203ec0dd02e901560ce85af00aa16e400e85b5005a198c0a5807d081a07d40a3807b03621a1c107407d805a16d402a85b90296051c00e807b036222244468091017a228491081c90012055c18193d503ea4ec4a4e82d3018901ee04392f1028d01562d781470b6a021c100800f036203540a2402d842200b402a800e805b00b460d406184562f4202ac05517c201f4606807b00d6018460782e7067d01f601685af183501ee1548061805a306c02a8be10b5e303c60682e700f62cf4c1788db00c101ee0168c1b0b5e0b9c606805517c2303c3ad822316060c2c246921b11162394030d5b7182101566078055005a306c2d78c0c80ab01540118b0280ab19bc2d0802d1836) (q (ReplayFast.packedGroup 6 0x184000802702ce2fa462b801d07ea052c0058257000e459458540278002009c033801d005200cc5bc8c2102ce53a420c8165059e574c0648038806700045a28c5700ce00740148c31010623b488983fd0296009c9ed803182ce2fa2014c5a9004f000412b800b0296011c61f8c57168a4f648cd82f90059005e0b9836c80030004629802700d6017c3948541000200c400585af002e2ed40a58b79187e00cc388851925d200b406b834f07462fa458581531899005e00085af187e01ac00e805f000203545f480170e22017c28c80270002008c5858b7901fa0004be840278002052c388806b00be15040008031001608943ad805525d200b4013806f176a1cf40198029095e0cac929805306da02ac17d406f80161c4402f806b003a0154974802d004e1ca4000823117d101ae0008067801601860bb804680bf0004be9405580025e2200bc0010295003e2d297bf272900060078017005a16bc17380010b6a30bc61c939511b6476c1dc4017801e000400585af069e0e8c21785b5185e30cc58385a10de2088c5ba802717c9003e03080018002002c00b8bf100aa00b42d78c47028a0d3c007401780aa00b4000800b0b5e311c0a2875b0046009c5898b81002e034440682fb06da317412081d480ab00040a285af188e4bc444588e52b6e3172007c223162500060078001304501062d281fc801f1c4c00085710e5216bc0a38667008200b4173939514d623842fe860110ee224462188f72e660dfc224800e808300042d781470cce1c4c2b88729008217f464988cb0f561dac02a801e808300042d7857100be310c020973280ab002c01385af00a9017e00585af028e017c14e4041800200c42d781470cce1c4c2b887290892010464988d11196232494387ab10de4c743b58547085e007c28b80ec8083000400585af028e199c38985710e5201043a788cb0f561dac02fc01f004e01561a78a62808300c40058219000216bc0a386670e2608943ad837f00aa21d43d5876b0782007c04f8040803f051c00f8a0900462f9a02ac37f089215c4394800f8a8e153428b800f022200042d781470cce15c42a0817703760cdc25788311686034c033400180021c44974802d0b42002c56f88e5069e0eba000c5b900aa00742b887290a82002c1008001272203541df8875036200b440e8023004e087400b815711b208ca02ac5190ae21ca42a08031001616bc019806b043a015403d802d0432065406b948d046648240d880af085e10f409181570396347202ac00b0a8215c4035821d044a00ccba5873d003a1ca4018875b110e223443b8891244247ec08880550362039402f815707e212bc195805303e9015601880771062055c1bf805480bf002c10e822500665d2c39e80310eb60e9c0728157095e0cac029805e80d7002c2d78033003a00c43ad80290046039c03a8066806300c405e40618b6a021a018cc210b6a16e444c8c9f00de008c00585af1b6200746148be3137226f460e871100d6035401892e907be01840168367167d01be2d78c1f00de002c2da8079011600b401385af1b6201c409e8c1c811730a49758c1c80f3327c005806f019a005c01385cd0a2e00b4939888b11ca4e54614406f8b5e030460f809117c5005e1e0801680ab1c543a7404f8832105c0ac806f03d2343a010c4cb004100fe322864d025d00ce207801d081a100c2d783e9007e013c019805500ce01d40a38b7716865a043338c4080eb01ac0438157058a07d2035c06b0301019e13081b117ce2da45f281e10b4204f428c872915be01c41a588d310ca0c743a74055801616bc201840f081a013c019803f0e7a08943ad83e900aa017c0d88be716022f9438885a1027a4eca02fc5af009e017c033808703ea01d4389823280eb0d0c1138209003a0c6c00582250b5e0184173821907210186394982f112623242e285c70e9e2ff4239806080cf088c38885a1160e2b7c47283ae80bf1cf43ad87b90a2e0c1c2d78147161230bc3888729075621d446585470a921d3c5fe844902220dfc2fe833d16d60de202ac00d0016088432a404f803a05146238b4d17e2314c2d0982f11b64d3462e403f8016013c0a28c4717e2314c1118899162600fc048404f801600cc2b8889917ca30bc043822303022c1c01fc02900d500ce00e800b17d2308461f814b168a30c41628b7900520d1c9fa82e705260be2017cbbd176215c45da40219ada00b200fc5fb028d006e0da81468033312c2d0819c8017006c0ad802f0036059c010801d003e006c005801900aa312c5848b77068a444447188db250e43fc18c8bb30a52310c68b8c408043006c00c80090fed007e011801b806616c402a801b003e008412f804f003a0fd402f803f00120f7c61080151846026c4478d4c80bf015400d8b1b003d00fe01f8b728043013c03a8b0500aa007c02780750d0a006c33083c71ffa30a200fc021003e00cc639805f26ca5aa4279842f00ce2d443438c9118c1019e00f803300be1d742ed405f8042013c03a8c2c809f0084ac34033804200646258685003601543308c4700660f147fe40338032311c02a822d0066238c1aa8d2880670064010884d16ee0c1c6258c4700aa1a1400d8661114200cc5318ffc80670064623801f00aa19841ef8c41197227f448f80671335008600c85af0036007c02a86610042) (ReplayFast.packedGroup 6 0x1c9402b803115fe25e45dc93e304d64fac047805d005e03d40e888f70372269caf14031820618542d88c352a8e310a012c00b000e000405197850e221dac46d90ff2812005400d815b014a0dcc01683e911c6202c7fe86890c6e163c183919515f22d245a0826d0e820f842b880a122e20cd40d48a4d0081006e0058373005a090c0118385076e0f7c13980f9079e16dc03380b6802b000400387110ed6238444880a306fe005447b85fd0036002c000800706e600b42d2824302e6020c0bb8193031e251200dc00700021c443b588e111220dfc4cb85750ae615bc00a85fd0e4a23dc46d90ff2812238c4348ffd0d125e1400d802506860e7403e8098804b002c1b9802d0b4a0fa4388802500860414279800f0972036cbe48993127e00ae4be87e713b50096005823b0c1203cc0cf804505b22c9a00dc3a712ce00742db8b41065a017200ac71103d6267c46586292a6100160058bfd0ae217f42e284f3020900060038005000216dc00a4001816a00040a340038016000a000c00b000202d400d800305cd006e005814500621c9400e80011c2a0b740d88023074208740168671091e353c0fa80930a5208cc0328601039100561ba8086800b00040ab80b5000a00740188007006a00542a985550aae05142128201004a00b400d8232804b002c12182ed06e6065424a807f0e6e08f427882b90e09006e2e78031028a1c940a3890b091e19a40d880230e3e08742008d4f03e9005600380150016069400d8608802b002c00280b5006a001c00a85671c2201fc17f90f4802b001405a8035002a0074003975109c6182200ac0050382052489a98b10002055c00e80b500620054862822f041a37443a1810a8037002c1218081034a03bc07180e921d60bb40cb8a4d005900560059135310a42747a18321002a05cc87a836d009a09ea002c0b900161504002802d003602f403183a1012d006e00580b50a8200140168495032a00c439781471916146443c85470892017c17c4005816a00c4003801b016a051c018800725e2222c479859f178e022434681f502b6185404b4001801602d401880010026001401f8025012e02a40638615005600b41738087028e2f1c34481c88057002c10c81950055009601f8005004a160419381a12189009601280b5000e00c401f83bb0f0a23b48db800500c601ec0164025801602d40038031007e0eec3c288ed236e0014000801300ea009401681f7036a079c02b81fa804b002c0ca81a1004900fe2db8005801600040098031003a08bc05a8007006a00fc002802d04320bb40ca849500a206c403b82dd060e1d0c1aa85c11c0a14d2028cd8300e23f5a01fc0b5028d00160058001002600c400e822f015a23b48db80c1000d00060058005003a00c4028808b029e262c1178151016a0dcc0d5800d000e00d405688f30f5a000427985c926f209ea000c00b000a02d401a805101160e3400e8031029e262c117814902a262c41b7803f079a051414280bb00021d0c029408b801653bc8d08104800b002c0288373016a001c0a382ff006206ac2db8087000a0512028c00b0062001c04581bf037a014411981c9028a0df405cc5b7010d022e00580b5028e00c400380b907d2322c445808b032a0c7c016898b018335ac0d840b9803a02d40a38007017200c411783fd282607d205cc0311916222c005816d1a4e02e205fc00b0566159c35c83f28117022c0a480be8117002c0e091a101c60bcc1f980350c8a15942af808a817f053c4c58053008e0c1c1c58d0f2e0259ec01040b5816a059c03b81b1017a00c40ab839519aa16c41e0827d039200741439212816b0c6c05a825f02ce029205ac21d0016088418d803102ce02d40d88303031607d412585d8815b00c49f280ac81730db401640ad8062484c3c293d928120714397828280cb001c05680650b420a443b488db21fe484c62c8b7d0a762c3a056c233043a055c340808880fb002c0564063801616c424a819507460be41b9843b0c2a59ac02f402b892a50a46d74009801600241a7802c8013002425382e68013002c004834f00c500261ef802b001a148467a853d29fe03fc0ae94e900121d7412185a906ee574c03e406781524b9c03392e919f61c6409f406780ce2f94019832909562d0205bc10d013d013e02c80190b420962000c001009d00660008018814f0004053409580020252059c001021d01260008048815700041ab40a980020ce2051c00106b5027e0008c4a813b0004054405d8002017204dc001017d025e00080ca80b3000402c409180023702047c00106190236000808c8117000414a40838002053203cc00106b101de000808e80eb0004199407180020a02037c001076501ae000884c80cf00045984061800216b202fc0011aa5015e00081d680ab000412b40538002105a023c001083100e60008c72806b00042dd4033800230f2018c001033900a60008b16804f00046164011804600d2003c0010016001c02381770b7600046108007187e315c005814b0022314ca04919b005a23b43d58027189a4ae41e08367068e015c10940118002315c005801117d20fd4023401187d2001c61f814b004e002c011941304262de40708cff0059001e0008c5700ce007400383f50061001e0a5800716f21c64132816717d20c0c0008c570296004462940078016))) (q (ReplayFast.packedGroup 5 0x28c13983cf012a027a002c00b001a003c00180091c32001405189e7013a0bd40cc81e5069e009c083811a800b05bc0048001000e003c1a1831b0782503c47287ad11c2224438880111f363d1c269970d0fa2012c3ee80050239004600580070002003c0b8836d005a0f04a0788db23b6000c008819b0039004670c81771a4e00f404f90f529d211dc03740098016000c00080070b4a0024016809d06da05c4051400f80c2000e0058015001e000c00880010782001c2d88013003600b410c82ed06e60654012801f14c6279c17a80b100e61332012c7250e2216849d740138e4a004c9d4806a802716c401240118016004c00840258e4a1c44035804f275d006e00587250002001c38892ef11b643fc3c0868d0b4a4424001801502b6349c2d88b4307f2298a001c00f0002001c001802d0b4a19b451083e9002f00741b282d909c6581c30440038016003c00a83c1000e0bb41b98195047a0db41a780030c1202bc01d8284801f0004003800f002e05b473a401780161694016816d06d9003e050800b00021c44003836d005a4bbc47287ad0cda16940d58f47001e171c51084f30ae2062400e83fb002e3e6c6c8811c802f02fcb2940158016028c3928001000e0054314866d0f0200b44778373032a22442fe8c930ade005c3044015814605bc00580150002001c388876b11c22244bc2801b0bfa2ff40128b4105f216a4016885b1685009600587110ed6238444885fd17fa236c87f940907d23ff43448025003a056c06382eb014a00c42db805c804b002c39287110ed6238444885fd192615bc5fe88db21fe502447188691ffa1a24bc2817712ce2c8c012802d04320bb4103820305be01cc0488be502420552012c5fd192615bc304800b0b4a17f464985750ae61c4427982db001e12e402181af2f9200ac4c9401b8016005400080070e221dac46d90ff28120fa447088771ffa1a24bc2872506e600b42d2801b003a0b640888025005e15bc034402f8016000438880070ed6236c87f896706e600b4a0483e911c222447fe86890486265c02084f310b602cc017806d00fa2ba2017c00b05962fb40b38c42804b002c1218b49011a4fac1cf8b410892124a00dc00b0002001c1b9802d0b4a1c443b588db21fe50241f488e11122238c43497850e4a006c1698105071e13cc68c800f008212e449f80db134e15ccbe4401b801600040ad8373005a1c443b588db21fe50247fe8689004a006c5f693eb293a16c402c813900b9006e0058001000e0094063805b01461c443b588db21fe502400a801b02b6029418d8373005a169447287ad11c22244471880b10d23ff434486350c6e) (q (ReplayFast.packedGroup 4 0xf8c15c8019014a005c21c94e88033001c2239731010a070430440158016127c121875d10460af4c2780fe8027002c007800502ba059c24f875d061613cc14b83d700e200140ae801d02ce0004004802d0cda001c006800307623b5c863817d11b9003e0058005093e1d74185800f09e600140b385a900020024016866d000e00340018013076222640fe401389e600460008005001200b43368007001a000c1d880a501d607f2007c00b000a002424f875d0616003c21780070002003408285fd0472010c73a86e10232406a007c00b19c606a406140098016090c004400d8016090c2d2802d00130c4417683a306da0be4158825330a203fa002c0030002001c00285a1188d00160018001000e311c01c8005005a466c97392130f0231943468b4d001230e4aa3871718b9002601c85b723b200744088bbc800b002c1b985fd07460bdc62e4003800a059c0018005004600a40008711000e027c00c93b311ca002456f80328013000c002802300520004388800700324ecc46d91db013e16dc00491d500590026005800500461d7c10c82ed092a0e5c06f95bf006e0122002c00b0006090c0008007000a029400482ed076e17f4388802d25de23844488bfd11b644a48ed85a500f200cc05385a9013d00260058003000a01e40008007014a) (ReplayFast.packedGroup 2 0x154001800700020014006815d02ce026c02390c68007002c0028009000e0004006849f0eba0c2c007816702ba0594001801109e6002c00e80212dc651140b683e506d202ac4ea4003800630a2007c00b000a127c3ae830b0012001c000800d02ce0574007818705be004c00a824d0352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38834 : (runProg 6 (evenMask 217) (s38834,get4 s38834 0) p38834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h42 h64 h74 h77 h78 h96 h103 h110 h111 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38834 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7506,(R u1 Z4 1)⟩,⟨Z942,Z4484,Z942,Z942⟩,⟨Z1590,Z5557,Z1590,Z1590⟩,⟨Z2668,Z6668,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z170 68),Z3732,(R Z7693 u110 110),(R u68 Z170 68)⟩,⟨Z1116,(R Z4700 u124 124),Z1116,Z1116⟩,⟨(R u68 Z1859 68),(R (R Z5669 u42 42) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R (R Z6897 u74 74) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4072 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z5102 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2053 u39 39),Z5998,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2939 121),(R Z7093 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),Z4322,(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨Z1397,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1397,Z1397⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6346 u64 64),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7259,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3568,Z7568,(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z4566 u42 42) u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5610 u32 32) u42 42) u96 96) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2715 u114 114),Z6719,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z228,Z3778,(R (R Z7729 u64 64) u110 110),Z228⟩,⟨Z1135,Z4951,Z1135,Z1135⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5762 u42 42) u114 114),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6945 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z529,(R Z4150 u42 42),Z529,Z529⟩,⟨Z1300,(R (R Z5150 u42 42) u112 112),Z1300,Z1300⟩,⟨(R u121 Z2115 121),Z6070,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2982 121),(R Z7131 u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u111 (R u77 Z747 77) 111),Z4388,(R u111 (R u77 Z747 77) 111),(R u111 (R u77 Z747 77) 111)⟩,⟨(R Z1444 u124 124),(R Z5390 u112 112),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2351,Z6422,Z2351,Z2351⟩,⟨(R (R Z3312 u96 96) u124 124),Z7401,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,(R Z7622 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4620,Z1023,Z1023⟩,⟨(R Z1761 u114 114),(R (R (R Z5626 u32 32) u96 96) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2737 117),Z6782,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z306 u39 39),Z3837,(R Z7786 u64 64),(R Z306 u39 39)⟩,⟨Z1169,(R (R Z4989 u32 32) u96 96),Z1169,Z1169⟩,⟨Z1962,(R (R Z5787 u42 42) u124 124),Z1962,Z1962⟩,⟨Z2900,(R Z7000 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4204 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1340 u74 74),(R (R Z5238 u32 32) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2189,(R Z6142 u74 74),Z2189,Z2189⟩,⟨(R u121 Z3040 121),(R Z7165 u74 74),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4433 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1500,(R (R Z5442 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2469,Z6494,Z2469,Z2469⟩,⟨Z3375,Z7438,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3649,Z7650,(R u4 Z153 4)⟩,⟨Z1079,(R Z4660 u112 112),Z1079,Z1079⟩,⟨Z1818,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1818,Z1818⟩,⟨(R u53 Z2755 53),Z6827,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3876,(R Z7828 u110 110),(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),(R Z5029 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 (R u103 Z2011 103) 111),(R Z5849 u112 112),(R u111 (R u103 Z2011 103) 111),(R u111 (R u103 Z2011 103) 111)⟩,⟨(R u57 Z2920 57),(R Z7047 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z4266,(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨Z1375,Z5313,Z1375,Z1375⟩,⟨(R u111 Z2228 111),(R Z6218 u110 110),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3158,Z7225,Z3158,Z3158⟩⟩,⟨⟨Z892,(R (R Z4455 u32 32) u96 96),Z892,Z892⟩,⟨Z1544,(R (R Z5509 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2585,Z6594,Z2585,Z2585⟩,⟨Z3425,Z7472,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3530,(R Z7518 u110 110),(R u1 Z8 1)⟩,⟨Z958,Z4494,Z958,Z958⟩,⟨Z1595,(R (R (R Z5588 u32 32) u42 42) u96 96),Z1595,Z1595⟩,⟨Z2674,(R Z6674 u110 110),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z174 68),Z3738,Z7700,(R u68 Z174 68)⟩,⟨Z1121,(R Z4722 u124 124),Z1121,Z1121⟩,⟨(R u68 Z1864 68),Z5698,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),Z6905,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4100 u114 114),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1268 121),(R (R Z5119 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2057 103),(R Z6014 u110 110),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2943 121),(R Z7105 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u111 (R u77 Z735 77) 111),Z4350,(R u111 (R u77 Z735 77) 111),(R u111 (R u77 Z735 77) 111)⟩,⟨Z1409,(R Z5356 u112 112),Z1409,Z1409⟩,⟨(R (R Z2293 u112 112) u124 124),Z6358,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3237 u47 47),Z7266,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,Z7582,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z4579 u42 42) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5614 u32 32) u42 42) u96 96) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),(R Z6733 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3789,(R Z7753 u64 64),(R u78 Z262 78)⟩,⟨Z1151,(R (R Z4966 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1928,(R Z5766 u42 42),Z1928,Z1928⟩,⟨(R Z2881 u64 64),Z6972,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z540,(R Z4168 u114 114),Z540,Z540⟩,⟨Z1311,(R Z5155 u42 42),Z1311,Z1311⟩,⟨(R u121 Z2123 121),(R Z6086 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),(R (R Z7136 u64 64) u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u111 Z751 111),(R Z4396 u112 112),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1448,(R (R Z5418 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u111 (R u103 Z2438 103) 111),Z6442,(R u111 (R u103 Z2438 103) 111),(R u111 (R u103 Z2438 103) 111)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7412,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3606,(R Z7632 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),Z4632,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1765,(R (R Z5630 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u117 Z2741 117),Z6794,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z328,Z3858,(R Z7796 u64 64),Z328⟩,⟨Z1177,(R Z4995 u112 112),Z1177,Z1177⟩,⟨(R Z1971 u110 110),(R Z5814 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2904,(R Z7021 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z577 68),Z4224,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1349,(R (R Z5242 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2212 u47 47),(R Z6164 u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3072,(R (R Z7172 u64 64) u74 74),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4439 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1518,(R Z5469 u42 42),Z1518,Z1518⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6518 u110 110),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3384,Z7447,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3675,(R Z7663 u110 110),(R u4 Z157 4)⟩,⟨Z1093,(R Z4674 u114 114),Z1093,Z1093⟩,⟨(R u4 Z1828 4),(R (R Z5646 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),Z6842,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,Z7835,(R u68 Z371 68)⟩,⟨Z1212,(R Z5040 u112 112),Z1212,Z1212⟩,⟨(R u111 (R u103 Z2018 103) 111),(R Z5866 u124 124),(R u111 (R u103 Z2018 103) 111),(R u111 (R u103 Z2018 103) 111)⟩,⟨(R u57 Z2927 57),(R Z7068 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u77 Z641 77),(R Z4290 u114 114),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1381,(R (R Z5327 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u111 Z2234 111),Z6294,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3179 u64 64),Z7233,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z913 u114 114),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1553,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1553,Z1553⟩,⟨Z2635,Z6610,Z2635,Z2635⟩,⟨Z3465,Z7477,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,(R Z7530 u64 64),(R u1 Z13 1)⟩,⟨Z967,(R Z4502 u124 124),Z967,Z967⟩,⟨Z1599,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1599,Z1599⟩,⟨Z2680,(R Z6688 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3756,Z7712,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1125,(R Z4914 u112 112),Z1125,Z1125⟩,⟨(R u53 Z1888 53),(R Z5753 u42 42),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2834 117),(R Z6913 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z493,Z4116,Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5123 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 Z2066 103),(R Z6030 u74 74),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2947 57),(R Z7112 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z739,(R (R Z4370 u32 32) u96 96),Z739,Z739⟩,⟨Z1418,Z5361,Z1418,Z1418⟩,⟨(R Z2316 u47 47),Z6378,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3246,(R Z7279 u110 110),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3583,(R Z7593 u110 110),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z4592,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1724,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1724,Z1724⟩,⟨(R u53 Z2726 53),(R Z6746 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3823,(R Z7758 u64 64),(R u78 Z274 78)⟩,⟨Z1158,(R (R (R Z4981 u32 32) u42 42) u96 96),Z1158,Z1158⟩,⟨Z1939,(R (R Z5772 u42 42) u112 112),Z1939,Z1939⟩,⟨Z2892,Z6980,Z2892,Z2892⟩⟩,⟨⟨Z545,(R Z4178 u124 124),Z545,Z545⟩,⟨Z1325,Z5199,Z1325,Z1325⟩,⟨Z2164,(R Z6102 u74 74),Z2164,Z2164⟩,⟨(R u57 Z3012 57),(R Z7146 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4416,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1472 u13 13),(R (R Z5434 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u111 (R u103 Z2442 103) 111),Z6462,(R u111 (R u103 Z2442 103) 111),(R u111 (R u103 Z2442 103) 111)⟩,⟨Z3351,(R Z7422 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,Z7641,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4640 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1789,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1789,Z1789⟩,⟨(R u117 Z2745 117),Z6806,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3862,(R Z7807 u64 64),(R u4 Z340 4)⟩,⟨Z1181,(R Z5012 u42 42),Z1181,Z1181⟩,⟨(R Z1975 u110 110),(R Z5826 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2908,(R Z7027 u110 110),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z590 68),Z4238,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1364,(R (R Z5246 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2219,Z6182,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7196,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z877,(R (R (R Z4443 u32 32) u96 96) u112 112),Z877,Z877⟩,⟨(R (R Z1526 u14 14) u32 32),Z5486,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,Z7455,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3696,(R Z7674 u110 110),(R u68 Z162 68)⟩,⟨Z1103,(R Z4680 u114 114),Z1103,Z1103⟩,⟨(R u4 Z1836 4),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),(R Z6873 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3884,(R Z7842 u64 64),(R u68 Z378 68)⟩,⟨Z1224,(R Z5045 u114 114),Z1224,Z1224⟩,⟨(R u103 Z2026 103),(R Z5958 u74 74),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2931 121),(R Z7077 u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R Z4302 u124 124),(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨Z1387,(R (R Z5340 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2248,Z6310,Z2248,Z2248⟩,⟨Z3183,Z7243,Z3183,Z3183⟩⟩,⟨⟨Z917,(R (R Z4463 u32 32) u96 96),Z917,Z917⟩,⟨Z1567,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1567,Z1567⟩,⟨Z2658,Z6630,Z2658,Z2658⟩,⟨Z3472,(R Z7482 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R Z7562 u110 110),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z4512,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1603 u96 96),(R (R Z5596 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2698,(R (R Z6700 u64 64) u110 110),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z213 65),Z3762,(R Z7722 u64 64),(R u65 Z213 65)⟩,⟨Z1129,Z4938,Z1129,Z1129⟩,⟨(R u117 Z1905 117),(R (R Z5758 u42 42) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6935,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z514,Z4127,Z514,Z514⟩,⟨Z1282,(R Z5131 u112 112),Z1282,Z1282⟩,⟨(R u57 Z2095 57),Z6050,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2953 57),(R Z7122 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 Z743 77),Z4376,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1423,(R Z5380 u42 42),Z1423,Z1423⟩,⟨(R (R Z2321 u13 13) u47 47),(R Z6398 u64 64),(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨(R u111 Z3257 111),(R Z7288 u110 110),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,Z7603,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4606,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1740,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1740,Z1740⟩,⟨(R u53 Z2731 53),Z6758,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z295,Z3829,(R Z7768 u64 64),Z295⟩,⟨Z1163,(R (R (R Z4985 u32 32) u96 96) u114 114),Z1163,Z1163⟩,⟨Z1950,(R Z5779 u42 42),Z1950,Z1950⟩,⟨Z2896,(R Z6988 u110 110),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z554 4),Z4198,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,Z5214,Z1336,Z1336⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6122 u74 74),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u121 Z3036 121),(R Z7158 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4429 u32 32) u42 42) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u77 Z1481 77),(R (R Z5438 u32 32) u96 96),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u111 (R u103 Z2447 103) 111),(R Z6478 u110 110),(R u111 (R u103 Z2447 103) 111),(R u111 (R u103 Z2447 103) 111)⟩,⟨Z3357,(R Z7430 u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3642,Z7645,(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R (R Z4652 u112 112) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z1803 103),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2751 117),Z6821,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3868,Z7818,(R u4 Z347 4)⟩,⟨Z1198,(R (R Z5018 u42 42) u124 124),Z1198,Z1198⟩,⟨(R u103 Z2007 103),(R (R Z5839 u112 112) u114 114),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2914 57),(R Z7036 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 (R u77 Z627 77) 78),Z4252,(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨Z1370,(R (R Z5274 u42 42) u124 124),Z1370,Z1370⟩,⟨Z2223,Z6202,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7201 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z888,(R (R Z4450 u32 32) u96 96),Z888,Z888⟩,⟨(R u78 Z1534 78),(R Z5495 u114 114),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2574,(R Z6565 u64 64),Z2574,Z2574⟩,⟨Z3418,(R Z7464 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3722,(R Z7683 u110 110),(R u68 Z166 68)⟩,⟨Z1110,(R Z4688 u114 114),Z1110,Z1110⟩,⟨(R u68 Z1851 68),(R Z5664 u42 42),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),(R Z6884 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4068,(R (R Z7851 u64 64) u110 110),(R u1 Z389 1)⟩,⟨(R Z1232 u96 96),(R (R Z5060 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2044,Z5978,Z2044,Z2044⟩,⟨(R u121 Z2935 121),(R Z7083 u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z710,(R (R Z4317 u32 32) u96 96),Z710,Z710⟩,⟨Z1391,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1391,Z1391⟩,⟨(R Z2266 u42 42),Z6326,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3207 u110 110),Z7251,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z935,(R (R Z4467 u32 32) u96 96),Z935,Z935⟩,⟨Z1571,(R Z5543 u42 42),Z1571,Z1571⟩,⟨Z2663,(R Z6650 u64 64),Z2663,Z2663⟩,⟨Z3493,Z7490,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7510,(R u1 Z5 1)⟩,⟨Z948,(R Z4486 u112 112),Z948,Z948⟩,⟨Z1592,Z5564,Z1592,Z1592⟩,⟨Z2671,(R Z6670 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z171 68),Z3733,Z7695,(R u68 Z171 68)⟩,⟨Z1117,Z4704,Z1117,Z1117⟩,⟨(R u68 Z1860 68),(R Z5670 u42 42),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),(R Z6899 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4076,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5115 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2054 u39 39),Z6002,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z2940 121),(R (R Z7094 u64 64) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 Z732 77),Z4334,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1398,(R (R Z5350 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2290 u112 112),(R Z6348 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R Z3233 u64 64),(R Z7261 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,Z7576,(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z4567 u42 42) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5611 u32 32) u42 42) u96 96) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6720,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R Z249 u14 14),Z3780,(R Z7732 u64 64),(R Z249 u14 14)⟩,⟨Z1136,(R (R Z4953 u32 32) u96 96),Z1136,Z1136⟩,⟨(R u117 Z1914 117),(R Z5763 u42 42),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2859,(R Z6958 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z531,(R Z4162 u112 112),Z531,Z531⟩,⟨Z1302,(R (R Z5151 u42 42) u114 114),Z1302,Z1302⟩,⟨(R u121 Z2117 121),Z6074,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2999,(R Z7132 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z748,Z4390,Z748,Z748⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5401 u112 112),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2356,Z6426,Z2356,Z2356⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7407 u110 110),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3601,(R Z7626 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4624 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1762 u114 114),(R (R Z5627 u32 32) u96 96),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2738 117),Z6787,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u103 Z317 103),Z3840,(R Z7787 u110 110),(R u103 Z317 103)⟩,⟨Z1172,(R (R Z4990 u32 32) u96 96),Z1172,Z1172⟩,⟨Z1963,(R (R Z5796 u112 112) u114 114),Z1963,Z1963⟩,⟨Z2901,(R Z7005 u110 110),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z563 4),Z4208,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1341,(R (R Z5239 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2193,(R Z6146 u74 74),Z2193,Z2193⟩,⟨(R u121 Z3041 121),(R (R Z7166 u64 64) u74 74),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4434 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1505,Z5446,Z1505,Z1505⟩,⟨Z2472,Z6502,Z2472,Z2472⟩,⟨Z3376,(R Z7440 u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3651,(R Z7651 u64 64),(R u4 Z154 4)⟩,⟨Z1087,(R (R Z4664 u112 112) u124 124),Z1087,Z1087⟩,⟨(R u4 Z1822 4),(R (R Z5643 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),(R Z6828 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3877,(R (R Z7829 u64 64) u110 110),(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),(R Z5030 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 (R u103 Z2012 103) 111),(R (R Z5854 u114 114) u124 124),(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,⟨(R u57 Z2921 57),(R Z7048 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R Z4274 u42 42),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨Z1376,(R (R Z5314 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2230,Z6226,Z2230,Z2230⟩,⟨Z3175,(R Z7226 u64 64),Z3175,Z3175⟩⟩,⟨⟨Z895,(R (R Z4456 u32 32) u96 96),Z895,Z895⟩,⟨(R u78 Z1545 78),(R (R (R Z5511 u32 32) u42 42) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2613,(R Z6600 u64 64),Z2613,Z2613⟩,⟨Z3427,(R Z7473 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R Z7521 u64 64),(R u1 Z9 1)⟩,⟨Z961,Z4496,Z961,Z961⟩,⟨Z1596,(R (R Z5589 u32 32) u96 96),Z1596,Z1596⟩,⟨Z2677,(R Z6675 u110 110),Z2677,Z2677⟩⟩,⟨⟨Z175,Z3739,(R Z7701 u110 110),Z175⟩,⟨Z1122,(R Z4724 u124 124),Z1122,Z1122⟩,⟨Z1865,(R Z5699 u124 124),Z1865,Z1865⟩,⟨(R u53 Z2819 53),Z6906,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z464 u42 42),Z4104,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1270 121),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2059 103),Z6022,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2944 121),(R (R Z7106 u64 64) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z736,Z4352,Z736,Z736⟩,⟨Z1410,(R Z5357 u114 114),Z1410,Z1410⟩,⟨(R (R Z2294 u112 112) u124 124),Z6362,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u111 Z3243 111),Z7276,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,(R Z7584 u110 110),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4584 u42 42),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1703 65),(R (R (R Z5615 u32 32) u42 42) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2722 53),(R Z6734 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3801,Z7754,(R u78 Z263 78)⟩,⟨Z1155,(R Z4972 u112 112),Z1155,Z1155⟩,⟨Z1931,(R (R (R Z5768 u42 42) u112 112) u114 114),Z1931,Z1931⟩,⟨(R Z2883 u64 64),Z6976,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z541,Z4174,Z541,Z541⟩,⟨Z1313,(R Z5184 u124 124),Z1313,Z1313⟩,⟨(R u121 Z2125 121),Z6094,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),(R Z7139 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z758,(R Z4398 u114 114),Z758,Z758⟩,⟨Z1469,(R Z5421 u42 42),Z1469,Z1469⟩,⟨(R u111 Z2439 111),Z6450,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3331,Z7414,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,Z7633,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),Z4634,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1773,(R (R Z5631 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u117 Z2742 117),Z6795,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,Z3859,Z7797,Z334⟩,⟨Z1178,(R Z4996 u114 114),Z1178,Z1178⟩,⟨(R Z1972 u110 110),(R Z5818 u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2905,(R Z7023 u110 110),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z580 68),(R Z4228 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1353,(R (R Z5243 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2213,(R (R Z6168 u64 64) u74 74),Z2213,Z2213⟩,⟨(R Z3073 u64 64),Z7189,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4440 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5470 u42 42) u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6526,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3385,Z7448,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3690,(R Z7666 u64 64),(R u4 Z158 4)⟩,⟨Z1098,(R Z4676 u114 114),Z1098,Z1098⟩,⟨(R u4 Z1831 4),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),(R Z6847 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,(R Z7836 u64 64),(R u68 Z372 68)⟩,⟨Z1215,(R Z5041 u112 112),Z1215,Z1215⟩,⟨(R u111 (R u103 Z2020 103) 111),(R Z5872 u124 124),(R u111 (R u103 Z2020 103) 111),(R u111 (R u103 Z2020 103) 111)⟩,⟨(R u57 Z2928 57),(R Z7071 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u77 Z651 77),(R Z4291 u114 114),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1384,Z5331,Z1384,Z1384⟩,⟨Z2235,Z6298,Z2235,Z2235⟩,⟨(R Z3180 u64 64),(R Z7237 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z4460 u32 32) u96 96) u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1564,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1564,Z1564⟩,⟨Z2646,(R Z6614 u110 110),Z2646,Z2646⟩,⟨Z3469,(R Z7478 u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R Z7538 u64 64),(R u1 Z14 1)⟩,⟨Z968,(R Z4504 u124 124),Z968,Z968⟩,⟨(R Z1600 u96 96),(R (R Z5593 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2681,(R Z6694 u110 110),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z207 65),Z3758,Z7718,(R u65 Z207 65)⟩,⟨Z1126,(R (R Z4924 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z1893 u39 39),(R (R Z5754 u42 42) u112 112),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6915,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z499,Z4118,Z499,Z499⟩,⟨(R u121 Z1277 121),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2072,Z6034,Z2072,Z2072⟩,⟨(R u57 Z2948 57),(R Z7113 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u111 Z740 111),(R (R Z4371 u32 32) u96 96),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R Z1419 u32 32),(R Z5374 u42 42),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2318 u13 13) u47 47),Z6382,(R (R Z2318 u13 13) u47 47),(R (R Z2318 u13 13) u47 47)⟩,⟨(R u111 Z3247 111),Z7281,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,(R Z7596 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z4596 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1734 u42 42),(R (R (R Z5619 u32 32) u96 96) u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2727 53),(R (R Z6747 u64 64) u74 74),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z277,Z3826,(R Z7759 u110 110),Z277⟩,⟨Z1160,(R (R Z4982 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1942,(R (R Z5774 u42 42) u114 114),Z1942,Z1942⟩,⟨Z2893,(R Z6981 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z546,Z4182,Z546,Z546⟩,⟨Z1327,(R Z5202 u114 114),Z1327,Z1327⟩,⟨Z2176,(R Z6110 u74 74),Z2176,Z2176⟩,⟨(R u57 Z3013 57),(R Z7152 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z780 u14 14),Z4420,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1473 u13 13),(R (R Z5435 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u111 Z2443 111),Z6466,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3352,Z7424,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,(R Z7642 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z4644,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1790 u39 39),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2747 117),Z6807,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3863,(R Z7811 u64 64),(R u4 Z341 4)⟩,⟨Z1182,(R Z5013 u42 42),Z1182,Z1182⟩,⟨(R Z1976 u110 110),(R Z5835 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2909,(R Z7030 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z592 68),Z4240,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1365,(R Z5268 u42 42),Z1365,Z1365⟩,⟨(R u111 Z2220 111),Z6186,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7197,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z882,(R (R (R Z4444 u32 32) u96 96) u112 112),Z882,Z882⟩,⟨Z1531,(R Z5490 u112 112),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6538,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,Z7456,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3716,(R Z7677 u64 64),(R u68 Z163 68)⟩,⟨Z1104,(R (R Z4682 u114 114) u124 124),Z1104,Z1104⟩,⟨(R u4 Z1837 4),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2781 117),(R Z6877 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3885,(R Z7844 u110 110),(R u68 Z379 68)⟩,⟨(R Z1229 u96 96),(R Z5048 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨(R u121 Z2932 121),(R (R Z7078 u74 74) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4303 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1388,(R (R (R Z5342 u32 32) u42 42) u96 96),Z1388,Z1388⟩,⟨Z2259,Z6314,Z2259,Z2259⟩,⟨Z3199,(R Z7244 u110 110),Z3199,Z3199⟩⟩,⟨⟨Z922,(R (R Z4464 u32 32) u96 96),Z922,Z922⟩,⟨Z1568,(R (R Z5519 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2659,Z6634,Z2659,Z2659⟩,⟨Z3475,(R Z7484 u110 110),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R (R Z7563 u64 64) u110 110),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R Z4556 u42 42),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1604 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2699,(R Z6710 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z214 65),Z3763,(R Z7723 u110 110),(R u65 Z214 65)⟩,⟨Z1130,(R (R Z4939 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u117 Z1907 117),(R Z5759 u42 42),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2845 117),Z6940,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z515,(R (R Z4138 u32 32) u96 96),Z515,Z515⟩,⟨Z1288,(R Z5135 u124 124),Z1288,Z1288⟩,⟨(R u57 Z2099 57),Z6054,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2955 57),(R (R Z7124 u74 74) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u111 (R u77 Z744 77) 111),(R Z4382 u42 42),(R u111 (R u77 Z744 77) 111),(R u111 (R u77 Z744 77) 111)⟩,⟨(R Z1441 u96 96),(R Z5383 u112 112),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u111 (R u77 Z2334 77) 111),(R Z6400 u64 64),(R u111 (R u77 Z2334 77) 111),(R u111 (R u77 Z2334 77) 111)⟩,⟨Z3259,(R (R Z7289 u64 64) u110 110),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,(R Z7604 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4608,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1743,(R (R Z5623 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u53 Z2732 53),Z6762,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z302,Z3830,(R Z7781 u64 64),Z302⟩,⟨Z1164,(R (R Z4986 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1951,(R (R Z5780 u42 42) u124 124),Z1951,Z1951⟩,⟨Z2897,Z6990,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z555 4),Z4200,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1337 u74 74),(R (R Z5222 u32 32) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R Z2186 u74 74),(R Z6126 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u121 Z3037 121),(R (R Z7159 u74 74) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4430 u32 32) u42 42) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u77 Z1485 77),(R (R Z5439 u32 32) u96 96),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R u111 Z2450 111) u112 112),Z6486,(R (R u111 Z2450 111) u112 112),(R (R u111 Z2450 111) u112 112)⟩,⟨Z3359,(R Z7433 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3644,Z7646,(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),(R Z4654 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1805,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1805,Z1805⟩,⟨(R u117 Z2752 117),Z6823,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3873,(R Z7819 u110 110),(R u4 Z351 4)⟩,⟨(R Z1203 u32 32),(R Z5019 u42 42),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 (R u103 Z2008 103) 111),(R (R Z5841 u112 112) u114 114),(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,⟨(R u57 Z2916 57),(R Z7038 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R (R Z4262 u32 32) u96 96),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨Z1372,(R Z5275 u42 42),Z1372,Z1372⟩,⟨Z2224,Z6206,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7218,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z889,(R (R Z4451 u32 32) u96 96),Z889,Z889⟩,⟨Z1535,(R Z5500 u124 124),Z1535,Z1535⟩,⟨Z2576,(R Z6568 u64 64),Z2576,Z2576⟩,⟨Z3420,(R Z7467 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3726,(R (R Z7684 u64 64) u110 110),(R u68 Z167 68)⟩,⟨Z1113,Z4695,Z1113,Z1113⟩,⟨(R u68 Z1853 68),(R (R Z5665 u42 42) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),(R Z6886 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4069 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1233 u96 96),(R (R Z5075 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2047,Z5982,Z2047,Z2047⟩,⟨(R u121 Z2936 121),(R Z7087 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z711,(R (R Z4318 u32 32) u96 96),Z711,Z711⟩,⟨Z1392,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1392,Z1392⟩,⟨(R Z2268 u42 42),Z6330,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3208 u110 110),(R Z7253 u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z938,(R (R Z4468 u32 32) u96 96),Z938,Z938⟩,⟨Z1572,(R (R Z5544 u42 42) u112 112),Z1572,Z1572⟩,⟨Z2665,Z6654,Z2665,Z2665⟩,⟨Z3495,Z7501,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,(R Z7511 u64 64),(R u1 Z6 1)⟩,⟨Z952,(R Z4488 u112 112),Z952,Z952⟩,⟨Z1593,(R Z5568 u112 112),Z1593,Z1593⟩,⟨Z2672,(R Z6672 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z172 68),Z3735,(R Z7696 u64 64),(R u68 Z172 68)⟩,⟨Z1118,Z4714,Z1118,Z1118⟩,⟨(R u68 Z1862 68),(R Z5688 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),(R (R Z6900 u64 64) u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4088,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1248 57),(R (R (R Z5117 u32 32) u42 42) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2055 u39 39),Z6006,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2941 121),(R Z7101 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 Z733 77),(R Z4342 u112 112),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1403,(R (R Z5351 u32 32) u96 96),Z1403,Z1403⟩,⟨(R (R Z2291 u112 112) u124 124),Z6350,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7263,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,(R Z7577 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R (R Z4568 u42 42) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1692 65),(R (R (R Z5612 u32 32) u42 42) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2717 u124 124),Z6725,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3783,(R Z7740 u64 64),(R Z250 u14 14)⟩,⟨Z1137,Z4954,Z1137,Z1137⟩,⟨(R u117 Z1917 117),(R Z5764 u42 42),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2878,(R Z6970 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z535,(R Z4164 u112 112),Z535,Z535⟩,⟨Z1305,(R Z5152 u42 42),Z1305,Z1305⟩,⟨(R u121 Z2119 121),Z6078,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3000 57),(R (R Z7133 u74 74) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u111 Z749 111),Z4392,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5406 u114 114),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2362,Z6430,Z2362,Z2362⟩,⟨(R (R Z3314 u96 96) u112 112),Z7409,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3602,(R Z7628 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4626 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1763 u114 114),(R (R Z5628 u32 32) u96 96),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2739 117),Z6791,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3841,(R Z7790 u64 64),(R u103 Z323 103)⟩,⟨Z1174,(R Z4992 u42 42),Z1174,Z1174⟩,⟨Z1966,(R Z5800 u112 112),Z1966,Z1966⟩,⟨Z2902,(R Z7008 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z564 4),(R Z4214 u42 42),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1346,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1346,Z1346⟩,⟨Z2198,(R (R Z6154 u74 74) u110 110),Z2198,Z2198⟩,⟨Z3061,(R (R Z7168 u74 74) u110 110),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4436 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1507,(R (R Z5467 u42 42) u114 114),Z1507,Z1507⟩,⟨(R (R Z2475 u47 47) u64 64),Z6510,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3378,Z7442,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3661,(R Z7659 u64 64),(R u4 Z155 4)⟩,⟨Z1088,(R Z4666 u112 112),Z1088,Z1088⟩,⟨(R u4 Z1825 4),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),Z6833,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3878,(R Z7832 u64 64),(R u68 Z366 68)⟩,⟨Z1209,Z5034,Z1209,Z1209⟩,⟨(R u103 Z2013 103),(R Z5855 u114 114),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2922 57),(R Z7051 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z4282,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1377,(R Z5317 u42 42),Z1377,Z1377⟩,⟨(R u111 Z2232 111),(R Z6230 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3177,Z7227,Z3177,Z3177⟩⟩,⟨⟨Z901,(R (R (R Z4457 u32 32) u96 96) u124 124),Z901,Z901⟩,⟨(R u78 Z1546 78),(R (R Z5512 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2623,Z6602,Z2623,Z2623⟩,⟨Z3428,Z7474,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3534,Z7525,(R u1 Z11 1)⟩,⟨Z964,Z4498,Z964,Z964⟩,⟨Z1597,(R (R Z5590 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2678,Z6682,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z176 1),Z3741,Z7703,(R u1 Z176 1)⟩,⟨Z1123,(R Z4728 u124 124),Z1123,Z1123⟩,⟨Z1871,Z5704,Z1871,Z1871⟩,⟨(R u53 Z2821 53),Z6908,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4108,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1271 121),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2060 103),(R Z6026 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2945 121),(R Z7107 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z737,Z4362,Z737,Z737⟩,⟨(R Z1415 u32 32),Z5358,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨Z3244,(R Z7277 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,Z7586,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4586 u42 42),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1706,(R (R (R Z5616 u32 32) u42 42) u96 96),Z1706,Z1706⟩,⟨(R u53 Z2724 53),(R Z6736 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3803,(R Z7755 u110 110),(R u78 Z268 78)⟩,⟨Z1156,Z4975,Z1156,Z1156⟩,⟨Z1935,(R (R Z5769 u42 42) u112 112),Z1935,Z1935⟩,⟨(R Z2884 u64 64),Z6977,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z543,Z4175,Z543,Z543⟩,⟨Z1315,Z5193,Z1315,Z1315⟩,⟨(R u121 Z2128 121),(R Z6098 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),(R Z7143 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z765,(R Z4400 u114 114),Z765,Z765⟩,⟨(R Z1470 u13 13),(R (R Z5431 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u111 Z2440 111),Z6454,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3337,Z7417,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,Z7637,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),Z4636,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1787 u39 39),(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2743 117),Z6800,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3860,Z7801,(R u4 Z335 4)⟩,⟨Z1179,(R Z4999 u124 124),Z1179,Z1179⟩,⟨Z1973,(R Z5821 u112 112),Z1973,Z1973⟩,⟨Z2906,Z7025,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z581 68),(R Z4232 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1358,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1358,Z1358⟩,⟨(R Z2214 u47 47),Z6174,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3074 u64 64),Z7191,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z859,(R (R (R Z4441 u32 32) u96 96) u112 112),Z859,Z859⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5478 u124 124),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2507,Z6528,Z2507,Z2507⟩,⟨Z3386,(R Z7449 u110 110),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3691,(R Z7672 u64 64),(R u68 Z160 68)⟩,⟨Z1100,(R Z4678 u114 114),Z1100,Z1100⟩,⟨(R u4 Z1833 4),(R (R Z5648 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),(R Z6862 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3882,(R Z7838 u110 110),(R u68 Z373 68)⟩,⟨Z1218,(R Z5042 u114 114),Z1218,Z1218⟩,⟨(R u111 (R u103 Z2021 103) 111),Z5923,(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,⟨(R u57 Z2929 57),(R Z7072 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z4298,(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1385,(R Z5334 u114 114),Z1385,Z1385⟩,⟨Z2239,Z6302,Z2239,Z2239⟩,⟨(R Z3181 u64 64),Z7239,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z4461 u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1565,(R (R Z5516 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2647,Z6622,Z2647,Z2647⟩,⟨Z3470,(R Z7479 u110 110),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z7555,(R u1 Z15 1)⟩,⟨Z969,Z4506,Z969,Z969⟩,⟨(R Z1601 u96 96),(R (R Z5594 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2683,(R (R Z6697 u64 64) u110 110),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z208 65),Z3759,(R Z7719 u110 110),(R u65 Z208 65)⟩,⟨Z1127,Z4925,Z1127,Z1127⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5755 u42 42) u114 114),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2836 117),(R Z6916 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z505,Z4120,Z505,Z505⟩,⟨(R u121 Z1279 121),(R (R Z5125 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2082 u112 112),Z6042,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2950 57),(R (R Z7114 u74 74) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u111 Z741 111),(R (R Z4372 u32 32) u96 96),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R Z1420 u32 32),(R (R Z5375 u42 42) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2319 u13 13) u47 47),(R Z6386 u110 110),(R (R Z2319 u13 13) u47 47),(R (R Z2319 u13 13) u47 47)⟩,⟨(R u111 Z3254 111),(R Z7282 u64 64),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,Z7599,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4598 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1735,(R (R Z5620 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u53 Z2728 53),Z6749,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z3827,(R Z7762 u64 64),Z281⟩,⟨Z1161,(R (R Z4983 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1945,(R (R Z5775 u42 42) u114 114),Z1945,Z1945⟩,⟨Z2894,Z6983,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z548 4),Z4184,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,(R (R Z5209 u32 32) u96 96),Z1329,Z1329⟩,⟨(R Z2183 u110 110),(R Z6114 u74 74),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3014 57),(R Z7156 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z4422 u32 32) u96 96),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u77 Z1476 77),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u111 (R u103 Z2444 103) 111),Z6470,(R u111 (R u103 Z2444 103) 111),(R u111 (R u103 Z2444 103) 111)⟩,⟨Z3353,Z7428,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,Z7643,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),Z4648,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1799,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1799,Z1799⟩,⟨(R u117 Z2748 117),Z6818,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3864,(R (R Z7814 u64 64) u110 110),(R u4 Z345 4)⟩,⟨Z1186,(R (R Z5014 u42 42) u112 112),Z1186,Z1186⟩,⟨(R u103 Z2004 103),Z5837,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2910,(R Z7032 u110 110),Z2910,Z2910⟩⟩,⟨⟨(R Z595 u74 74),(R Z4244 u124 124),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1367,(R Z5269 u42 42),Z1367,Z1367⟩,⟨(R u111 Z2221 111),Z6190,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7198 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z885,(R (R (R Z4446 u32 32) u96 96) u114 114),Z885,Z885⟩,⟨(R u78 Z1532 78),(R Z5492 u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6546,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,(R Z7457 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3718,(R Z7678 u110 110),(R u68 Z164 68)⟩,⟨Z1105,(R (R Z4684 u114 114) u124 124),Z1105,Z1105⟩,⟨(R u4 Z1838 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2782 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z384,Z3886,(R (R Z7845 u64 64) u110 110),Z384⟩,⟨(R Z1230 u96 96),Z5053,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2041,Z5970,Z2041,Z2041⟩,⟨(R u121 Z2933 121),(R Z7080 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4306,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1389,(R (R Z5343 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2261,Z6318,Z2261,Z2261⟩,⟨(R Z3205 u110 110),Z7246,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z924,(R (R Z4465 u32 32) u96 96),Z924,Z924⟩,⟨Z1569,(R (R Z5520 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2660,(R Z6638 u110 110),Z2660,Z2660⟩,⟨Z3489,(R (R Z7485 u64 64) u110 110),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R Z7566 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R (R Z4563 u42 42) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1659,(R (R (R Z5608 u32 32) u42 42) u96 96),Z1659,Z1659⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6712 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3775,(R Z7726 u64 64),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1132,(R Z4945 u112 112),Z1132,Z1132⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5760 u42 42),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6942 u110 110),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z517,(R (R Z4140 u32 32) u96 96),Z517,Z517⟩,⟨Z1289,(R Z5148 u42 42),Z1289,Z1289⟩,⟨(R u57 Z2102 57),Z6058,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2978 121),(R Z7126 u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u77 Z745 77),(R Z4384 u42 42),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5387 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u111 (R u77 Z2336 77) 111),Z6402,(R u111 (R u77 Z2336 77) 111),(R u111 (R u77 Z2336 77) 111)⟩,⟨Z3292,(R Z7292 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,Z7616,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4612 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1749,(R (R Z5624 u32 32) u96 96),Z1749,Z1749⟩,⟨(R u53 Z2735 53),(R Z6763 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z303 u39 39),Z3833,Z7782,(R Z303 u39 39)⟩,⟨Z1165,(R (R Z4987 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1954,(R (R Z5783 u42 42) u124 124),Z1954,Z1954⟩,⟨Z2898,(R Z6991 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4202 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1338 u74 74),(R (R Z5235 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6130 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u121 Z3038 121),(R Z7161 u74 74),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z785 78),(R (R (R Z4431 u32 32) u42 42) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u77 Z1487 77),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2465,(R Z6490 u64 64),Z2465,Z2465⟩,⟨Z3372,Z7434,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3645,Z7647,(R u4 Z149 4)⟩,⟨Z1070,(R Z4656 u112 112),Z1070,Z1070⟩,⟨(R u103 Z1808 103),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2753,Z6824,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),Z3874,(R Z7822 u64 64),(R u4 Z352 4)⟩,⟨Z1205,(R Z5022 u112 112),Z1205,Z1205⟩,⟨(R u103 Z2009 103),(R Z5843 u112 112),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2917 57),(R Z7042 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R (R Z4263 u32 32) u96 96),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨Z1373,(R Z5293 u112 112),Z1373,Z1373⟩,⟨Z2225,Z6210,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7221,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z890,(R (R Z4452 u32 32) u96 96),Z890,Z890⟩,⟨(R u78 Z1536 78),Z5504,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2581,Z6570,Z2581,Z2581⟩,⟨Z3422,Z7468,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3727,(R Z7687 u64 64),(R u68 Z168 68)⟩,⟨Z1114,Z4696,Z1114,Z1114⟩,⟨(R u68 Z1854 68),(R (R Z5666 u42 42) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),(R Z6889 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4070 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1234 u96 96),(R Z5078 u42 42),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2051 u39 39),Z5984,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u121 Z2937 121),(R Z7089 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z713,(R (R Z4319 u32 32) u96 96),Z713,Z713⟩,⟨Z1393,(R (R Z5347 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2270,(R Z6334 u110 110),Z2270,Z2270⟩,⟨(R Z3209 u110 110),Z7255,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z940,(R Z4476 u42 42),Z940,Z940⟩,⟨Z1573,(R Z5547 u42 42),Z1573,Z1573⟩,⟨Z2666,(R Z6658 u110 110),Z2666,Z2666⟩,⟨Z3498,Z7502,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,Z7516,(R u1 Z7 1)⟩,⟨Z954,(R Z4490 u114 114),Z954,Z954⟩,⟨Z1594,Z5583,Z1594,Z1594⟩,⟨Z2673,(R Z6673 u110 110),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z173 68),Z3737,Z7699,(R u68 Z173 68)⟩,⟨Z1119,Z4716,Z1119,Z1119⟩,⟨(R u68 Z1863 68),(R Z5693 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),Z6902,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4092,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1265 121),(R (R Z5118 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2056,Z6010,Z2056,Z2056⟩,⟨(R u121 Z2942 121),(R (R Z7103 u74 74) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 Z734 77),(R Z4348 u114 114),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1404,Z5355,Z1404,Z1404⟩,⟨(R Z2292 u124 124),Z6354,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7264 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,Z7580,(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z4576 u42 42),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1694 65),(R (R (R Z5613 u32 32) u42 42) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6730 u64 64),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R Z254 u14 14),Z3784,(R Z7747 u64 64),(R Z254 u14 14)⟩,⟨Z1146,Z4958,Z1146,Z1146⟩,⟨Z1924,(R (R Z5765 u42 42) u124 124),Z1924,Z1924⟩,⟨(R Z2880 u64 64),Z6971,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z538,(R Z4166 u114 114),Z538,Z538⟩,⟨Z1310,(R (R Z5154 u42 42) u124 124),Z1310,Z1310⟩,⟨(R u121 Z2121 121),Z6082,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),(R Z7135 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u111 Z750 111),(R Z4394 u112 112),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1447,(R Z5407 u114 114),Z1447,Z1447⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6434 u110 110),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7410 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3603,(R (R Z7629 u64 64) u110 110),Z88⟩,⟨(R u53 Z1038 53),(R Z4628 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1764 u114 114),(R (R (R Z5629 u32 32) u96 96) u124 124),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2740 117),(R Z6792 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u103 Z327 103),Z3854,(R (R Z7793 u64 64) u110 110),(R u103 Z327 103)⟩,⟨Z1176,Z4994,Z1176,Z1176⟩,⟨Z1969,Z5813,Z1969,Z1969⟩,⟨Z2903,(R Z7015 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z566 4),Z4220,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1347,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1347,Z1347⟩,⟨(R Z2210 u47 47),(R Z6162 u74 74),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3068,(R (R (R Z7169 u64 64) u74 74) u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4438 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1509,(R Z5468 u42 42),Z1509,Z1509⟩,⟨(R (R Z2477 u47 47) u64 64),Z6514,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3382,(R Z7443 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3671,Z7661,(R u4 Z156 4)⟩,⟨Z1090,(R Z4668 u112 112),Z1090,Z1090⟩,⟨(R u4 Z1827 4),(R (R Z5645 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),Z6837,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3879,(R Z7833 u110 110),(R u68 Z367 68)⟩,⟨Z1211,(R (R Z5036 u112 112) u114 114),Z1211,Z1211⟩,⟨(R u111 (R u103 Z2014 103) 111),(R (R Z5860 u114 114) u124 124),(R u111 (R u103 Z2014 103) 111),(R u111 (R u103 Z2014 103) 111)⟩,⟨(R u57 Z2926 57),(R (R Z7052 u64 64) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R Z4286 u112 112),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1379,(R Z5324 u124 124),Z1379,Z1379⟩,⟨(R u111 Z2233 111),(R Z6232 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3178,Z7228,Z3178,Z3178⟩⟩,⟨⟨Z911,(R (R (R Z4458 u32 32) u96 96) u124 124),Z911,Z911⟩,⟨(R Z1548 u96 96),(R (R Z5513 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2634,Z6606,Z2634,Z2634⟩,⟨Z3430,(R Z7475 u110 110),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R Z7527 u110 110),(R u1 Z12 1)⟩,⟨Z966,Z4500,Z966,Z966⟩,⟨Z1598,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1598,Z1598⟩,⟨Z2679,(R Z6686 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z202 65),Z3746,(R Z7704 u64 64),(R u65 Z202 65)⟩,⟨Z1124,(R (R Z4908 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u53 Z1879 53),(R Z5705 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2833 117),Z6910,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4112 u124 124),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1274 121),(R (R Z5122 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u103 Z2062 103),(R Z6028 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2946,(R Z7108 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u111 Z738 111),(R (R Z4369 u32 32) u96 96),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R Z1417 u32 32),(R Z5360 u124 124),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2300,Z6374,Z2300,Z2300⟩,⟨(R u111 Z3245 111),Z7278,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R Z7587 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4588 u42 42),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1712,(R (R Z5617 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u53 Z2725 53),(R Z6742 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3806,Z7757,(R u78 Z269 78)⟩,⟨Z1157,(R (R Z4979 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1937,(R (R Z5770 u42 42) u112 112),Z1937,Z1937⟩,⟨(R Z2885 u64 64),(R Z6978 u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z544,Z4176,Z544,Z544⟩,⟨Z1316,(R (R Z5195 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2131,(R Z6100 u64 64),Z2131,Z2131⟩,⟨(R u57 Z3011 57),(R (R Z7144 u64 64) u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z767,Z4408,Z767,Z767⟩,⟨(R Z1471 u13 13),(R (R (R Z5433 u32 32) u42 42) u96 96),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u111 (R u103 Z2441 103) 111),Z6456,(R u111 (R u103 Z2441 103) 111),(R u111 (R u103 Z2441 103) 111)⟩,⟨Z3341,Z7421,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,(R Z7639 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4638 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1788 u39 39),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2744 117),(R Z6805 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3861,Z7806,(R u4 Z339 4)⟩,⟨Z1180,Z5000,Z1180,Z1180⟩,⟨(R Z1974 u110 110),(R (R Z5825 u114 114) u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2907,(R Z7026 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z589 68),Z4236,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1363,(R (R Z5245 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u111 Z2216 111),Z6178,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R Z3075 u64 64),Z7193,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z864,(R (R (R Z4442 u32 32) u96 96) u112 112),Z864,Z864⟩,⟨(R (R Z1524 u14 14) u32 32),Z5479,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6529 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,(R Z7452 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3692,Z7673,(R u68 Z161 68)⟩,⟨Z1101,(R Z4679 u114 114),Z1101,Z1101⟩,⟨(R u4 Z1834 4),(R (R Z5649 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),Z6872,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3883,(R (R Z7839 u64 64) u110 110),(R u68 Z377 68)⟩,⟨Z1221,(R (R Z5044 u114 114) u124 124),Z1221,Z1221⟩,⟨(R u111 (R u103 Z2023 103) 111),Z5954,(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,⟨(R u121 Z2930 121),(R Z7076 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z4300,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨Z1386,Z5338,Z1386,Z1386⟩,⟨Z2242,Z6306,Z2242,Z2242⟩,⟨(R Z3182 u64 64),Z7242,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z4462 u32 32) u96 96),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1566,(R (R Z5517 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2649,(R Z6626 u64 64),Z2649,Z2649⟩,⟨Z3471,Z7481,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,(R Z7556 u64 64),(R u1 Z16 1)⟩,⟨Z970,Z4508,Z970,Z970⟩,⟨(R Z1602 u96 96),(R (R (R Z5595 u32 32) u96 96) u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2684,(R (R Z6698 u64 64) u110 110),Z2684,Z2684⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3761,Z7721,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1128,Z4929,Z1128,Z1128⟩,⟨(R u117 Z1903 117),(R Z5756 u42 42),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2843 117),Z6934,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,⟨(R u121 Z1280 121),(R (R Z5126 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R (R Z7117 u64 64) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u77 Z742 77),Z4374,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1422,(R (R Z5376 u42 42) u114 114),Z1422,Z1422⟩,⟨(R Z2320 u13 13),Z6394,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u111 Z3256 111),(R Z7286 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7601 u110 110),Z35⟩,⟨(R u68 Z1010 68),Z4604,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1736 u42 42),(R (R Z5621 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2729 53),Z6752,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z289,Z3828,(R (R Z7765 u64 64) u110 110),Z289⟩,⟨Z1162,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1162,Z1162⟩,⟨Z1948,(R (R (R Z5776 u42 42) u114 114) u124 124),Z1948,Z1948⟩,⟨Z2895,Z6987,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z551 4),Z4192,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1335 u74 74),Z5210,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6118 u74 74),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u57 Z3015 57),(R (R Z7157 u64 64) u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4424 u32 32) u96 96),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u77 Z1479 77),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u111 (R u103 Z2445 103) 111),Z6474,(R u111 (R u103 Z2445 103) 111),(R u111 (R u103 Z2445 103) 111)⟩,⟨Z3355,Z7429,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,Z7644,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4650 u112 112) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z1802 103),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2750 117),Z6819,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3866,(R Z7817 u64 64),(R u4 Z346 4)⟩,⟨Z1195,(R (R Z5015 u42 42) u114 114),Z1195,Z1195⟩,⟨(R u111 (R u103 Z2005 103) 111),(R (R Z5838 u112 112) u114 114),(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,⟨Z2911,(R (R Z7033 u64 64) u110 110),Z2911,Z2911⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),Z4248,(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨Z1368,(R (R Z5270 u42 42) u112 112),Z1368,Z1368⟩,⟨(R u111 Z2222 111),Z6198,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7200,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z887,(R (R (R Z4448 u32 32) u96 96) u114 114),Z887,Z887⟩,⟨Z1533,(R Z5494 u114 114),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6562,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,(R Z7460 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,(R Z7681 u64 64),(R u68 Z165 68)⟩,⟨Z1108,(R Z4686 u114 114),Z1108,Z1108⟩,⟨(R u68 Z1848 68),(R Z5663 u42 42),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2783 117),(R Z6883 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z387,(R Z3935 u42 42),(R Z7848 u64 64),Z387⟩,⟨Z1231,(R Z5054 u124 124),Z1231,Z1231⟩,⟨Z2042,Z5974,Z2042,Z2042⟩,⟨(R u121 Z2934 121),(R (R Z7081 u64 64) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z705,Z4314,Z705,Z705⟩,⟨Z1390,(R (R Z5344 u32 32) u96 96),Z1390,Z1390⟩,⟨(R Z2264 u42 42),Z6322,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3206,(R Z7247 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z926,(R (R Z4466 u32 32) u96 96),Z926,Z926⟩,⟨Z1570,Z5528,Z1570,Z1570⟩,⟨Z2661,Z6646,Z2661,Z2661⟩,⟨Z3491,(R Z7488 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7567,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R (R Z4564 u42 42) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1663 1),(R (R (R Z5609 u32 32) u42 42) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6716,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3776,(R Z7728 u110 110),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1134,(R Z4949 u124 124),Z1134,Z1134⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5761 u42 42) u112 112),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2847 117),Z6944,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z518,Z4142,Z518,Z518⟩,⟨Z1299,(R Z5149 u42 42),Z1299,Z1299⟩,⟨(R u121 Z2112 121),Z6066,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2979 121),(R (R Z7127 u64 64) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u111 (R u77 Z746 77) 111),Z4386,(R u111 (R u77 Z746 77) 111),(R u111 (R u77 Z746 77) 111)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5389,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2350,Z6418,Z2350,Z2350⟩,⟨(R (R Z3311 u112 112) u124 124),Z7400,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,Z7621,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z4616,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1760,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1760,Z1760⟩,⟨(R u53 Z2736 53),Z6781,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3835,(R Z7783 u110 110),(R Z304 u39 39)⟩,⟨Z1167,(R (R (R Z4988 u32 32) u96 96) u124 124),Z1167,Z1167⟩,⟨Z1957,(R (R Z5786 u42 42) u124 124),Z1957,Z1957⟩,⟨Z2899,(R Z6997 u110 110),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4203 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1339 u74 74),(R (R (R Z5237 u32 32) u42 42) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6138 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u121 Z3039 121),(R (R Z7162 u64 64) u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z786 78),(R (R (R Z4432 u32 32) u42 42) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1495,(R (R Z5441 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2467,(R Z6492 u64 64),Z2467,Z2467⟩,⟨Z3373,Z7435,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3647,(R Z7648 u110 110),(R u4 Z152 4)⟩,⟨Z1076,(R Z4658 u112 112),Z1076,Z1076⟩,⟨Z1815,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1815,Z1815⟩,⟨(R u53 Z2754 53),(R Z6825 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3875,(R Z7826 u64 64),(R u4 Z353 4)⟩,⟨(R Z1206 u32 32),(R Z5023 u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u103 Z2010 103),(R Z5845 u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2918 57),(R Z7044 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R Z4264 u32 32) u96 96),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨Z1374,(R Z5310 u124 124),Z1374,Z1374⟩,⟨(R u111 Z2226 111),Z6214,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7223 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z891,(R (R Z4454 u32 32) u96 96),Z891,Z891⟩,⟨(R u78 Z1543 78),(R Z5506 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2582,Z6578,Z2582,Z2582⟩,⟨Z3424,(R Z7470 u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3729,Z7691,(R u68 Z169 68)⟩,⟨Z1115,(R Z4698 u124 124),Z1115,Z1115⟩,⟨(R u68 Z1857 68),(R Z5667 u42 42),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2805 u114 114),(R Z6892 u74 74),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4071 u32 32) u96 96),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1235,(R (R Z5089 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2052 u39 39),Z5986,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2938 121),(R (R Z7091 u74 74) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z722,(R (R Z4320 u32 32) u96 96),Z722,Z722⟩,⟨Z1394,(R (R Z5348 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2272,Z6342,Z2272,Z2272⟩,⟨Z3211,(R Z7256 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z941,Z4482,Z941,Z941⟩,⟨(R Z1574 u32 32),Z5555,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2667,Z6666,Z2667,Z2667⟩,⟨Z3500,Z7504,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38834 ok38834)
