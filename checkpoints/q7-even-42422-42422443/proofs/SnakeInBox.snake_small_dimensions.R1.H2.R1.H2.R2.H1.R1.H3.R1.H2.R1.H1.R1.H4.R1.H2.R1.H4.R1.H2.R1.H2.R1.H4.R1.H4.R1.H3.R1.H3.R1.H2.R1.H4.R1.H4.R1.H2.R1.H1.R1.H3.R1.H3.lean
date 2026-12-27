import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s23413 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 139646433230855) (lf 90119) (lf 90119)) (node (lf 34637904994343) (lf 1144040757646032998) (lf 34637904994343) (lf 34637904994343)) (node (lf 66526963769369) (lf 1153011674492731412) (lf 66526963769369) (lf 66526963769369)) (lf 17249018097)) (node (node (lf 9597722763) (lf 1080958476085919788) (lf 9597722763) (lf 9597722763)) (node (lf 16577405095) (lf 1022425977802244128) (lf 16577405095) (lf 16577405095)) (node (lf 136905372803241) (lf 140752387751958) (lf 136905372803241) (lf 136905372803241)) (lf 3457357)) (node (node (lf 2214797333) (lf 9150548933142830039098) (lf 2214797333) (lf 2214797333)) (node (lf 17248493729) (lf 124807723745348) (lf 17248493729) (lf 17248493729)) (node (lf 1974385) (lf 1044957170078908448) (lf 1974385) (lf 1974385)) (lf 3383707)) (node (node (lf 56628003282983) (lf 1117010363385856086) (lf 56628003282983) (lf 56628003282983)) (node (lf 122059348295822) (lf 8559964868217642598414) (lf 122059348295822) (lf 122059348295822)) (node (lf 2040055) (lf 1044957171689521208) (lf 2040055) (lf 2040055)) (lf 1144016568860000314))) (node (node (node (lf 1204363) (lf 131950456045680) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 140754333827084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 17114587351) (lf 1153025968144105492) (lf 17114587351) (lf 17114587351)) (lf 3326221)) (node (node (lf 774698310208405636) (lf 837765194645454894) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8120639513) (lf 1022435873675477028) (lf 8120639513) (lf 8120639513)) (node (lf 811051) (lf 1044919782925107226) (lf 811051) (lf 811051)) (lf 3391835)) (node (node (lf 1269787) (lf 1080966172667314234) (lf 1269787) (lf 1269787)) (node (lf 12027664485213765386246) (lf 17181925456) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1085498367919587504) (lf 1044925280483246116) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 94564442800135)) (node (node (lf 3825541157) (lf 6711672922) (lf 3825541157) (lf 3825541157)) (node (lf 6107619411) (lf 1153011674090078222) (lf 6107619411) (lf 6107619411)) (node (lf 136905775325369) (lf 17181687868) (lf 136905775325369) (lf 136905775325369)) (lf 136348368306252))) (node (node (node (lf 188423) (lf 837764093791649836) (lf 188423) (lf 188423)) (node (lf 11879702673) (lf 1022435872601735188) (lf 11879702673) (lf 11879702673)) (node (lf 107598678076771388835266596) (lf 720658409120333846) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375405)) (node (node (lf 5436219409) (lf 95663954804782) (lf 5436219409) (lf 5436219409)) (node (lf 1126004372998078634) (lf 124806381404208) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1663147) (lf 1153012774809681952) (lf 1663147) (lf 1663147)) (lf 3211625)) (node (node (lf 1220749) (lf 117654455763020) (lf 1220749) (lf 1220749)) (node (lf 5436416069) (lf 1153003977374351372) (lf 5436416069) (lf 5436416069)) (node (lf 2056437) (lf 828759092486406192) (lf 2056437) (lf 2056437)) (lf 95666437881902)) (node (node (lf 3154485291) (lf 1144046255204073562) (lf 3154485291) (lf 3154485291)) (node (lf 16443449541) (lf 999903580410855438) (lf 16443449541) (lf 16443449541)) (node (lf 9445854496202495295672) (lf 1044943972181082182) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1117010364258517078))) (node (node (node (lf 1384583) (lf 963864884968865836) (lf 1384583) (lf 1384583)) (node (lf 4094058533) (lf 1022418280818081818) (lf 4094058533) (lf 4094058533)) (node (lf 66527500755045) (lf 1153022669743390742) (lf 66527500755045) (lf 66527500755045)) (lf 3391803)) (node (node (lf 14161240211) (lf 9372026949020989390894) (lf 14161240211) (lf 14161240211)) (node (lf 17114325179) (lf 140754334187576) (lf 17114325179) (lf 17114325179)) (node (lf 7584211047) (lf 855771895499833376) (lf 7584211047) (lf 7584211047)) (lf 3252619)) (node (node (lf 1319065) (lf 131948912345164) (lf 1319065) (lf 1319065)) (node (lf 6107521035) (lf 999903580276637708) (lf 6107521035) (lf 6107521035)) (node (lf 8121131109) (lf 122057602498608) (lf 8121131109) (lf 8121131109)) (lf 102263507599418)) (node (node (lf 33538393350157) (lf 139646433460320) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804250415303) (lf 999881590580625428) (lf 135804250415303) (lf 135804250415303)) (lf 1720444884832141374) (lf 136348502523994)))) (node (node (node (node (lf 286731) (lf 136348368306276) (lf 286731) (lf 286731)) (node (lf 61027123585039) (lf 1144050653250683000) (lf 61027123585039) (lf 61027123585039)) (node (lf 14564384969) (lf 828743699323617300) (lf 14564384969) (lf 14564384969)) (lf 3514795)) (node (node (lf 10403045515) (lf 8855473077860397006892) (lf 10403045515) (lf 10403045515)) (node (lf 12013854871) (lf 138003608764448) (lf 12013854871) (lf 12013854871)) (node (lf 1117020816129196200) (lf 7969714100451206758426) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3260753)) (node (node (lf 5972959257) (lf 1035930175722438714) (lf 5972959257) (lf 5972959257)) (node (lf 140750240546976) (lf 140752723673156) (lf 140750240546976) (lf 140750240546976)) (node (lf 62129454063665) (lf 6789194542823244169252) (lf 62129454063665) (lf 62129454063665)) (lf 3506559)) (node (node (lf 127005338443943) (lf 1117010363385905238) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770662473870) (lf 7969687072256372719630) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577781975) (lf 104458973855804) (lf 16577781975) (lf 16577781975)) (lf 117656804573260))) (node (node (node (lf 1597587) (lf 1144046255808168048) (lf 1597587) (lf 1597587)) (node (lf 8781505959233624260750) (lf 1022425976594284558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 193520556769312) (lf 140752387735572) (lf 193520556769312) (lf 193520556769312)) (lf 3277077)) (node (node (lf 11745222795) (lf 9150422825756193669166) (lf 11745222795) (lf 11745222795)) (node (lf 2039993) (lf 140754334023716) (lf 2039993) (lf 2039993)) (node (lf 1941731) (lf 1153025968546758682) (lf 1941731) (lf 1941731)) (lf 3539291)) (node (node (lf 12550627475) (lf 8855473085556978401338) (lf 12550627475) (lf 12550627475)) (node (lf 15503794375) (lf 140754334449752) (lf 15503794375) (lf 15503794375)) (node (lf 974965) (lf 1153025969217847332) (lf 974965) (lf 974965)) (lf 1080958477495304236)) (node (node (lf 7046897705) (lf 8322285658) (lf 7046897705) (lf 7046897705)) (node (lf 1728707) (lf 828740400788733966) (lf 1728707) (lf 1728707)) (node (lf 136905641238745) (lf 972881979022901310) (lf 136905641238745) (lf 136905641238745)) (lf 139646433067013))) (node (node (node (lf 1237127) (lf 837764095402262572) (lf 1237127) (lf 1237127)) (node (lf 16174686381) (lf 1022405086409916438) (lf 16174686381) (lf 16174686381)) (node (lf 108203214782563847118798886) (lf 1153009475603660822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359023)) (node (node (lf 10805715085) (lf 1116988373153300526) (lf 10805715085) (lf 10805715085)) (node (lf 9224227823600260169882) (lf 1022435874480783408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389533805) (lf 8560081971703559094304) (lf 8389533805) (lf 8389533805)) (lf 3457387)) (node (node (lf 4228128795) (lf 117656066375756) (lf 4228128795) (lf 4228128795)) (node (lf 7047094345) (lf 720652910220017676) (lf 7047094345) (lf 7047094345)) (node (lf 2056439) (lf 855780690384879664) (lf 2056439) (lf 2056439)) (lf 1116988374025961518)) (node (node (lf 11745468587) (lf 126450683117664) (lf 11745468587) (lf 11745468587)) (node (lf 2007189) (lf 1153030365788028942) (lf 2007189) (lf 2007189)) (lf 1007707) (lf 117656804884566))) (node (node (node (lf 1384581) (lf 94564711612460) (lf 1384581) (lf 1384581)) (node (lf 4094107669) (lf 1022435873004388378) (lf 4094107669) (lf 4094107669)) (node (lf 62129454243881) (lf 122055857504278) (lf 62129454243881) (lf 62129454243881)) (lf 3522875)) (node (node (lf 1220755) (lf 102260621803578) (lf 1220755) (lf 1220755)) (node (lf 12819325103) (lf 15234367548) (lf 12819325103) (lf 12819325103)) (node (lf 7449927727) (lf 7305793446681575456800) (lf 7449927727) (lf 7449927727)) (lf 3449251)) (node (node (lf 12013838499) (lf 1117019159478976588) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 7010429358823966933006) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 1153049059767681072) (lf 958565) (lf 958565)) (lf 102263641899066)) (node (node (lf 90673421238057828838834188) (lf 1144040757645852772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609976631447) (lf 6789122476433113088020) (lf 122609976631447) (lf 122609976631447)) (lf 141304358953151) (lf 139646903238746)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943849737030778894) (lf 1022418279878557708) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16711885001) (lf 1153022669609173012) (lf 16711885001) (lf 16711885001)) (lf 3227913)) (node (node (lf 13624369291) (lf 1080958476891324460) (lf 13624369291) (lf 13624369291)) (node (lf 855785096216887446) (lf 1022408385884373028) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 893027) (lf 792718200839471130) (lf 893027) (lf 893027)) (lf 3490135)) (node (node (lf 12416393367) (lf 1144016568389943354) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 1044959921408114758) (lf 4765294659) (lf 4765294659)) (node (lf 13577312604388730732592) (lf 828752495416639524) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 837764097616855084)) (node (node (lf 15503581351) (lf 9150621006130030886998) (lf 15503581351) (lf 15503581351)) (node (lf 53331750395921) (lf 7010483402019495477262) (lf 53331750395921) (lf 53331750395921)) (node (lf 66527500640313) (lf 140750239547452) (lf 66527500640313) (lf 66527500640313)) (lf 9060483148))) (node (node (node (lf 172037) (lf 1144050653854679160) (lf 172037) (lf 172037)) (node (lf 62125695672337) (lf 140754333843470) (lf 62125695672337) (lf 62125695672337)) (node (lf 827491) (lf 999883789738131478) (lf 827491) (lf 827491)) (lf 3211543)) (node (node (lf 2214731791) (lf 95663552036910) (lf 2214731791) (lf 2214731791)) (node (lf 1531963) (lf 1022421580158320678) (lf 1531963) (lf 1531963)) (node (lf 1958115) (lf 140752387784730) (lf 1958115) (lf 1958115)) (lf 3490145)) (node (node (lf 10805797005) (lf 9150666026733141884986) (lf 10805797005) (lf 10805797005)) (node (lf 127008023044291) (lf 5903597691702104670220) (lf 127008023044291) (lf 127008023044291)) (node (lf 974947) (lf 792724797909237798) (lf 974947) (lf 974947)) (lf 94566926483500)) (node (node (lf 15637749927) (lf 136347495727194) (lf 15637749927) (lf 15637749927)) (node (lf 1777875) (lf 855761998687207438) (lf 1777875) (lf 1777875)) (node (lf 141303956185273) (lf 999917877283455038) (lf 141303956185273) (lf 141303956185273)) (lf 117656670388310))) (node (node (node (lf 335889) (lf 837764097012875308) (lf 335889) (lf 335889)) (node (lf 8855234388183685070992) (lf 1022424877619511318) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 128108608413863) (lf 1153011674626949142) (lf 128108608413863) (lf 128108608413863)) (lf 3260721)) (node (node (lf 1543675923) (lf 95665833902126) (lf 1543675923) (lf 1543675923)) (node (lf 8389107757) (lf 140754334122032) (lf 8389107757) (lf 8389107757)) (node (lf 7315693645) (lf 8560118000500578123808) (lf 7315693645) (lf 7315693645)) (lf 3441009)) (node (node (lf 1812127759) (lf 126450683035724) (lf 1812127759) (lf 1812127759)) (node (lf 15638012103) (lf 1153009474932572172) (lf 15638012103) (lf 15638012103)) (node (lf 2056403) (lf 972874282441343024) (lf 2056403) (lf 2056403)) (lf 1144009971790233646)) (node (node (lf 11745452195) (lf 1117019159478976608) (lf 11745452195) (lf 11745452195)) (node (lf 48934106587207) (lf 140752387686414) (lf 48934106587207) (lf 48934106587207)) (lf 1711436586065756268) (lf 9060483162))) (node (node (node (lf 1646737) (lf 94566322225196) (lf 1646737) (lf 1646737)) (node (lf 11363716799950563344404) (lf 140754333941786) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 66528037642313) (lf 855766397941694486) (lf 66528037642313) (lf 66528037642313)) (lf 3227973)) (node (node (lf 14429659287) (lf 1080966172667117626) (lf 14429659287) (lf 14429659287)) (node (lf 12819308721) (lf 127558583386172) (lf 12819308721) (lf 12819308721)) (node (lf 1974511) (lf 7969885240535582031904) (lf 1974511) (lf 1974511)) (lf 3375485)) (node (node (lf 6778298403) (lf 1144046255204073548) (lf 6778298403) (lf 6778298403)) (node (lf 14966939847) (lf 5903633721598635327502) (lf 14966939847) (lf 14966939847)) (node (lf 8121147495) (lf 1044936275599523896) (lf 8121147495) (lf 8121147495)) (lf 1035930177937129530)) (node (node (lf 792728653582860428) (lf 136347764326500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571270) (lf 7969714097152671875092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445881521099734106334) (lf 126452763508832)))) (node (node (node (node (lf 1138823) (lf 126452763689062) (lf 1138823) (lf 1138823)) (node (lf 105015240155279) (lf 1022435872064864268) (lf 105015240155279) (lf 105015240155279)) (node (lf 1558312547387064346) (lf 1044916484390223892) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3195149)) (node (node (lf 9887797105876965343236) (lf 1144008871808827436) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1107989974287171734) (lf 124805576097828) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1007727) (lf 1153022670011826202) (lf 1007727) (lf 1007727)) (lf 3277145)) (node (node (lf 12416458905) (lf 1116994970223116346) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 15235530832) (lf 1613893) (lf 1613893)) (node (lf 141303419347121) (lf 1153022670682914852) (lf 141303419347121) (lf 141303419347121)) (lf 963864887183458348)) (node (node (lf 3288670247) (lf 9372026971011221946454) (lf 3288670247) (lf 3288670247)) (node (lf 12396716465226405969936) (lf 1153009475066789902) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303956300009) (lf 17180524604) (lf 141303956300009) (lf 141303956300009)) (lf 126452763508812))) (node (node (node (lf 1220741) (lf 139647037456508) (lf 1220741) (lf 1220741)) (node (lf 11216124826914660876304) (lf 1022418280415428628) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1859747) (lf 6789122477532624715798) (lf 1859747) (lf 1859747)) (lf 3244321)) (node (node (lf 3288473613) (lf 963865984212058158) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550665754) (lf 140752723427366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859787) (lf 999889287967440928) (lf 1859787) (lf 1859787)) (lf 3457381)) (node (node (lf 1269901) (lf 9372062984415078187066) (lf 1269901) (lf 1269901)) (node (lf 4899528773) (lf 5903624713299868942348) (lf 4899528773) (lf 4899528773)) (node (lf 811059) (lf 1153022670817132582) (lf 811059) (lf 811059)) (lf 837765197262700590)) (node (node (lf 12416589993) (lf 126452159529050) (lf 12416589993) (lf 12416589993)) (node (lf 14161584277) (lf 1044913185855340558) (lf 14161584277) (lf 14161584277)) (node (lf 9445854497302812360888) (lf 1153049060707205182) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1035945570965700694))) (node (node (node (lf 79791760605869320014184452) (lf 1080958476085723180) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466531) (lf 1044959918186889238) (lf 1466531) (lf 1466531)) (node (lf 9076843046387410583718) (lf 1153018271696814102) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227961)) (node (node (lf 10403111059) (lf 1035923580129165358) (lf 10403111059) (lf 10403111059)) (node (lf 8523341883) (lf 124806918438968) (lf 8523341883) (lf 8523341883)) (node (lf 7315497005) (lf 87966299422752) (lf 7315497005) (lf 7315497005)) (lf 3359091)) (node (node (lf 1318945) (lf 6711672908) (lf 1318945) (lf 1318945)) (node (lf 1044953874296258756) (lf 1153018271025725452) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1728691) (lf 999903582692556848) (lf 1728691) (lf 1728691)) (lf 102263641702458)) (node (node (lf 12550758539) (lf 131949717749856) (lf 12550758539) (lf 12550758539)) (node (lf 12618104419557713690646) (lf 675621311992741908) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 14020088513050675347516) (lf 131950321729626))) (node (node (node (lf 7379454317793767374980) (lf 1116987273641721900) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819308711) (lf 1022418281220735008) (lf 12819308711) (lf 12819308711)) (node (lf 132506789404873) (lf 122055857668118) (lf 132506789404873) (lf 132506789404873)) (lf 3227975)) (node (node (lf 1677910037) (lf 963872580879171642) (lf 1677910037) (lf 1677910037)) (node (lf 17248542897) (lf 1022435875420307518) (lf 17248542897) (lf 17248542897)) (node (lf 16040911023) (lf 122056528756768) (lf 16040911023) (lf 16040911023)) (lf 3473789)) (node (node (lf 92370051022980) (lf 117654187360342) (lf 92370051022980) (lf 92370051022980)) (node (lf 14966907023) (lf 7010438366023221690382) (lf 14966907023) (lf 14966907023)) (node (lf 7986798679) (lf 122058139369528) (lf 7986798679) (lf 7986798679)) (lf 102262903357445)) (node (node (lf 1062944631225090188) (lf 1080990362728530022) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 7010501419716539875348) (lf 1777753) (lf 1777753)) (lf 9408965512754617893054) (lf 8322285573))))) (node (node (node (node (node (lf 155655) (lf 126452763508836) (lf 155655) (lf 155655)) (node (lf 26941189316623) (lf 1117024657305698416) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691792317210438467608) (lf 792714902304587796) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141304291852528)) (node (node (lf 10403029131) (lf 1116987273641754668) (lf 10403029131) (lf 10403029131)) (node (lf 16577405079) (lf 124805307826208) (lf 16577405079) (lf 16577405079)) (node (lf 1117024664621465800) (lf 1153049058022850582) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3490125)) (node (node (lf 3825410069) (lf 963872583160873018) (lf 3825410069) (lf 3825410069)) (node (lf 17248428193) (lf 1022435875822960708) (lf 17248428193) (lf 17248428193)) (node (lf 62129856913457) (lf 140752387833888) (lf 62129856913457) (lf 62129856913457)) (lf 3408255)) (node (node (lf 10846892702916925472774) (lf 117656066408534) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130855441318030) (lf 1153003977508569102) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114783975) (lf 140752388030520) (lf 17114783975) (lf 17114783975)) (lf 1144016568389681159))) (node (node (node (lf 1335435) (lf 1144046255204073477) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 1022405085873045518) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 17047478486) (lf 122055723450388) (lf 17047478486) (lf 17047478486)) (lf 3162383)) (node (node (lf 1171471) (lf 837765194913890350) (lf 1171471) (lf 1171471)) (node (lf 1405189058262794264) (lf 124809469263908) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 614443) (lf 140747823611930) (lf 614443) (lf 614443)) (lf 3440987)) (node (node (lf 6107127827) (lf 1116994970223149114) (lf 6107127827) (lf 6107127827)) (node (lf 98531217821732469624815622) (lf 124809469689944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153054011731837104) (lf 140748494700580) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 94566926286892)) (node (node (lf 7046766629) (lf 126450683084890) (lf 7046766629) (lf 7046766629)) (node (lf 5839151123) (lf 1153012773601722382) (lf 5839151123) (lf 5839151123)) (node (lf 141303956283625) (lf 140753058463804) (lf 141303956283625) (lf 141303956283625)) (lf 136348502523980))) (node (node (node (lf 319495) (lf 7896044227642150830124) (lf 319495) (lf 319495)) (node (lf 16174686383) (lf 1044959918052671508) (lf 16174686383) (lf 16174686383)) (node (lf 1892455) (lf 7969714098252183502870) (lf 1892455) (lf 1892455)) (lf 3440941)) (node (node (lf 9731956877) (lf 95664223240238) (lf 9731956877) (lf 9731956877)) (node (lf 1126004372998078618) (lf 138000520937520) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224444023323630321834) (lf 792721499374354464) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359083)) (node (node (lf 87971266199692) (lf 1035945568885194828) (lf 87971266199692) (lf 87971266199692)) (node (lf 5973286981) (lf 1153006176397639692) (lf 5973286981) (lf 5973286981)) (node (lf 2007267) (lf 999900284157624368) (lf 2007267) (lf 2007267)) (lf 95666437914670)) (node (node (lf 3959791659) (lf 136347764326490) (lf 3959791659) (lf 3959791659)) (node (lf 16443449493) (lf 8560145012202737745934) (lf 16443449493) (lf 16443449493)) (node (lf 2056315) (lf 17181687888) (lf 2056315) (lf 2056315)) (lf 1117010363385823239))) (node (node (node (lf 1646727) (lf 9150548925446248644652) (lf 1646727) (lf 1646727)) (node (lf 4094058517) (lf 124804905009178) (lf 4094058517) (lf 4094058517)) (node (lf 57731273498697) (lf 855766396733718550) (lf 57731273498697) (lf 57731273498697)) (lf 3440955)) (node (node (lf 7748434236364146507923) (lf 1116988373421981742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564847) (lf 124807320944700) (lf 1564847) (lf 1564847)) (node (lf 8523751535) (lf 7969849211738563002400) (lf 8523751535) (lf 8523751535)) (lf 3375481)) (node (node (lf 1319057) (lf 136347495727180) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 1153025967607234572) (lf 1663171) (lf 1663171)) (node (lf 991349) (lf 140749300170800) (lf 991349) (lf 991349)) (lf 102261024309253)) (node (node (lf 33538124849165) (lf 1080990361923141732) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441649815) (lf 1153003977911222292) (lf 119311441649815) (lf 119311441649815)) (lf 1720444884832075838) (lf 8926494810)))) (node (node (node (node (lf 548875) (lf 8926494820) (lf 548875) (lf 548875)) (node (lf 91277957943850287122169894) (lf 1022405085738827788) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16711885015) (lf 7010591491709087449108) (lf 16711885015) (lf 16711885015)) (lf 3383707)) (node (node (lf 11476787339) (lf 9150620983040286703660) (lf 11476787339) (lf 11476787339)) (node (lf 12819161239) (lf 1044959918857977888) (lf 12819161239) (lf 12819161239)) (node (lf 9150666052579047833768) (lf 999887088541499418) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342673)) (node (node (lf 5973155865) (lf 1080966172667232314) (lf 5973155865) (lf 5973155865)) (node (lf 140750240481440) (lf 140754334285892) (lf 140750240481440) (lf 140750240481440)) (node (lf 13577312605488510992464) (lf 792723698397610020) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539327)) (node (node (lf 11745419427) (lf 117656066457686) (lf 11745419427) (lf 11745419427)) (node (lf 53331750395977) (lf 999883789201260558) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023655) (lf 972881979022753852) (lf 2023655) (lf 2023655)) (lf 9060433996))) (node (node (node (lf 1597603) (lf 136348368339064) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 124804099866638) (lf 1450033) (lf 1450033)) (node (lf 193520556703776) (lf 5903651740395191353366) (lf 193520556703776) (lf 193520556703776)) (lf 3293461)) (node (node (lf 783705509597364358) (lf 837765196524503086) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711622825) (lf 1022413883576811558) (lf 16711622825) (lf 16711622825)) (node (lf 2056429) (lf 122056126103578) (lf 2056429) (lf 2056429)) (lf 3318163)) (node (node (lf 12550627467) (lf 9150620990736868098106) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 127558584352872) (lf 127008023060679) (lf 127008023060679)) (node (lf 958563) (lf 140748494864420) (lf 958563) (lf 958563)) (lf 1080958476085460999)) (node (node (lf 11342766245) (lf 139646433230938) (lf 11342766245) (lf 11342766245)) (node (lf 1728659) (lf 7010591488410552565774) (lf 1728659) (lf 1728659)) (node (lf 136905641238713) (lf 122058542022718) (lf 136905641238713) (lf 136905641238713)) (lf 139646903238732))) (node (node (node (lf 1368199) (lf 8486340038001930223660) (lf 1368199) (lf 1368199)) (node (lf 132503030833297) (lf 1022407285433204758) (lf 132503030833297) (lf 132503030833297)) (node (lf 108203214782563297027211302) (lf 6789140491931134230550) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408175)) (node (node (lf 11879456909) (lf 95665833852974) (lf 11879456909) (lf 11879456909)) (node (lf 4094124077) (lf 124809469362224) (lf 4094124077) (lf 4094124077)) (node (lf 7584194637) (lf 1153018272367902752) (lf 7584194637) (lf 7584194637)) (lf 3285391)) (node (node (lf 2214780943) (lf 1144031961552699468) (lf 2214780943) (lf 2214780943)) (node (lf 7047159881) (lf 7231844329804901122060) (lf 7047159881) (lf 7047159881)) (node (lf 2023651) (lf 882802288551755824) (lf 2023651) (lf 2023651)) (lf 1116988374160179246)) (node (node (lf 11611234467) (lf 136347495727200) (lf 11611234467) (lf 11611234467)) (node (lf 16443285653) (lf 1044913185855504398) (lf 16443285653) (lf 16443285653)) (lf 1007675) (lf 1144031962022789206))) (node (node (node (lf 1646725) (lf 1035922479141044268) (lf 1646725) (lf 1646725)) (node (lf 3825508373) (lf 138003608715290) (lf 3825508373) (lf 3825508373)) (node (lf 66528037642341) (lf 1044917583901851670) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 1253525) (lf 102261024456762) (lf 1253525) (lf 1253525)) (node (lf 17114325179) (lf 124809065988156) (lf 17114325179) (lf 17114325179)) (node (lf 8523735087) (lf 882793493264105504) (lf 8523735087) (lf 8523735087)) (lf 3473785)) (node (node (lf 12013854883) (lf 126452159529036) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 999880490666328078) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 855785088431390776) (lf 2040053) (lf 2040053)) (lf 1035930175722176517)) (node (node (lf 97318390292645) (lf 1117024657037197412) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804653068487) (lf 720657308266528788) (lf 135804653068487) (lf 135804653068487)) (lf 141304358887647) (lf 139646433181703)))) (node (node (node (node (lf 1138821) (lf 1080990363332509798) (lf 1138821) (lf 1138821)) (node (lf 97318524510351) (lf 124803965485068) (lf 97318524510351) (lf 97318524510351)) (node (lf 16711884953) (lf 855765297222090772) (lf 16711884953) (lf 16711884953)) (lf 3260681)) (node (node (lf 7453250302387237781643) (lf 9372026947921477763116) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974287270054) (lf 1022413883442593828) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 893003) (lf 999895884634652698) (lf 893003) (lf 893003)) (lf 3178841)) (node (node (lf 14563877015) (lf 102261293056058) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 140752723689542) (lf 13356277955) (lf 13356277955)) (node (lf 132507192074417) (lf 7010591500505180471332) (lf 132507192074417) (lf 132507192074417)) (lf 837764092583575559)) (node (node (lf 8486285992611741450374) (lf 1035945570361720918) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843418129) (lf 720654011073822734) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872496543863466164312) (lf 140750642249788) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 8926298188))) (node (node (node (lf 303109) (lf 139646433460229) (lf 303109) (lf 303109)) (node (lf 11215841098488869093392) (lf 1022405086275698708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 843875) (lf 8559982887014198624278) (lf 843875) (lf 843875)) (lf 3227927)) (node (node (lf 3288473615) (lf 95663954690094) (lf 3288473615) (lf 3288473615)) (node (lf 34638710399003) (lf 1022425978204897318) (lf 34638710399003) (lf 34638710399003)) (node (lf 2056431) (lf 6125057710773940551712) (lf 2056431) (lf 2056431)) (lf 3514795)) (node (node (lf 1319067) (lf 1080966173472718906) (lf 1319067) (lf 1319067)) (node (lf 15503909063) (lf 6051171644292049518604) (lf 15503909063) (lf 15503909063)) (node (lf 974931) (lf 8560081975002093977638) (lf 974931) (lf 974931)) (lf 94566321848327)) (node (node (lf 11879653541) (lf 8322318426) (lf 11879653541) (lf 11879653541)) (node (lf 14564352197) (lf 78070694772750) (lf 14564352197) (lf 14564352197)) (node (lf 141303956054201) (lf 1153040264614051902) (lf 141303956054201) (lf 141303956054201)) (lf 117656670437462))) (node (node (node (lf 335897) (lf 9371783753541599313964) (lf 335897) (lf 335897)) (node (lf 1466419) (lf 1022425977131155478) (lf 1466419) (lf 1466419)) (node (lf 131407143297191) (lf 1153012774138593302) (lf 131407143297191) (lf 131407143297191)) (lf 3309873)) (node (node (lf 1812111379) (lf 1144009971320225838) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 124806918275128) (lf 1564735) (lf 1564735)) (node (lf 7315693613) (lf 1153022670414479392) (lf 7315693613) (lf 7315693613)) (lf 3457393)) (node (node (lf 4228079639) (lf 136347495645260) (lf 4228079639) (lf 4228079639)) (node (lf 14564270277) (lf 1153011673955860492) (lf 14564270277) (lf 14564270277)) (node (lf 2056371) (lf 122057602334768) (lf 2056371) (lf 2056371)) (lf 1144009971319816199)) (node (node (lf 12550791339) (lf 126452159529056) (lf 12550791339) (lf 12550791339)) (node (lf 48934106488855) (lf 1153049057485979662) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347516) (lf 8926298202))) (node (node (node (lf 1384601) (lf 1144008871808548908) (lf 1384601) (lf 1384601)) (node (lf 12819308723) (lf 1022407286104293408) (lf 12819308723) (lf 12819308723)) (node (lf 66528037642281) (lf 999903580947726358) (lf 66528037642281) (lf 66528037642281)) (lf 3342661)) (node (node (lf 14429642899) (lf 1116994970222952506) (lf 14429642899) (lf 14429642899)) (node (lf 12819308705) (lf 17181728828) (lf 12819308705) (lf 12819308705)) (node (lf 16175194287) (lf 8560181050895361425440) (lf 16175194287) (lf 16175194287)) (lf 3391869)) (node (node (lf 3020234789) (lf 136347764326476) (lf 3020234789) (lf 3020234789)) (node (lf 13624729743) (lf 6051207674188580175886) (lf 13624729743) (lf 13624729743)) (node (lf 8121147479) (lf 140749836877880) (lf 8121147479) (lf 8121147479)) (lf 1080966174076698682)) (node (node (lf 1062946280693907620) (lf 1144050653250650212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571222) (lf 999887088138846228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445881521099734106302) (lf 131950321729632)))) (node (node (node (node (lf 1204359) (lf 126452897906790) (lf 1204359) (lf 1204359)) (node (lf 131403519221903) (lf 124809469067276) (lf 131403519221903) (lf 131403519221903)) (node (lf 1558312547386998810) (lf 140747420958740) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3244301)) (node (node (lf 9887797121270329483268) (lf 837765193303277614) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1107989973884518550) (lf 1022421580024102948) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 909387) (lf 855768595756974106) (lf 909387) (lf 909387)) (lf 3293529)) (node (node (lf 14563942553) (lf 102262903668794) (lf 14563942553) (lf 14563942553)) (node (lf 11953832472922519257092) (lf 127558583386192) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141303419314353) (lf 855774093315112996) (lf 141303419314353) (lf 141303419314353)) (lf 94566926204972)) (node (node (lf 3825541159) (lf 1117010363654537302) (lf 3825541159) (lf 3825541159)) (node (lf 12396716473473078722576) (lf 738668408241160206) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303956299993) (lf 122060286918716) (lf 141303956299993) (lf 141303956299993)) (lf 126452897726540))) (node (node (node (lf 1351813) (lf 6862972516317008347180) (lf 1351813) (lf 1351813)) (node (lf 11879702701) (lf 124804502355988) (lf 11879702701) (lf 11879702701)) (node (lf 57731139018789) (lf 720658407778156566) (lf 57731139018789) (lf 57731139018789)) (lf 3277089)) (node (node (lf 5435957261) (lf 9150548926545760272430) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550600218) (lf 140754334040102) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859755) (lf 8560027928508030550048) (lf 1859755) (lf 1859755)) (lf 3359079)) (node (node (lf 10805747853) (lf 1144016568390221882) (lf 10805747853) (lf 10805747853)) (node (lf 5436416071) (lf 666609714691473420) (lf 5436416071) (lf 5436416071)) (node (lf 679987) (lf 140748628918310) (lf 679987) (lf 679987)) (lf 95666437718062)) (node (node (lf 15637815465) (lf 1144040757645852762) (lf 15637815465) (lf 15637815465)) (node (lf 1777861) (lf 140747018305550) (lf 1777861) (lf 1777861)) (node (lf 9445854497302812229816) (lf 8560181070686570725444) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1035945571099918422))) (node (node (node (lf 1106053) (lf 94566322110508) (lf 1106053) (lf 1106053)) (node (lf 1466515) (lf 140754333909014) (lf 1466515) (lf 1466515)) (node (lf 9076870067985174806694) (lf 828744798835245078) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277113)) (node (node (lf 12013723795) (lf 9371981913024715604014) (lf 12013723795) (lf 12013723795)) (node (lf 8523341871) (lf 1022435875017654328) (lf 8523341871) (lf 8523341871)) (node (lf 16175177901) (lf 972865486348320800) (lf 16175177901) (lf 16175177901)) (lf 3391859)) (node (node (lf 6509830169) (lf 8322285644) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 1153022669072302092) (lf 1663051) (lf 1663051)) (node (lf 9224480056518695862450) (lf 1153025970023153712) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 963872580610506757)) (node (node (lf 1417261) (lf 1144046255204073568) (lf 1417261) (lf 1417261)) (node (lf 119311441748119) (lf 7010438369321756573716) (lf 119311441748119) (lf 119311441748119)) (lf 2089087) (lf 131950455947354))) (node (node (node (lf 1138699) (lf 94566322274348) (lf 1138699) (lf 1138699)) (node (lf 12819308695) (lf 124805307662368) (lf 12819308695) (lf 12819308695)) (node (lf 132506789404841) (lf 140747555340310) (lf 132506789404841) (lf 132506789404841)) (lf 3260743)) (node (node (lf 2214797335) (lf 963872581281824826) (lf 2214797335) (lf 2214797335)) (node (lf 17248542881) (lf 138003609010238) (lf 17248542881) (lf 17248542881)) (node (lf 2089199) (lf 1044923081460154400) (lf 2089199) (lf 2089199)) (lf 3506557)) (node (node (lf 94569074278532) (lf 117654455795798) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040648847) (lf 7305586271203111387150) (lf 16040648847) (lf 16040648847)) (node (lf 17114800375) (lf 140749837041720) (lf 17114800375) (lf 17114800375)) (lf 102263507877946)) (node (node (lf 1062946280693858444) (lf 9372026979807314968678) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348809) (lf 738671708118220820) (lf 53332287348809) (lf 53332287348809)) (lf 141304358969585) (lf 8926494816))))) (node (node (node (node (node (lf 548871) (lf 126450683117575) (lf 548871) (lf 548871)) (node (lf 61027123601455) (lf 9372063014101892137072) (lf 61027123601455) (lf 61027123601455)) (node (lf 12691900403601495359512) (lf 999895884231999508) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326211)) (node (node (lf 11476770955) (lf 94566322307116) (lf 11476770955) (lf 11476770955)) (node (lf 12819259559) (lf 1022435873407041568) (lf 12819259559) (lf 12819259559)) (node (lf 1117024664621465768) (lf 720660606801412122) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3211601)) (node (node (lf 5972893717) (lf 9371909862027747311674) (lf 5972893717) (lf 5972893717)) (node (lf 104465954111648) (lf 124809469526084) (lf 104465954111648) (lf 104465954111648)) (node (lf 62129856716849) (lf 1153049058693939232) (lf 62129856716849) (lf 62129856716849)) (lf 3441023)) (node (node (lf 10847144904496058220550) (lf 1144031961552732246) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130856783528078) (lf 5903651735997144842254) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114783959) (lf 882809985133166652) (lf 17114783959) (lf 17114783959)) (lf 1144016568994218042))) (node (node (node (lf 1597579) (lf 1144046255673950320) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651726) (lf 1022408384407977998) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287299617) (lf 999917874464882708) (lf 53332287299617) (lf 53332287299617)) (lf 3178773)) (node (node (lf 9961448974183116652550) (lf 8486340039101441851438) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1515689) (lf 1044959919126413348) (lf 1515689) (lf 1515689)) (node (lf 109412288176133264657432618) (lf 7969849208440028119066) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755)) (node (node (lf 6107389979) (lf 102262903701562) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504451858438) (lf 1044959922616074328) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1153054011731804336) (lf 7969849213937586257956) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 1035922481221517356)) (node (node (lf 3825606697) (lf 131948912312410) (lf 3825606697) (lf 3825606697)) (node (lf 6107586627) (lf 792711603769704462) (lf 6107586627) (lf 6107586627)) (node (lf 141303956283609) (lf 1153029269497610302) (lf 141303956283609) (lf 141303956283609)) (lf 8926494796))) (node (node (node (lf 581639) (lf 837764094731173932) (lf 581639) (lf 581639)) (node (lf 11879686313) (lf 140752723279892) (lf 11879686313) (lf 11879686313)) (node (lf 57731273252903) (lf 999887088273063958) (lf 57731273252903) (lf 57731273252903)) (lf 3457325)) (node (node (lf 10805715087) (lf 1035923578652672046) (lf 10805715087) (lf 10805715087)) (node (lf 1126004372998013082) (lf 1022424879364341808) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1941613) (lf 792721500716531744) (lf 1941613) (lf 1941613)) (lf 3391851)) (node (node (lf 2214813719) (lf 1080981565829988428) (lf 2214813719) (lf 2214813719)) (node (lf 7047028805) (lf 6051252709085342334988) (lf 7047028805) (lf 7047028805)) (node (lf 2007251) (lf 8560118009296671146032) (lf 2007251) (lf 2007251)) (lf 1035923580733145134)) (node (node (lf 3959808043) (lf 1144050653250650202) (lf 3959808043) (lf 3959808043)) (node (lf 2007237) (lf 1153025967741452302) (lf 2007237) (lf 2007237)) (node (lf 1024123) (lf 140752388292696) (lf 1024123) (lf 1024123)) (lf 1117010364392734806))) (node (node (node (lf 1187973) (lf 963864886579478572) (lf 1187973) (lf 1187973)) (node (lf 3422855189) (lf 1022424877887946778) (lf 3422855189) (lf 3422855189)) (node (lf 66528037642343) (lf 82468741283862) (lf 66528037642343) (lf 66528037642343)) (lf 3473723)) (node (node (lf 1220629) (lf 1144009971320455214) (lf 1220629) (lf 1220629)) (node (lf 2089151) (lf 124807723647036) (lf 2089151) (lf 2089151)) (node (lf 7584210991) (lf 999903581618815008) (lf 7584210991) (lf 7584210991)) (lf 3408249)) (node (node (lf 11208532131) (lf 8322318412) (lf 11208532131) (lf 11208532131)) (node (lf 1663115) (lf 140746884251660) (lf 1663115) (lf 1663115)) (node (lf 8389566565) (lf 1153040263674527792) (lf 8389566565) (lf 8389566565)) (lf 102263507648570)) (node (node (lf 90673421238059478307651620) (lf 1117019159478976612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804250415255) (lf 1153006176934510612) (lf 135804250415255) (lf 135804250415255)) (lf 14093884496544902529086) (lf 9060712538)))) (node (node (node (node (lf 548883) (lf 9060712548) (lf 548883) (lf 548883)) (node (lf 91277957880799342247591950) (lf 1022407284762116108) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564384921) (lf 828743700665794580) (lf 14564384921) (lf 14564384921)) (lf 3178761)) (node (node (lf 13624270987) (lf 9371981911925203976236) (lf 13624270987) (lf 13624270987)) (node (lf 16577454247) (lf 140752723378208) (lf 16577454247) (lf 16577454247)) (node (lf 1117024664621220008) (lf 1153009475872096282) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3359063)) (node (node (lf 10268893333) (lf 1116994970223067194) (lf 10268893333) (lf 10268893333)) (node (lf 1153025970560958624) (lf 124807857963078) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 13577312605488510992432) (lf 8560081973902582349860) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 139646903238663)) (node (node (lf 127005338427555) (lf 1144031961552781398) (lf 127005338427555) (lf 127005338427555)) (node (lf 62127843418185) (lf 1153006176531857422) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023639) (lf 122058541875260) (lf 2023639) (lf 2023639)) (lf 8926265420))) (node (node (node (lf 7158066364012550996100) (lf 136348502556792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695688749) (lf 138003608616974) (lf 62125695688749) (lf 62125695688749)) (node (lf 1585320401054597152) (lf 693636810013884438) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326229)) (node (node (lf 1187857) (lf 9371783754641110941742) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 1022418281623388198) (lf 16711622825) (lf 16711622825)) (node (lf 1941707) (lf 140747823775770) (lf 1941707) (lf 1941707)) (lf 3375457)) (node (node (lf 102264984453258) (lf 1035930177198932026) (lf 102264984453258) (lf 102264984453258)) (node (lf 14430036163) (lf 17181728990) (lf 14430036163) (lf 14430036163)) (node (lf 958547) (lf 140752387866660) (lf 958547) (lf 958547)) (lf 1116987274514333740)) (node (node (lf 11879653543) (lf 126450683117658) (lf 11879653543) (lf 11879653543)) (node (lf 14430134467) (lf 999900281875922958) (lf 14430134467) (lf 14430134467)) (node (lf 136905641107641) (lf 1044939574134571070) (lf 136905641107641) (lf 136905641107641)) (lf 139646433067015))) (node (node (node (lf 1630343) (lf 8855274919476792344620) (lf 1630343) (lf 1630343)) (node (lf 16174686377) (lf 1022408384944848918) (lf 16174686377) (lf 16174686377)) (node (lf 131407277777063) (lf 738672806287671318) (lf 131407277777063) (lf 131407277777063)) (lf 3457327)) (node (node (lf 11879587985) (lf 1144009971320176686) (lf 11879587985) (lf 11879587985)) (node (lf 8389107771) (lf 1044959919931719728) (lf 8389107771) (lf 8389107771)) (node (lf 7584194605) (lf 828750297735561248) (lf 7584194605) (lf 7584194605)) (lf 3375473)) (node (node (lf 4228128791) (lf 6443188300) (lf 4228128791) (lf 4228128791)) (node (lf 13490512069) (lf 720652911562194956) (lf 13490512069) (lf 13490512069)) (node (lf 2023635) (lf 891809487940714544) (lf 2023635) (lf 2023635)) (lf 95666438111278)) (node (node (lf 12550774955) (lf 8322318432) (lf 12550774955) (lf 12550774955)) (node (lf 1098997070428668052) (lf 140747018469390) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2089211) (lf 1144031962157006934))) (node (node (node (lf 1253521) (lf 1080958476085837868) (lf 1253521) (lf 1253521)) (node (lf 4093943829) (lf 1044959918455324698) (lf 4093943829) (lf 4093943829)) (node (lf 62129454227529) (lf 140747555176470) (lf 62129454227529) (lf 62129454227529)) (lf 3547567)) (node (node (lf 1237015) (lf 102261292892218) (lf 1237015) (lf 1237015)) (node (lf 140200551866543) (lf 15235530812) (lf 140200551866543) (lf 140200551866543)) (node (lf 16175194343) (lf 8560172043696106668064) (lf 16175194343) (lf 16175194343)) (lf 3187075)) (node (node (lf 8338730055520019054755) (lf 1117024657037197388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 1153002877996924942) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023543) (lf 101160438956088) (lf 2023543) (lf 2023543)) (lf 1035930177802911802)) (node (node (lf 97318390243469) (lf 131949717749860) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 7231844334202947633172) (lf 122609976533143) (lf 122609976533143)) (lf 141304358756543) (lf 139647037456474)))) (node (node (node (node (lf 1204357) (lf 1117019160351539302) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 1022424876948422668) (lf 97318524477583) (lf 97318524477583)) (node (lf 1117012018962432152) (lf 81369229656084) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293449)) (node (node (lf 1155085) (lf 1116987273910353964) (lf 1155085) (lf 1155085)) (node (lf 1107989974287270038) (lf 1022418281489170468) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 892971) (lf 1153018271965249562) (lf 892971) (lf 892971)) (lf 3211609)) (node (node (lf 12416393365) (lf 1035930175722487866) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 140754334302278) (lf 13624729795) (lf 13624729795)) (node (lf 141303419363505) (lf 828752496758816804) (lf 141303419363505) (lf 141303419363505)) (lf 94566926090284)) (node (node (lf 1384489) (lf 9150666042126304673878) (lf 1384489) (lf 1384489)) (node (lf 62128917192777) (lf 7969714093854136991758) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872496543863466164280) (lf 140750776483900) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 6711508999))) (node (node (node (lf 565253) (lf 139646903238780) (lf 565253) (lf 565253)) (node (lf 11216124826914795126800) (lf 1022407285298987028) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1892579) (lf 1153006177068728342) (lf 1892579) (lf 1892579)) (lf 3277079)) (node (node (lf 5435957263) (lf 95665833738286) (lf 5435957263) (lf 5435957263)) (node (lf 33539064487979) (lf 124805710479398) (lf 33539064487979) (lf 33539064487979)) (node (lf 1958091) (lf 6789140497428692369440) (lf 1958091) (lf 1958091)) (lf 3375461)) (node (node (lf 10403094669) (lf 9372026955618059157562) (lf 10403094669) (lf 10403094669)) (node (lf 8486466154191170060422) (lf 639588118269378572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974899) (lf 1153018272770555942) (lf 974899) (lf 974899)) (lf 1144008872278605868)) (node (node (lf 12416524453) (lf 139646433263706) (lf 12416524453) (lf 12416524453)) (node (lf 14564352149) (lf 972855590743670798) (lf 14564352149) (lf 14564352149)) (node (lf 136904835801273) (lf 1044957172092174398) (lf 136904835801273) (lf 136904835801273)) (lf 117656804655190))) (node (node (node (lf 598041) (lf 963864884029259820) (lf 598041) (lf 598041)) (node (lf 483379) (lf 124804636737558) (lf 483379) (lf 483379)) (node (lf 9076870068535266394310) (lf 792716001816215574) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424565)) (node (node (lf 10134659219) (lf 1144009971320258606) (lf 10134659219) (lf 10134659219)) (node (lf 4228341807) (lf 1022424879901212728) (lf 4228341807) (lf 4228341807)) (node (lf 8389501005) (lf 855771894291857440) (lf 8389501005) (lf 8389501005)) (lf 3482023)) (node (node (lf 4228079631) (lf 8322236492) (lf 4228079631) (lf 4228079631)) (node (lf 15638012101) (lf 792710504258076684) (lf 15638012101) (lf 15638012101)) (node (lf 1859795) (lf 1044931877553012784) (lf 1859795) (lf 1859795)) (lf 1144009971924451374)) (node (node (lf 11745452171) (lf 1144040757645852768) (lf 11745452171) (lf 11745452171)) (node (lf 12618104419557713788998) (lf 5903633724897170210836) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1711436586065756220) (lf 9060515930))) (node (node (node (lf 1646745) (lf 94564711661612) (lf 1646745) (lf 1646745)) (node (lf 12416606375) (lf 1022408385615937568) (lf 12416606375) (lf 12416606375)) (node (lf 108807751456828358694338600) (lf 8560145016600784257046) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162439)) (node (node (lf 963853893275631750) (lf 102262903504954) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17248542905) (lf 17181925436) (lf 17248542905) (lf 17248542905)) (node (lf 17114718439) (lf 1153030366995988512) (lf 17114718439) (lf 17114718439)) (lf 3416479)) (node (node (lf 6778363941) (lf 1144050653250650188) (lf 6778363941) (lf 6778363941)) (node (lf 14966939791) (lf 6789077437138304417806) (lf 14966939791) (lf 14966939791)) (node (lf 8523800679) (lf 999903583229427768) (lf 8523800679) (lf 8523800679)) (lf 1080966174210916410)) (node (node (lf 8707655931444491223180) (lf 139646433460324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076770979996205891734) (lf 8560009907512451268628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099733975230) (lf 136348368306272)))) (node (node (node (node (lf 1335431) (lf 1144040758115811430) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 1044959917515800588) (lf 96218744414351) (lf 96218744414351)) (node (lf 12765696388194831515674) (lf 855765298430066708) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260685)) (node (node (lf 11610988683) (lf 7896044228741662457902) (lf 11610988683) (lf 11610988683)) (node (lf 1515577) (lf 1022424878559035428) (lf 1515577) (lf 1515577)) (node (lf 909355) (lf 84667764539418) (lf 909355) (lf 909355)) (lf 3342681)) (node (node (lf 14564139161) (lf 1144016568389992506) (lf 14564139161) (lf 14564139161)) (node (lf 109964384813188) (lf 17180680272) (lf 109964384813188) (lf 109964384813188)) (node (lf 1153054011731837160) (lf 90165322678308) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 94564040146951)) (node (node (lf 7046766631) (lf 9372062999808240975958) (lf 7046766631) (lf 7046766631)) (node (lf 101553901350691461164236816) (lf 999889286759481358) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303956299961) (lf 140751984590908) (lf 141303956299961) (lf 141303956299961)) (lf 131950321729612))) (node (node (node (lf 1613957) (lf 783720899873718316) (lf 1613957) (lf 1613957)) (node (lf 132503030849709) (lf 1022424877485293588) (lf 132503030849709) (lf 132503030849709)) (node (lf 107598678076773038304280644) (lf 7010483406417541988374) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260711)) (node (node (lf 3288604689) (lf 963865986091106350) (lf 3288604689) (lf 3288604689)) (node (lf 94905178115550791936065562) (lf 1022418282294476848) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2056395) (lf 1153011675298037792) (lf 2056395) (lf 2056395)) (lf 3424615)) (node (node (lf 1319061) (lf 117653784674380) (lf 1319061) (lf 1319061)) (node (lf 5973286983) (lf 5903633720499123699724) (lf 5973286983) (lf 5973286983)) (node (lf 111830139851395718072385586) (lf 1153025969352065062) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 963865986695086126)) (node (node (lf 15637881001) (lf 1117024657037197402) (lf 15637881001) (lf 15637881001)) (node (lf 2007257) (lf 855761999895183374) (lf 2007257) (lf 2007257)) (node (lf 9187586568371679461560) (lf 1044942872669454404) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1080981567239487574))) (node (node (node (lf 1187975) (lf 1144008871808434220) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 1022405086678351898) (lf 12550824099) (lf 12550824099)) (node (lf 1908841) (lf 7010591492808599076886) (lf 1908841) (lf 1908841)) (lf 3309881)) (node (node (lf 14161207443) (lf 9150666020136072118318) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 1044959920468590648) (lf 1564859) (lf 1564859)) (node (lf 16108069036) (lf 122056528592928) (lf 16108069036) (lf 16108069036)) (lf 3424627)) (node (node (lf 6509830161) (lf 139646433230924) (lf 6509830161) (lf 6509830161)) (node (lf 6107537483) (lf 855760899175579660) (lf 6107537483) (lf 6107537483)) (node (lf 2007157) (lf 1153029268558086192) (lf 2007157) (lf 2007157)) (lf 963872583764852794)) (node (node (lf 33538393350181) (lf 136347764326496) (lf 33538393350181) (lf 33538393350181)) (node (lf 122610110881991) (lf 675621313334919188) (lf 122610110881991) (lf 122610110881991)) (lf 1720444884832141422) (lf 136348368306266))) (node (node (node (lf 1006739467) (lf 1144008871808598060) (lf 1006739467) (lf 1006739467)) (node (lf 16577454265) (lf 1022421579755667488) (lf 16577454265) (lf 16577454265)) (node (lf 136904835915945) (lf 1153040261929697302) (lf 136904835915945) (lf 136904835915945)) (lf 3342663)) (node (node (lf 3825410071) (lf 8486466146488078221370) (lf 3825410071) (lf 3825410071)) (node (lf 12416589985) (lf 1044959920871243838) (lf 12416589985) (lf 12416589985)) (node (lf 17114718383) (lf 140748226428960) (lf 17114718383) (lf 17114718383)) (lf 3539325)) (node (node (lf 94569275629700) (lf 1035945568885227606) (lf 94569275629700) (lf 94569275629700)) (node (lf 16040845455) (lf 675618014800035854) (lf 16040845455) (lf 16040845455)) (node (lf 16712130791) (lf 999917876880801848) (lf 16712130791) (lf 16712130791)) (lf 102262903357447)) (node (node (lf 1433647) (lf 1117019159747559526) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 999889287162134548) (lf 66526963769431) (lf 66526963769431)) (lf 17249067257) (lf 9060712544))))) (node (node (node (node (node (lf 155659) (lf 131950321729636) (lf 155659) (lf 155659)) (node (lf 34637770711055) (lf 1144046255204171888) (lf 34637770711055) (lf 34637770711055)) (node (lf 12691900407449987383320) (lf 1153018271562596372) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3416479)) (node (node (lf 13624254603) (lf 1144008871808630828) (lf 13624254603) (lf 13624254603)) (node (lf 12819259543) (lf 124809469231136) (lf 12819259543) (lf 12819259543)) (node (lf 1080992019110232232) (lf 7010483408616565243930) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3244369)) (node (node (lf 3825475609) (lf 102261024571450) (lf 3825475609) (lf 3825475609)) (node (lf 140750240546992) (lf 1044959921273897028) (lf 140750240546992) (lf 140750240546992)) (node (lf 62129722499121) (lf 747687702123823140) (lf 62129722499121) (lf 62129722499121)) (lf 3473791)) (node (node (lf 11745435815) (lf 1035945568885276758) (lf 11745435815) (lf 11745435815)) (node (lf 130856783495310) (lf 7010456380421731205134) (lf 130856783495310) (lf 130856783495310)) (node (lf 2089207) (lf 891817184522125372) (lf 2089207) (lf 2089207)) (lf 117656670355532))) (node (node (node (lf 1335443) (lf 1144046255204073479) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715618958) (lf 1022424877082640398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 193520556769360) (lf 1044957169273602068) (lf 193520556769360) (lf 193520556769360)) (lf 3195157)) (node (node (lf 11745239183) (lf 8855274920576303972398) (lf 11745239183) (lf 11745239183)) (node (lf 1515673) (lf 140752723410980) (lf 1515673) (lf 1515673)) (node (lf 1958125) (lf 999903581216161818) (lf 1958125) (lf 1958125)) (lf 3490139)) (node (node (lf 50031738707987) (lf 1144016568390025274) (lf 50031738707987) (lf 50031738707987)) (node (lf 14430052551) (lf 140752723837016) (lf 14430052551) (lf 14430052551)) (node (lf 1153054011597586608) (lf 999903581887250468) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 1035922479140667399)) (node (node (lf 7046832169) (lf 136347495694426) (lf 7046832169) (lf 7046832169)) (node (lf 1761491) (lf 1153018271159943182) (lf 1761491) (lf 1761491)) (node (lf 141303956283577) (lf 1153030369009254462) (lf 141303956283577) (lf 141303956283577)) (lf 9060712524))) (node (node (node (lf 1171591) (lf 837764095133827116) (lf 1171591) (lf 1171591)) (node (lf 11879686289) (lf 140754333892628) (lf 11879686289) (lf 11879686289)) (node (lf 108203214782563847118798918) (lf 8560009908611962896406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522861)) (node (node (lf 11879456911) (lf 1080959575597465646) (lf 11879456911) (lf 11879456911)) (node (lf 1126002723126591642) (lf 124806381568048) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7584194661) (lf 999895885037305888) (lf 7584194661) (lf 7584194661)) (lf 3441003)) (node (node (lf 2214813711) (lf 1117010363385823308) (lf 2214813711) (lf 2214813711)) (node (lf 5973352521) (lf 6493974566855176880140) (lf 5973352521) (lf 5973352521)) (node (lf 2007219) (lf 1153022671488221232) (lf 2007219) (lf 2007219)) (lf 1080959577006932014)) (node (node (lf 3959775243) (lf 139646433460314) (lf 3959775243) (lf 3959775243)) (node (lf 1613973) (lf 1153029266276384782) (lf 1613973) (lf 1613973)) (node (lf 1040507) (lf 140753059430504) (lf 1040507) (lf 1040507)) (lf 117656670666838))) (node (node (node (lf 1253509) (lf 94564443177004) (lf 1253509) (lf 1253509)) (node (lf 4094107685) (lf 124804905173018) (lf 4094107685) (lf 4094107685)) (node (lf 62129454243913) (lf 972859988790181910) (lf 62129454243913) (lf 62129454243913)) (lf 3506491)) (node (node (lf 1243006692703223812) (lf 963872580610654266) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 17114325167) (lf 124807857881148) (lf 17114325167) (lf 17114325167)) (node (lf 8523735143) (lf 1153025968949411872) (lf 8523735143) (lf 8523735143)) (lf 3424633)) (node (node (lf 11476967587) (lf 139646433263692) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 5534689832924518449166) (lf 44535388921869) (lf 44535388921869)) (node (lf 1024117) (lf 140752387964976) (lf 1024117) (lf 1024117)) (lf 102263507681338)) (node (node (lf 90673421238059478307651596) (lf 126452159529060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609976631495) (lf 6493974571253223391252) (lf 122609976631495) (lf 122609976631495)) (lf 141304358953183) (lf 139646433181701)))) (node (node (node (node (lf 548899) (lf 139646903238756) (lf 548899) (lf 548899)) (node (lf 91277957943850287122169870) (lf 1022413881831981068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136903762043033) (lf 8560117993903508357140) (lf 136903762043033) (lf 136903762043033)) (lf 3211529)) (node (node (lf 11476885643) (lf 9150666019036560490540) (lf 11476885643) (lf 11476885643)) (node (lf 16577454231) (lf 140754333990944) (lf 16577454231) (lf 16577454231)) (node (lf 909421) (lf 1153011674895384602) (lf 909421) (lf 909421)) (lf 3424599)) (node (node (lf 10805780631) (lf 102262903619642) (lf 10805780631) (lf 10805780631)) (node (lf 140749837828256) (lf 1022435875957178438) (lf 140749837828256) (lf 140749837828256)) (node (lf 13577312605488510795824) (lf 1153018272636338212) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 783720902088310828)) (node (node (lf 15503515811) (lf 1117010363385938006) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192781) (lf 720654009731645454) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 1044939574134423612) (lf 2039929) (lf 2039929)) (lf 6443073543))) (node (node (node (lf 106501) (lf 1144050653720461432) (lf 106501) (lf 106501)) (node (lf 62125695688721) (lf 140752723230734) (lf 62125695688721) (lf 62125695688721)) (node (lf 1585320401054597152) (lf 7010456384819777716246) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162391)) (node (node (lf 1140973581) (lf 963865983540887598) (lf 1140973581) (lf 1140973581)) (node (lf 16711622809) (lf 124805710315558) (lf 16711622809) (lf 16711622809)) (node (lf 1941675) (lf 1044957169676255258) (lf 1941675) (lf 1941675)) (lf 3408225)) (node (node (lf 10805797013) (lf 9371981919621785370682) (lf 10805797013) (lf 10805797013)) (node (lf 15503777987) (lf 140753059471464) (lf 15503777987) (lf 15503777987)) (node (lf 958515) (lf 6789194543922755797030) (lf 958515) (lf 958515)) (lf 1116987273641295879)) (node (node (lf 12416524455) (lf 131948912345178) (lf 12416524455) (lf 12416524455)) (node (lf 14430134419) (lf 1153022669206519822) (lf 14430134419) (lf 14430134419)) (node (lf 141303956185305) (lf 140750239694910) (lf 141303956185305) (lf 141303956185305)) (lf 139647037456460))) (node (node (node (lf 204817) (lf 9150422824656682041388) (lf 204817) (lf 204817)) (node (lf 16174686353) (lf 1022418280549646358) (lf 16174686353) (lf 16174686353)) (node (lf 135805324288199) (lf 8560027923010472411158) (lf 135805324288199) (lf 135805324288199)) (lf 3211569)) (node (node (lf 1204243) (lf 1116988373153349678) (lf 1204243) (lf 1204243)) (node (lf 68723570860077) (lf 140752723509296) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389501029) (lf 999900283083882528) (lf 8389501029) (lf 8389501029)) (lf 3408241)) (node (node (lf 4228128783) (lf 6711623756) (lf 4228128783) (lf 4228128783)) (node (lf 14564270279) (lf 8560009903114404757516) (lf 14564270279) (lf 14564270279)) (node (lf 2023603) (lf 96762392444976) (lf 2023603) (lf 2023603)) (lf 95666572329006)) (node (node (lf 11611234443) (lf 139646433263712) (lf 11611234443) (lf 11611234443)) (node (lf 1761367) (lf 1153040261392826382) (lf 1761367) (lf 1761367)) (lf 2056379) (lf 8926265434))) (node (node (node (lf 1384593) (lf 1116987273641672748) (lf 1384593) (lf 1384593)) (node (lf 11363716799950966112292) (lf 140752723329050) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 62129454227497) (lf 7231979443291280621590) (lf 62129454227497) (lf 62129454227497)) (lf 3195205)) (node (node (lf 10256777027746147745798) (lf 1035930175722324026) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325167) (lf 16846143548) (lf 17114325167) (lf 17114325167)) (node (lf 17114734831) (lf 891800692518862880) (lf 17114734831) (lf 17114734831)) (lf 3219847)) (node (node (lf 1351717) (lf 131949717749836) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386380) (lf 5682272792713718054926) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523817079) (lf 122058139205688) (lf 8523817079) (lf 8523817079)) (lf 1035930175722176519)) (node (node (lf 130304007577765) (lf 1144046255204073572) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653068439) (lf 720657309608706068) (lf 135804653068439) (lf 135804653068439)) (lf 140204310257855) (lf 8926298208)))) (node (node (node (node (lf 1335429) (lf 1117019160485757030) (lf 1335429) (lf 1335429)) (node (lf 131403519221927) (lf 124803965648908) (lf 131403519221927) (lf 131403519221927)) (node (lf 1558312547387064394) (lf 122055723286548) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3326217)) (node (node (lf 9887652990688889487364) (lf 9372062976718496792620) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107986675349635222) (lf 1130504672546062372) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 909411) (lf 828746997858500634) (lf 909411) (lf 909411)) (lf 3227993)) (node (node (lf 14563877013) (lf 1080966172667281466) (lf 14563877013) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 124809065988176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132507057856689) (lf 8560118002699601379364) (lf 132507057856689) (lf 132507057856689)) (lf 94567060308012)) (node (node (lf 2751782949) (lf 1080981566635507798) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192721) (lf 999887087736193038) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872496543863466033208) (lf 14898823228) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 9060515916))) (node (node (node (lf 1155205) (lf 139646433460231) (lf 1155205) (lf 1155205)) (node (lf 11216124826914795094032) (lf 1022413882368851988) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1859779) (lf 6493974572352735019030) (lf 1859779) (lf 1859779)) (lf 3211553)) (node (node (lf 2214731789) (lf 963865983809404974) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665770) (lf 1044959919260631078) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1958059) (lf 7231862355198526914592) (lf 1958059) (lf 1958059)) (lf 3424613)) (node (node (lf 1269909) (lf 1116994970491748410) (lf 1269909) (lf 1269909)) (node (lf 1646665) (lf 1152999579327774732) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 8560118003799113007142) (lf 811091) (lf 811091)) (lf 1144008871808172039)) (node (node (lf 15637749925) (lf 1080990361923141722) (lf 15637749925) (lf 15637749925)) (node (lf 1728661) (lf 122055320633358) (lf 1728661) (lf 1728661)) (node (lf 9445854497302812360920) (lf 140752388079678) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 117656670470230))) (node (node (node (lf 598057) (lf 94564711497772) (lf 598057) (lf 598057)) (node (lf 1532083) (lf 1022435872735952918) (lf 1532083) (lf 1532083)) (node (lf 9076870068535266394278) (lf 999895884366217238) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473717)) (node (node (lf 10403094675) (lf 8855473078959908634670) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705583) (lf 1022425979412856888) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389500973) (lf 891800691847692320) (lf 8389500973) (lf 8389500973)) (lf 3539313)) (node (node (lf 4228046863) (lf 139646433181772) (lf 4228046863) (lf 4228046863)) (node (lf 15638143177) (lf 792710505600253964) (lf 15638143177) (lf 15638143177)) (node (lf 1859763) (lf 140749300006960) (lf 1859763) (lf 1859763)) (lf 102263507484730)) (node (node (lf 12550758563) (lf 1117024657037197408) (lf 12550758563) (lf 12550758563)) (node (lf 12618104419557713788950) (lf 6789077440436839301140) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1711436586065690684) (lf 126452763508826))) (node (node (node (lf 1646761) (lf 1080958476085887020) (lf 1646761) (lf 1646761)) (node (lf 12416606359) (lf 1022413883174158368) (lf 12416606359) (lf 12416606359)) (node (lf 136905372803303) (lf 1153025968278323222) (lf 136905372803303) (lf 136905372803303)) (lf 3211591)) (node (node (lf 1253401) (lf 1144016568389828666) (lf 1253401) (lf 1253401)) (node (lf 12819243169) (lf 124807321092158) (lf 12819243169) (lf 12819243169)) (node (lf 1958119) (lf 972865486348484640) (lf 1958119) (lf 1958119)) (lf 3441021)) (node (node (lf 774711505958748292) (lf 139646433460300) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 16040845511) (lf 675618013457858574) (lf 16040845511) (lf 16040845511)) (node (lf 8523800663) (lf 1153025970560024632) (lf 8523800663) (lf 8523800663)) (lf 1116994971095728186)) (node (node (lf 1062946280693907596) (lf 9150666050922397696102) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798001593970114710) (lf 1153009475469443092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099197104318) (lf 136348502524000)))) (node (node (node (node (lf 1597575) (lf 131950321827952) (lf 1597575) (lf 1597575)) (node (lf 105015105872015) (lf 140752723214348) (lf 105015105872015) (lf 105015105872015)) (node (lf 12765696388194831515674) (lf 7969849205141493235732) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293453)) (node (node (lf 11611021453) (lf 837765194242801710) (lf 11611021453) (lf 11611021453)) (node (lf 8120639529) (lf 124805576261668) (lf 8120639529) (lf 8120639529)) (node (lf 811083) (lf 972862187813437466) (lf 811083) (lf 811083)) (lf 3359067)) (node (node (lf 7969822190145161576596) (lf 1035930175722520634) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 17181728848) (lf 1630279) (lf 1630279)) (node (lf 9445818464107210014896) (lf 122056797028388) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 94566926254124)) (node (node (lf 3288670245) (lf 1144031961553010774) (lf 3288670245) (lf 3288670245)) (node (lf 1728595) (lf 8560027918612425900046) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 127558247841852) (lf 136905775456473) (lf 136905775456473)) (lf 131950455947340))) (node (node (node (lf 122887) (lf 9371729710346070769708) (lf 122887) (lf 122887)) (node (lf 11879702697) (lf 124804502519828) (lf 11879702697) (lf 11879702697)) (node (lf 107598678076773038304280612) (lf 7231844335302459260950) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309863)) (node (node (lf 5436088337) (lf 9371909855430677545006) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124557991190806554) (lf 96763667513392) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056363) (lf 8560036935707285307424) (lf 2056363) (lf 2056363)) (lf 3457383)) (node (node (lf 1319053) (lf 117654187327564) (lf 1319053) (lf 1319053)) (node (lf 7047028807) (lf 7010438364923710062604) (lf 7047028807) (lf 7047028807)) (node (lf 2023669) (lf 1044926379995037734) (lf 2023669) (lf 2023669)) (lf 95666437832750)) (node (node (lf 1400875) (lf 131949717749850) (lf 1400875) (lf 1400875)) (node (lf 1777813) (lf 7969849201842958352398) (lf 1777813) (lf 1777813)) (node (lf 9445854497302006923448) (lf 140750642348100) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1080981567373705302))) (node (node (node (lf 1253511) (lf 963864884297777196) (lf 1253511) (lf 1253511)) (node (lf 3825623077) (lf 1022408385213284378) (lf 3825623077) (lf 3825623077)) (node (lf 62129454243941) (lf 999900282412793878) (lf 62129454243941) (lf 62129454243941)) (lf 3359035)) (node (node (lf 12013756563) (lf 1080959576402952238) (lf 12013756563) (lf 12013756563)) (node (lf 12819325103) (lf 140752723574840) (lf 12819325103) (lf 12819325103)) (node (lf 1957999) (lf 140748226265120) (lf 1957999) (lf 1957999)) (lf 3506547)) (node (node (lf 1297089471455625232) (lf 126450683117644) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107521091) (lf 140746884087820) (lf 6107521091) (lf 6107521091)) (node (lf 8389599349) (lf 1153030368069730352) (lf 8389599349) (lf 8389599349)) (lf 963872580610506759)) (node (node (lf 26941055082509) (lf 1144050653250650208) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881943) (lf 7969669061156398088212) (lf 122610110881943) (lf 122610110881943)) (lf 14093884496544902529086) (lf 136347495645191))) (node (node (node (lf 1812045835) (lf 1035922479141126188) (lf 1812045835) (lf 1812045835)) (node (lf 12416508055) (lf 1022424878290599968) (lf 12416508055) (lf 12416508055)) (node (lf 136905372803273) (lf 1044957169407819798) (lf 136905372803273) (lf 136905372803273)) (lf 3375437)) (node (node (lf 5972893719) (lf 8855401027962940342330) (lf 5972893719) (lf 5972893719)) (node (lf 17248493745) (lf 1022425980218163268) (lf 17248493745) (lf 17248493745)) (node (lf 1958063) (lf 1153040262600785952) (lf 1958063) (lf 1958063)) (lf 3359103)) (node (node (lf 1368103) (lf 1080981565830021206) (lf 1368103) (lf 1368103)) (node (lf 130856783528134) (lf 999881590177972238) (lf 130856783528134) (lf 130856783528134)) (node (lf 16712130775) (lf 1153040264211398712) (lf 16712130775) (lf 16712130775)) (lf 102263642095674)) (node (node (lf 34637904994347) (lf 9372063008604333998182) (lf 34637904994347) (lf 34637904994347)) (node (lf 66526963769417) (lf 8560027921910960783380) (lf 66526963769417) (lf 66526963769417)) (lf 17249067249) (lf 139646903238752))))))
set_option maxRecDepth 524288 in
private def p23413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92432587ab0f321d5c38a857509ce0b341d5464b806e00f45908b0b06d62882252c22b08621f8c41a877b10321e942ba84e70492090c268835d0e621d340e182d7094a1b1c36286e90dea1af43258687041e0c7c70f468789ce111a308c6e10c220162207c39b1d02016208cc5410a921d9c3b484810966148c744811908ee14042c78b21151e02fc34385b515c2041c1278079081e044c08b8a5b148e01040188e83162a0cec124817d1552068432d4e978d6e1ba437b4e83948e00c405f833500560c4c58583410486296c0208ae1020e064c55d819b0cb51a1e59085410a92046454780bf0b1e2ca41a38109084a0e6c34386978dc21a5c20346ed822201e208cce85023216ea317c6ed0c5d046608c8e828db71bd436d853c8c27184c02c46278d2a1866377862687d718641f58238908f0b344234e95859a214a749ce870c1d3a4634b86e11d1f18e40af4e8d8ad21b7637486dd0a793a2e37086968c471bb43114e89897a12cc4064e878dde1862742c11b1d07033403c480d808e01341c147698a82152415485b8855f0abc3b3c4b308fe1472157ce83055e1da440685cf15ea093c3b347698966148a3b3c7691bee0b343b34769859a1da2741c2af0a9215042dc847f1d052036405880d1cf53a0e5708af51d060b2c1668269110a3a145234e838966173c74185229d0b12fc124830f027607da157c5490a822bd415785bb15c2045c1348a468fab104c2dd47d38faa1f4c03c4e838ed21d9c73d46138c26039c36586289c13016470486989d03184437086869cff203c40880789cfb047403c4e7b849e093403c4e7989e6089220fc2bb0cd2107a73bc29b0526036408880f48cd319a433686a89bd310ac6f4869e85830b042f9468f8dd21a3a73ac66d0cd139ce11d82229ce308ec11246bf8daa1afa37fc33308a9177e37f865f0b8e177c29a82b69cdf171c16c85e09cdb15dc2ee4e6b9bea1bc2734c50d0456088a733c3a1083139961ae8e609cc70e8420b4e618b96049420d4e5f8dea1aba72ec57509ce1772717c6b11c5d396e1aa80789cb3382402c46598dc2196234dc69b0cbb1aac32e4e5787420f5a72ac45109110b062a782c09ca7138c2ee4e5189e6148a364c6c90949393e27982228c0f181c3794e258b920d7426a8e248c17182c37885d29c9b173c0e982df0589392e2e486b11c5e1a7c2ee860b0a521bc42e84e498e021a7a717c5c90836106424d8e2e8bc7171c2f14e47866633da2fbc4ef0bed391616e8e438b9e095c16146b18b8a1bfc381860b0c0e1bc43508e428c1318243584e4388361064249852d0ba138e614e822b06090eae26b8e390bb90ea61d483ab005939061b28363005938fe2e385d11c3a38f62e3857509ce177a225c433089538ee21a84f70666162422d4e399c3a175a71bc4350872064a361c60b0d86129271ac4a50de21c0436146a78c121a9a719c6f50d4136166c286a09c63386c3824e2f8a661772716c437087200b2340c6d50d0138ae37986f50d9d38a66e686cc9c4f0d742e38e258e06181c35086ff0c161bc42e8852d082d388e2718e218b8e177a70fc0a30705387670886fe9c2f095c70b4e1b8dd21af270cc1c1045a082a707c4b709660b026e8cdd1094917962f28e0f0415385e25b84b305ba0b0270ac24903e517762e385dc8cff105c1b7869f0e0219fa709c69f1c231c04378464d8daa1932707c64d0daa1c1a706c5811c170aa42de465b8546016432d8e098d96184a226c25b0ab6037414a42178096113410b81929b9300ec0d5816502f133ee2c680f499ef162c6e44cf18a9e15641f84cef99de33c419d8cf699df0cf41a38cee99e700e408a807888a710d422984c299db012c0e481cb032533ae0d681ab03e532fe65f8ced068233ea674cce919e60ce46764ce9867e0d146744cbf86920d146754cb3996632fc0cb8cba996706740d18cb29c0f012c0d7807887d71bbc32743e787d60f9c2ad4e05809a0d4403c4e0385ea0bc46654e0185e60bf46a44dff85e60c0469e4dfd80b20c8430686758dda19d26fdc5cd0af637e22ecc5c50cbe199c30586090de21a9c20c841b0a5a124c2ec4df989fa0b9c2f94df7855a0abc03c4df58e02197a6f9c9e3084d37a638086ac9b0b181c3814b5d9b0a2d741b58d888cc3171c33086670c0e182438186a70bba126c20d4de7886215a42698de69bc316342ad48d793f6235c4fc4ddf824a0afa4f1cdcd0d59235e2e388d71252378430586f11bbe15944f14ddf859a377a6f0c2d90b8e197c37f85e10bc614d424e82bf024a26da46bc5c71bd237cc6f086f10c161bfc2f184eb05d2235a6f0c5c70ace37826f9c5c71bca074c0e688d7111213ac26b85e30dfe182c378856705a2174a6f4c5cf1bd1377e6ef85d29be3171c2f085e30a52123c2e94def8e0637b637a86609bd7095415b4de985a60b6c46b825703a60b026f3c1750881379612b8de38b9e0b026f0c5d11bbf133c4f14ddd8b8e1a7c350860b0c0e1bc438185d1091e17726edc125038a106429d82be9bb3171c2f087030c0e1a841ae84d91baa14dc20b4dd78ade171c0e1825505960b6415b86610c0e1c0c2f04dd58b8e13ac0e085df1ba712943818dd18dea1b126e7c55f09aa174a6e6c7010dfd372e26b85670ba1372621a84f90322116a242c5870bf1120e24180770909) (q (ReplayFast.packedGroup 6 0x128c7304f138ace1752788c60f0de13c3e27d85f29e1b058c03c4f0b8abe3aba707ce0f0be53c26709841a9e0f075c6f14f0589f617e2781c32f00593c0627d83849dff0b9c2fc4efd83863bee12a82bc9df307346f14ef78d4e1c242f04ef58ade157c7754ef3899e15942e84ef183ae07641d44eef86660dfa776c2df1d693bae6ee84170926126c2e88e1d0bb93ba635786ad0c0e3734773c5d11dcb123c2ee4ee39b9a105c770c49b0bb93b7e1fc85929dbb38742e94edb828a0f5a76cc4f50b060d3c1ab84549daf13d42c1845b08aa06c42464ed581b233ea769ce33082d3b4618d866b00b13b3e04683829d9b33fc67a83d318913b2e09082c29d931b6c3814ec784c210fa29ec6a70a793b1604480aa9d8715ac20885ba9d83181c3724ebf8c7e183275eceb708353aee6828cff0b22334a75cc60d0c7e08da75bce130ba53ad60e98de29d6703bc31782ba8483090411f80789d63095415f4eaf89aa1742752c55f1d3313547338e839c26174273bc3dd0829399e1d08e6386ba105a71fcb99029a2e0a2f8c585084217c2713c1b302f938660dd84869c07091c12280789bbf0d7420d4ddb8c1a18fc11c4d0789aa38fa3b3c3fd0b251c060e282be870312d41c046f586260cd22f8c4fb0be11bbe2308592883f172c20f45e58b8e179233fc5c90cfd0eae2e283aa8dd30b546ed408d808e0232373ce5f1ced0b062e682c08dc3132471346df8b96377a36cc4331d491b562e58d068da7136c74c46cb89b63a0a364c2570ecd1aee2e38e668d6f172473146b389ca3862355c2f31c0510f6218843c888f10cc223431b806a0c6a04bc02f012d02660178098813700bc04d40ef808203ba052c03f0149061602181848307010c0c140e78062039a191c04506450c860228320864b011419245e18b8e1782224c4330891183e380860e8d1b1c0435d46898e021a3231ec6cb0c791876365861c8ca31b2c328467b8d961a2233cc6cb0cf519c637086708c671b84319466d8dc219e2323c66d0c8d1a4635986908d071acc34146a18daa1b2234ec6d50da51a2e37486e68cab1ba432a46738dd21ada335c66b0ce519f6335869c8cdf19ac34546538cd619f231fc6ab0ca5185e355863e8c2b1bbc337453d8dbe14f2307c6d90a79016630b80588c1b185402c46058c1e016215dc60d00b10046302801085730b6409282b90a76171c15d84a30a6a127471087030dea1a8420e42b78b960ada15fc5cb057d0ae62e582b8857b172c15e45d18b8a17422ebc5c50bad373e2e28dce8837172420d44178b92105a20cc5c9083110762e4841c887f10c421f444188621102125c4db04951b1e2e686c68bef17342fb4cfb809233ea10bc1ad042d37e62e68df88327012c0c94335809a0cd22fac5cd0be917ce2e685f28be317342f845f98b9a17e2242c5cd09090b262e782c882db10e40b64317886e0c5a22dc43508b503d602480f48157011c05540a1806e028222cc43508b1115e21a845688ab10d422a4177807605da0bec03b02f905e601d817882f700ec0bd431d807a0c72161c5cf05850b162e782c4858f173c1634dcb8b8a372a751c5c51d451f562e287d4803b00ec00e4e8989b63a2271bc04b1c6d37ee2fe8dfa96a707840ee8b529d5b15ac2dc408d8156022c04684c29d5712ec0ec81d70ab60ebe1d683af00593aa666f8d99084a3672753c4bb0972024c7164ea589ce1122362c43503221b12751c5c90b96243a750c4d302ea07923eac5c90b8e271a37fc57f09e210d423b86fe8d7b15ac3ea424b84961af274fc57f0ad6102c2dd45c189d6139c46c45bf8b7e14fc2e04e9d822604442dd42ab8b02120415585b8997332e45f9826b199d0076030801d02f1397e024804b0535182e2e2860a80b7016c12182a905c60c1a708c1c50de70b5c74e46439cbe1bca02dc64300b6384401b803b1d320b3416887109d3b13ac2efc5c50bbd3a06081865a9c230aa4708405b80b601a400b8e809d37159426785d38b8a174a741c249039a07d2740c58104ae1d9c0c984770ad6192a32bc6570c8b1b543224e11807200ec6f5cd23183609ac6b945d58b8a1752683c1c51bd51b1623b857d0d891af627885228bbf174c70885de8cbf00e401b8015002604b40a1460b8c16197a321c6bd08ee206422e880b0c8613cc7448731048637ec41a817509ce15d42e384d3086215a421f86b50e02197c35d82e3089205fc11181bf03a61dec12a82cb05b20ada321c643055216043a6806900b61af423b801703263a0c22e880b086215a4683829304a6095c3bd85cb038a3a0439884d3059610fc35a87010cbe0b5415b4d078e9a019401b801300b600ec17b82dd0ef607ec05587310596341c685820317353a6612481fa8c87190c12182e306153a4e13786b98d721b5432b4e89806e00ec11e81c903e9190e3a68e8310161af422e82a9061e15a4218822b04921cc426981c1087e1adc374864303ca0b2c18482dd0ef53a0e40581750e623a06124803b006e07ea70fc4b70a4519263808648962b05d454c4b0b832e2ada3b4ce9300b11d9e15482dd05251b1e27785f28d8b13b422b46bd89e2147234fc69f0e021ab4213468789e6090c28f464b855216042dc45c384ae0a4a252c40b07e10abe36a86b8823304643b4847708ba0abc2e685c3097a12cc2e78523094a) (ReplayFast.packedGroup 6 0x10945464ffd80723ff2802c45f154a290c1358adca0073afc11950019b92088a0dac1b502f13ffe0d681929ffb035c0418e2c9ff710d403a8073090d3fe6271856f1c4139561a88e549fef01047fb8b829c133824201469b85461a6c2024ff780862e8c13f8baf1b922e841338bba9cab06c472a4fa599f63e927fac16502ed3e361d08f8c9fd7095c2c582949e0f09747834f4f8af63faa2d3c57d1e9e156a2cec59d0b4e156a7f9c0c51d893fc61d0841c9fdf092428f4eb78aee0e84775466b9d6e399a293cedd0bb9149629384a70a4900463358010971f055c5c74fed821e03d27f5c2e11fd317f42f94fe78ba23b042c94fe5888e164c18f83f907e11a3634686f09fc71be434e850a9d1f18447474f5b8b023d6a7f0c60108ee192a7adc5cf1eb53f7e05c8233012e3a1c3274fdd9c42127415b4fdb8b2a1a2c3684fd986aa0c727ebc4e309960e3c2854fd583860ada7c7cf8f0e091b8627186e10bb91b5e32386d69fa7117434e850c9fa315342de4fcf8ace0b342e94fcd9c5217727e5c16f03e53f2606d80dd0b3f16a42cf855a9f8f037406d855a9f8b02d404c861b0cda0c820c6c1d1031a3f0e27c82229f53044c7d44fbb86720c440738fbb06350f8622783e106693a4605b802f00820344309405180ae014c0288e9108050e1e2da835709110e061c083869f8313d42fc4dc5884a3712310c31b0cd618827dfc07308293ef603684149f7719ac3164fb9823610526e3c5091b8d3ede19f86109f6b162c27c819108ad0a6625684c103e50a4614c854f05213ece0de83570b6a12327d8c4150ad615f42ad43b387660f042ad4f9181863e427d7c0df0ab53eb606880e69f57009c0bc4fa987c603d27d3c28304ee156a7d2c2890ab53e8e30d80969f43034c0734f9f8c32039a052c07d01493e762ab854b052d3e6e7108f999bde0ada7cbc1b302f13e560da81769f27110c2444e5b807a396a207c347084a02fc2074f91810202827c7c68b0b293e362b983fd07a93e2e74b843c9f1314d415b4f87868e2c6a7c2c48f0ba11bd61a686f49f0707b40bb4f81948609b45524f758bc6278e4f1842a9bc3173c12b8de08cc313dc0c7845a87b319841ec89c11eea3dfe7b486f1118e3df66e68f509ef73c9c4db4f578ace3d5a5c8c15117213de612b82949eef068c72c43d98cc226944df82e104ae161c77c886d09ae1084707897f0bd617f44de855f07fa15cc2e886f70df61a3c34586090b2e164c214829d08ba0564149829501da3da41ec8f37060a0c7c0eb81ad08aa064a7bac9bf04ae0b7477c8dcb10d93dce2af85d49ee3095c17582c29ed739647b54f6f8ade17827b6c121058d3dae34c84049ed3095c7764f678aee17827b2c4d50bad3d8e06c80f49ec314cc24d84169ebf1c2437d85e30bc2123c7aec5290ba13d6e12b855a9eaf15bc7984f3b8d521a9c73a87091ead179627585e49e6f095c16e8de29e4f13dc2c4833308a93c8619683829d9705d42b4843e8cc33b2c79b8f2108463c9c299853b1e7624cc503812505b239843308f5589460afa79dcf3b1c5e04944788e251ea93cee49a8e6512e13c8612b82dd1e763c84410881f05ba095c2e784230b1a378c16184c103ae07647558129075e00b419683c5062d3c5e16e8f169e43095c16e8ef90b9e108c2c68e5f1bc63ad41618121026638bc184830b104a276c15282511d560ef47904f5985b6178279bcecb0d521a9c73a86fb0e123cdc2118f591266281c0928f569eb33d540928f5712e2159c7574f5785b2178c2f0849d0a6a0afa7aac9351cba235c1998cf7114e3d4616d8f509ea70b3436a4f5189d6178a79bc25705ba3cdc79dc60308461604154829507da0fa479d82a90b021b2416e82570b9e385c6f18eb5060a12ec0eb81ad0ab6064c7a7c5a308a93cee09982c29e6b160479a4f3785ba095c353870908463cdc5038f3b14060aa4161813306113cee2b78e5d0bc227e416d833319ee237a79bc6a70df60b7412b8f431e763cda78bc2a906113b2e79f85ed1e2e3b2c2c385fd1266276450181251ea2237c210899707420ff42b984190d461a3c34583d51cae0c7c0768cf713f210cc7a785c90ac61b727a8c1250b0e10844cb83a107fa15cc20c86a30d521a3c3458e751cae3d1c0768f4f8a5e094c2cb829d052937e62c38df89e9b0b546524f4b8ae21b727a2c25903253c5e7658f3f0bfa3d140928f170d4e1bec7a4c567059a17527a3c2d5038a1b7a7a2c931084223fc75288f09e870aa474f4f3f8b0e0b947874f03824a0af2765cf3f1c1e3c0c17582571d953c0e2fe8a030bd60bac2c385cd0d4a0abc40f82571cbe0b0c6f184bb039a075c0ec88910752156c2ae89ed09a605d421f845d08c227e422a81291e053d062c38f0e9e7f383c12b82eb0bfa3cec79b86f11c923b2e7658f169e7b05d41374f3b8abe3ce62b289ea9e6f17446f181cd1e65383e17582570b0e383a79ac56b055216ea799c4cf09ae220278bc4211e2d3cc62e88e1d0bc13bbe27b8eee9e5f127c20b45f58bfa15ec2fa4f2d810200b277fc4fd1dfd3cae26b85d09e530ff42cb4f27882e10641ae812511e13c9611d830a9d6f135475b4f239bba38ba790c30b048e224c1688ea89e3f1ac42f04f1d8946106a78dc1d905893c6622e84569e2f106c20c835d0742251278ac125057e))) (q (ReplayFast.packedGroup 6 0x1886073862d0cfa0d2c14084030b2205748348d408b530de46a780b5174903de07b8cc30b5241e46a645ef86f2354a2d4cd4f00aa02b46aa8c0300a603dc66180bf067e01142d445ab9aae16962d2859b1f8d03de02a80ad1aaa300c6a780f718aa0104847834900a616a606786128b4301fc83841fb869e046c1ee81fa81ef046c0148ac11586037406d80f71a9a0d3c1f181fb9f620cd207bc0ad1aaa353c1a4811b00aa300c02980cf0036005402280f71a960d4c7c9807881ef011406c8c91069200c4029813f16aa01fc05d876920e1015660180f700aa03e4082810318aa35446a080d9192207ec5aa807f0b42352c2d48d4d06220dec6a745a995822b0c1a783e3089e41ec20a45a181b62b0456183530766113e2d083e508290dee1b5862120e107ee6018101089d02b60568fab1a16300c00d80150b5235441ab81fb19860dec03c80c320ed0dee08e837a8b53300c2f780ad019e014c6a7902d017e113e09f8cc287cf342c1bdc26b1a8102b660185ef16aa0f9c0568d51019e014c34a908a815b17bc02980cf003600541ab85a90782352c1bd8c5501f2113c03c8415015a184c19c8d4d07ba354a227c0f900a6046c83f8cc31a9a0ce4748437b86ae17bc02980cf003600540898079015a0dec30983391a9a0f8c20a437b81b2324403f801506ae006c089807900aa04040818cc31a820dec06290851a9e2e941e783e31a9a0c447e243e798062b0456183e701f204140818c551aa235047e4908d1f8d0f9e5aa8695019e300c2f780530042006c00a802700522b045618613066e41b419e8d4d075216ac5608ac30a9e113c19a83e71aa541b66018b55212235448368d4ea12317bc06780530c260cdc07386290c3a00a45608ac3013201fc64880e101be156c8488d5107c2353419d8d4ea123033c029908ba05a353a2f7c041211631520fdc3570bdd07c60f884af03f5423e05d9064a11b0f94842508b805201140218d4d1a6203cc1a88451066942260228612a1032e9401f8612a0ff046c66190799aa60de483b4f93815a184a1bdc06d06f62d541b58d4e8d2b02ec6a746358cea0c82318c0bf1a9d17be08d837a80a7009c0298d41034241fc68545ab84b6156a202c5ef1aa10a062028f9f0d29014e010801b002a009c0148ac11586096c8408d0b032e068c6988d550502014c2289087075e156c2d58e5480a70aa46a690811a16065c69882810346355412d907918aa015c0298195019e008400d8015004e2b04561863106ae42141e783af01de156c31a83c10cf2352c1888f93064518c66a690811a16065c698828104b641e462a8053019e008400d8015004e2b045618d5107a603bc31886350c3219e41d4855b2112352c1e580e71805422602b83110641421e1a88334a10b0474841c35708294206013907f832a05e283ec1511aa60de45d25079832a41f46a0827f20f141f60cd81a11a623724685507b8b5a3f1a83ccd311f56065c6855069a0d2330a83bcba520eb052c0a38c5501b23242839c131192141c605d836b0131417e2c8905ea0df01fc04c506b8b0a1084782505fa0d2350282dc33b064117be2f7905f1922416c62a815320d541b61b583bb1a9541ae6a482fb1aad41a61808d56a0b717bc08d827d0bde416c832c13f16a9416e82f8c911806034c2f783bb077a352c08d8ac1158603d47e3905b05060d3c6a08d4f1a9a040c7ddc36b1f75417e09985ef8bde0efc60145ef9986354c82f83bb077a352c21185ef192241946a745ef9aa62b045618145029231546a485ef0226419e7e380f4a0cb04e48268b5518aa0dac0a580d11f762e941bc8d4ca0c70a1c147855aa0bf2b04561905ea0c318dc0af427d81aa03d2139c27d04e6156a82fc101020e03ec6018d4118aa0ed41e18fa6a0bb002c04c4fb7808a3eda82dc5810b1a3ee282ccfc70c19415e2bf857d066941560de8488a0a713dc22b505182023e82827c085010e130a826c3df09fd000e018815f0c6e18e430c86110006039a7fac1ab1fe9184e0188612a05b00c408283470c2513fe0898f6286f700dc064807886e713fc816421b86e60dec26142138426086c261504b80560cbc0c9461780e601d4228848a8c1b044c1ef80f4830b010c19f84450c1a185c0c24627820a039c3138402a0930fa406e80f4a08f064c01180aaa08b0e9c205856b0799410e1e98a58a08314248094af9942e109450c4af795f2109457b503f811238b281eca69084a299a81cc4bb207140ee024804b1f39409e8138a9515a609b451c4a2b816228aa81cc1f91f2e07da81bc5091505408622288d6961728cc0828a8481370dac05d809a92d3117c4b44b07a0422c1c1a08b1a95232a445858aa4a06b146c24150338212040452050318c52039a817c0c3205b0204055502b816e40a603f80969f2f10e47cb5027a04e28ec1338a34a04f09a41358a98a04b2ba42128aea9523068c0ce8a90a04700d40198a9ca0430d241a28b00a03f02dc05f8a16a03b12c425c837e956f2c6c2128b2495572aac5668199156d2aae0d3819d155540261a7900896472a1c58ccb19084a2c8a80dca41084a28fa80cc4390369405e56c8ad506d6284280ac43b14fd294e022804114a5404e05e8ddaa0232cbc593859115bd403e21c900d836e05e2805c3a10831402621a843707ba0cd2803cb27163e) (q (ReplayFast.packedGroup 6 0x428e2718e6ca0ff17242ee870520fe1c0a36ac2d50da9428621a8483165d1a162c586848d7305d476586b904e1427e16c8d0a9ca3090c728509d84aa15bc7cdc2d709d607147cd4fd58dba1a8c20b46639bea1ad2250c1250b963d1c25086631faa107284dc2430441426625b81f6a12f136c0fb509588c23b2a225c4e708951bce16781c309ae1bca849cf691e0e064a839c073054a41ca4e4c46b139138e623290391c721432363c2cd0d8d424612a8f111f9d423e0e4823b1f05423616a8d30a11703340d682508db31b642e8508585ca41aa840c58705ca014a7fbc2591fed2b0e2738ac29e77049479d8418a0ff1b747198f2e8d8f1b1c36a507d82de07c283dc4f508a941e6062808ca0ef162c14950759f22050a7a5c4331e9533ee2c68cfa8d0b13dc22a46158c2a1a12839c0f505293f462a28fd0a0df0d24308506d8afa11522a7c5470a9e16f2834c04b009a116a832c1650325417e27084650ae2112282bc49b06dd40e623285710b2940c644e8f2711493c662198f1882db09640b64ff784b600b222cc58b08b13f6e0c882929fab127c36e4f198af21b72105c64d0d3a082c286817f1e313f260bf829d05253f1627a858308ad12862e586a30d521b7473a84a1057d3f0e01d803703e10d9e1b3850e92cb132c26389649f8300a40964c5f81c204b2065c0cb01412ede634814b176d1da6667876918bd27e60e982c493db280c4f6846113f13ef623589fc9f6313942864faf8afa115a7d6c04d066200b27d5c1af03253e7e22f8a009d9f12dc25d84c11d9d3e4e08980f49f0706447e149e988ca27a2769ce6d07423b4c3814f3384923c2626d85229d7b044407a4eab8322162c7da829308ba0a742ca416d83a2062c0b64e91899e159421f4e7d86ba3c247794e6989f23ed40c8845d1cd1380627981c9047a136c1118dc903e51a56378849d0d29374e0e68de4883f04942f185e1093a126c299841e9aab372c70e8f509a9f0d7475e4d4d9fb614326a4c2d1038208b46e58ea10c8f191c37e4d419dba3882698cfcf1cd63d4a685c25505963f52001c10100051a6e085869a9587171c56141fba01207ea0c2c19d0309169e21a85a6881f04242074cfb8b9e3aaa33fc35d0cfd1ba62e586e8998703ec7484387837a0e1a648c10101cd09f6086827c98ab12a481c46618b161982052c0af0149300e0d98f828db3132479946c98aea1b621b9c5810d91030e0618372974b00fc7fb44ab8b063f0208cc4ab02312b0e2198dd31c791da60a58bac8d8f39d437e85d48d2b37d415b4679891e12547cd46778b16116a0dcc1b91cf919c60d9817687970d5424443b987720f2c2ad465d8096063c016463d82161842318c4db0a41001601a86710c22001418d462d818e3b12315c4b709820e22310ced70905023e048808f098517be2c286c68b5b04ac0948e2c8b57084c2d4c0c70119089e0388fbc8443089c25b82208b3f1c2c2f1444f84ae0b7477c43c184ae0b741e043e7848639e21f2c54705290f061548294850313247e7418381f23eb206fccfb2092156a02ac3ed01e9014e2ff86c6801f2b04561805500ee01cc0078c5505020f3c0298d510b561052029c053067a060c6a6405381be003c62a80d51806015402980cf0782353402280e70c2618ac318865d19860a946a082a320be09ac6aa81b71a150f0606f800f18aa03546018053019e16a42f790808503003c62a80d51806015414083e6864b3a1c8374281878235441928d4d0306037c0078c5501aa300c018805500a6033c07382810c5216446a081af1a62010c2d48e5887830c946a6800f18aa0154039807700522b0456183e3082a415c2b58fc68307003c62a80db00aa01cc03b802915822b0c0c18d5506960d146a88d4b07c6105482b83b28307003c62a80d51806060c02a4325801e315406d80dd00aa01cc03b8ac115860c9419e8339067e35446a58d550b3e0f0420a83e51f8d0c960078c5501aa300c02a83251a6206bc6a081ab04d6342a202c1db02f50c960078c5501aa300c02a8405064a11141f34405801e315406f80d51806033c7cf867681bf003c62a80d518060154039807715822b0c08281031aa235042278fc70b5a10541ef8d52801f003c1e780df080903860708fae81bf003c1e98d4d1aa60de45d280df192241d40998cc2815b01f405640df801e354c1e98d4d06f205445d240ad815e0262007c0ad1986353c00780f901fa300c6a080d71922054c700400f801e03a4601400f8062010402a805301be003c72c834907cf35540c1c1b7037a0f9a007c0ad198602ec5aa907301be19e431e80b5174a015403780530042054c83e80ab1a9235340fe821f20b634c4007818281bf033c81840ad8082014c067802901f6051464880e101be035c60180311a9e02fc0568eb287c300d41a08e5880ab03a402a40f7869e01e2056c33706920cec6aa8d4d15822b0c1a083471a9635441e083e10ab501566a786210d2a043c31680ad1aaa03dc6a8834b00aa300c02980cf0036005430980e7008a00fc00086291a9a2e9430e80c500f20d346a5907120c91a5631680ad1aaa03dc6a8834b00aa300c0298cc31a9e1094001467d808a3a3a316cd4f017e02ec8328cc28b5316a46a94621815a355407b8d51069601546018053019e315402086130c420f4c6a985a91a99) (ReplayFast.packedGroup 6 0x6c42dd8357090d1ae60ac8e1109763cdc49a8ceb01ca403c62a813b204d039622e89ef0872224c43c84d30ad2409c12a82cb01ca1ae2675c1591c2238d40e684bb1e6e24d44f7854b0aae150c2dc82fb0606281c1498ceb11263fd41678b1499d712ec254843903e633ac0bc4e3589763cdc49a89ef086a27ec2c7846109062bc4718c2cd140d38464f7843513f612ec25482a90906073480c8461154a2a2c0ba82fd140b07cc4494a0389763cda225c3f5063e3974718844a92630e9c49849eb87423bd24efc4d50abe11947f18eae890311fc24080789213157c48449dd809a43624dec9bd21a1275e72e830c937b38cc3038e630a5a3aba34fc69f1ccd1bbe2b886ee8b0713d42c19068932b11dc836496d9cce242c85189108c97180432549318ad63782046c213011903de02680f6839b07344de48dd89f6223e1728484857304447b141cd94060ae444781cd140a237477b893091bb277c4ee87030c0e27aa0e6c8dd059a24c40e682e1058a048478d841b0d4e1bec4f548dd91ba24c40e682e1058a048478d8e73083523762b38255024a176478184951a9e25b215cca031b961bc46fa82d111ba281471a89df057224c246ecdcb0de237d472482d111ba24c40e18fee91bb265446e82e71b961bc472489d71c9926566e586f11bea392416884d70ace384479c86e9132a24c2708ca051c6a38444ef89309e7337d4724906b05c21ba44984995932a0e8420c8f1d8242391271aca0513ba387471a4f1b86ba25b277bc2cd083d177e27585de9ce7384c71a49eb9de627aa71acf390ba938860558ec51e3527de0a38bc093bf3da416d88dc93bb178c2f08e3d09d615dc4fb88dd1c8e265215fc3a1216a3d5415f8703093a38824ebc121137a10641d0906b1329269e71e8e310d9111064d3844113b9246621884cf1c6a3a6a220c44112320b3412a89d70d4e04944ef86f11bea3c7478149df88823d2448c460b8c160af24e5c43509111ad635a84cf13951ad635a8441059a246235ac9df1ce61ad276ec2af1d951ad64ef89cb0aca1ad22efc5df1dba14bc7cc4edd9c4214a42ef49d7888224644ee82cd13ba1bec4eb4e7388820b6448c4d2784aa3f724ebce9b1395274629782bc931313442b285d2919f072473944418882391243cc1b702ed1fde5d88cd50296318a3facc6d02962eea220c44113ae277a35acedd119d1106094812b05ba176c4e886b50fee1fd4783802d089e21e44e584d302ea15a44c484411c82108c18c83af214d274677b8dcd119d262677b844f10f2272c0bd8d26919f178c2f08e5d09d615dc4e888cf1c8e262277bcef713af2774227887904ae42044eb8eed119e35244e550ef8aee3baa77bc9df1ed20b6c4674e7389fa39ca041c08300591a5677b841a8cf319e485886950ba5432e67b819106f20882735ce6b2195425e170906aa0bf2ebc630814b19a53fbe0928f030a7610627f2c3a1024a10723b3c5730ecd3f6e27484469f9315c47f24f8f89b63fba7c4c1e901720792771ce491dc50cb6196837e9e1b3c9c1864e2f9f6a22f2330c2d70bc50fde1fb83331dde19840798e40925f178c2f0849d1f1124b61708052845f08bc1c9850e9257138c2f1492988be433a224c6f70d161be435f85710aba151c29f84491f92165248fc5470a7e3f6a11ec4db047a148a48ac521095a0dfa484c571099211947f3468d8992417c34685d091fb031405548ef8ade3e3c85248a588ca117c4f8484b86fe1dc61a783348edf15fc2de430d861a24223b5c249212d0c363b5876f061a24ac48a88fd125e15bc496855f11de1b847128f511e161bdc3458ee90bc23774717814908560e441c5842908021dc437c864505a6177424e88a51252247c700884b05a23a823b8ceb9034a069c2ca476d827a0f32186c56b11fa24bc477876d0ee224b47128f51114a0aa41718e830b021b84494860104860aac76186bd1e1a0c32741c4d50a6614a47418e629ebf38947af85e10d4e14cc73148fd9e7e23f42fe892a91fb23bc8778e67210a23f2877c6a70df63c2c49650ed85ca17ca875c6430855317e0478c5ea1d31c0c3038dcaa1cf0364872c08902592f465e8814b1901438e1938380a1c3108c1bf4d2782ea349a7d6cdcb05a205d47d686f6a0af415c28550df9d223a5e74b8ef2a1bb034430950db86ba1a8220fc2d9083d42562699094a11f0b8c847444b8aea112a4b2c4c912c93b2e2698eca82d305a40da50d9808e0e0286bc09506df0d741b74e9389a63b2c0ba8e92a1ab0404309453d8a7a1ada83dc58320f5434e1658898a177182485d50d18d5e109a867c4e10a154336173906aa197071415b43f78b120fda864ce970ba13d566f68e331ea9431e2788382a18b0e3c265850ea187138c28550c18996216a7e0c0251f813d567aa841ca17f059480650bd8b96070c26686a0a1770e3c21350b98ac2134421f50b787fa109a385c34b0c21107e15c8e750e16107a85ace750e16199c35383a11c42126c20e43f786660fda261c375098542ce0f581ef09853dee22e8f7a865711e42c484ed0656115271cc4e11c7142c633c8d40a15f182c15b50ad8bfe17c27d6c65504dd116e7d6845a9ce313f473850ab89921742854c06d04a13c462188f111de5429e19683169e5f1bdc37886dd1c923cba852c56f1ca5361635d8d851cd9)))) (q (q (ReplayFast.packedGroup 6 0x12a47284e9588c2117c0e64af795ee29f270cc54b086a150c70c85b89c2b00e421c84370112035c0164ceb9d2a434c49d4445888a2c3258acb1506960d2458b4b159f0e2c92222cb1b088a2ad2584c1e103c62a4a573cb2f161210ec553443d887a2a2a2d6c4bb0aae16b2406c4b109722032331cecb0cc6342a557c357081f06ec4e543cb887219c214bca9f141a0dac54e424594ee077453d40e5852e09140de80e50a0212c425d84a9086a0aa424483cb20320d441ab90231c2a3cdc58a8e9515322ba45758ae7008a33ac72885230d320bf45578a7b032e103a675d019153238541808a7b204a273c0ba887c962b0a5c80c80e50976385479b8cea848b0a5c1228b151e362bc258ac297048a039425d855715e240645528f39026a0b1c70a8b151d2b0b4474a4e15897612a470a4f39848a0a5c80c8aa515e212ec2548a1d03f2078c44c8f371d293c6e80c8f80879710d40de83ca9e07284c572836b15d13a5e74487349d2307dc0bb4d4d9d962b4e33986f71b95209e5398a7904ce29ea411c33b0c250a5e072882715a6208c14b84bb09523cdc6a64ceb99d624ea569c54b0aae281417b82929047209c14b903b0a9612ec2ab8823052a3cdc74884a9097607cc42988870e6a409c16684cf01aa04ec54c8ad3158242347168a13034201ec7ef4823904e0a5c25d84a905a60b8c16e81f310463a4681382d102762a6456081df142539ce55e8a9503be2842718c1a1034a2a4a502c435087209341218192904f03942a584bb0aae3cdc502824d0492090c71b829305a6208c2ab854b01ca2814121824d1c6e0a4c169824909763cdc14b8826940b12ec79b8297095207cc18282d305c6208c413ca0512762c544134a059b960b443788a991bea05d468589269047221c44c883f10a6133c6984297a07609142a58557087210dc01d817b1b92403c14b8add18aa2bc4134809d1046290a35cc435086e0f8c19a4245848a117407286b90a9612c42ab84a9049a090c71b829305f21472501c81d08c220ba446c5910cb5091612286b988ba12a407284b10a41091614e86b901ca10d41158a0505fe09245018245110e0b4457942459c6211841868245111938c644b8939048b0b441224a0588ba03942a1864a8b5b16b416346b981ca150c22e89f5086a2804230864b141110f680a8a72880f409453d40e5886a0394203843d1f3e27d221ec43d0d722b742a58557140a0a4c6e48aa504ce2bc2502c40705ba24ec2038835087a1ae456e903b0a96155c21c843715e209a413382cb14862a9444c8dc918aa0a5c04e88228d7310f4203854b0976155c25484350906403c35c829306e6409c50282f91a9b24ec0f98ceb962a2264413c2cb15311ae621e88271ff610d4241903b0aaa150c67581b10b5e396c71883cc887b10d4154848301ca1ae480c8aa5080e12ec79b8af11f0210f458ac9f502ea226221ecaf1097612a40f981f9107224ec1788ffd15fa0acc536440781ca12ec25484350992101c14e82a92032120c35c85671e6e2bc416682d1061a24e442984e10ae207cc1158d4c880f0394203843d162a40ec2a584b1097212ec2ab84a9086a10e421b8e731f2e05e40bd8dc900ee01bc0fb8293052e0274171802d015603cc19a83829ce7101c8134e1184aa342c0e1814905792c5621a803b101e401440e443d887a155c2a58ceb05260b8c21a8483155a209c7fd84371e86421c07a89ff804202ac4fdc4b109720e0a21ec4350906101c2aa84370a8616bc7ec83cc880f27fc203903b01ca13242a58557086a120c718829306e60b4c1718b14880f40ec072854b0aae10d407589ff0906209c556858f140a16bc4fd827d079e38c414982e305f6384474b845d0992142c2b28e91087a0d042038adb04ce2baa718c03901d238b40d88e37026e05040548ea6940b2ab421a84831e8609f24ffc9ff140a150c1df8e0c93ff0efc4ff4e1189ca138446d469ba19210f2203c16f07f2142c28680c1033e1a6c53c8425080d2c5646a8d31124d2ab62a58557052a3e741718698940b180c85049ff81ca150c22e8e0d0d7127ee36789f38c0e3bca4f4c1091d1d09be12a82cd04dd1c365538acf03be287a34cc1b11c6d101e54a8adb14f22b640198109068e101c34c8e59008a010c3868ad7155a06c47024827886a01c403784869047035401646b9886a1ae4235845f13fd1ae621a89e913e5195e2848ace88c72a2c81b8a76848b09542b481c302ea3a8432b826e81cb27bc21a89fb097612a421c86b91e6e24d4072824508c60a9473981791409118e4f78823104e10d44fd8e3115a629ec5608af10352041c05e846108c6196a122c0e513de10d44fd854b0a862c5412282f105f2384258ac4bb1e6e24d44f78439047e08ec0bb889305962c52122c4bb1e6e24d44f7843513f6152c2ab8439048a224c7398e939ffe0a4a739c29d055207342b0846105960954749424581ca12ec79b893513de10d44fd854b0aae09145038e3705260aa40e682cd08c22bc2072c4bb1e6e24d435c854b0aae10d424182a901ca39cc1498305036208ec71b4e73886a120c35c82a91ce627bc25d8f37126a0394503856508ba12a417c81f302de3a4433986f71d5e25c2739c4350906152c2a1830f1c3316ec1ab8e189c6b036481f4e118b7207342308b2e99d7152c21a85430906) (q (ReplayFast.packedGroup 6 0x1c7c3bd87310fc61e9409281c306ba106c3548e7505963bea38fcdfb144a04cc72687b10eca1c7c167878c8f6337ec51281331c9a274451d86fb0c121bc46fa8e4902b210a41fe87b114aa0b342514a55a19a1d723d8d0cd0f61128e73084a31fdd27463bb882b0e5a1f743d081250386135c16785d913a2353a51dc55f14751e3622087cf0eca1fec3c681250abe293e26a8d4e949b05446224a4b8ab20f32520cc87172230f251dcf0b1e561c52517cedf0799289611d8fc2896b0b6412a82cd216108ce0258047098212d41144203840608ca511c50906923ae250ec1ad05ee0a421dac3b50786156a50cc25b01c528561358c188ec71d8c5158a1902762a0c05a8a2301d2285250cc76302721d8c51585550aae10e40718a15143228cc51180b314ee300c56f8a72943304fc3b14a1780060c642aa85430799285601b8439086e2b123b1c76301762c7c05d8a2b150602e41818ac693d30bf43fccf97204d1d8e50b80c1141e28ac56a8a0a8deb06540d381a30ec5000e50a83bb000519f619d8e58888b086405540838c324182001ca15153a000c222819d010628bc33e8003088a068c041827f0de91d8e25d84a908723a4454946f584f228bc80c8a9b029a292a33ec67d155629340a28a5f029605345128653156119f613f901915211116001808320321112329c0c71e8511165178a9104f209fc202cafd029a2962001ca15078e000c2028b0f088a28bc58b80bf164a40cc52080311f6e293a222c003142a2c5451784351632111450c86530dea0fb41e38a571986406a329c083053a111450e800314322c545088b0f145e285458b80bf086e0c741e380752066406c02c8cc314ca194c3098a57207a00347b183cf20b511165178a1500062c5c05f8083162a10dc1e3903320360c741a68a1114ca04e481e4003810628bc0ac8003200e109422280bd05fe2b1a222ca2f000610940418b15080a284408487630062181402c86190ca619f4532903d088a04e450b4445961a3244661800d14aa0c8c13f84448ec728bc0018a15078e406a192c3250c09000e50a8b15080a298421b831d00c60f1c0418a2f007a16b40018a3b13d21fe4166876293d328444f44a61945e28ae05f80bd1456407c563902f04763e42527c63902be28ba50ec033005e2c9a508cab304fe294a33ec3cf145e042450a8b0d008a0f4c52a81111ec6299c53283c7147d101657f8a148107285458a8a2f086e2c0c33e840514222c9458d8a1d156e02fc1e38a43063a00c41a68b11008a38243028acf0c32020c8288a6c9423285433e8405145e2c0c58a8437078e29a456d8ad9142228e421280bf00620c741a68ad7008a382430283d30c32293c828808314c129a650a83c70cfa10142a585430b7a28bc5818b15154a2b7458b8a41143202fc09c861301a629a256ec5910882109480d826915d12a9650a84370a860c741a6854b0b7a28bc0228b0f161a109471a4a6581a6184a33ec439032a19f40d481a302f22a5233ec19508722b740d08179154910165328a2f016e285458a8405078e000c5214405942a10145328a2f016e00bc5818b1515fe19f456b440594ca152c2a185bd142a101471a83c7148110165328a2f0a96150c2de8b03142a2c5457f84051c6b16442204405880a2c3a532ca2f1606285458a843516322adc753901b14ca2b6c0d48405161e1bd41f68cc314ad10160d48a2f016e00bc21c80451f6e181430d8619192209ac0038aa1080a025a532ca2f142a2adc753901b163202dc0178b03162a00f42128ad9035229947968b0d008a181430c84b10972060c52a80491c6a0e0a796ca2f142a10d437a83ed19862952532ca2f142a2c6405b8095207a3cb4586837914c93cb606990889d4f0f1c50a4e8b834e067c0d28aa520322b7272dc1bd1cb52c9e506901914212c4e022833d1d1d2c1608480fb14ad2ace022804315652c0e0848b01820e2b6a515c0bf14552b3e5929043162128be5678a2f142a10e409e8b0300ee0c040bc9026890f10d42434acf942a10dc7ec83c7159e29cc5198adf84da29ea567ca8b203229e42a5854307762a142de85911f2e12c425484630a420732517cb01151a28541dd8a15153a28bc5968379026604f409f8b13163e2c9c5978a1f14de291402280bb01a640b40d481a715be0bf45674b03886e0c72580ca15014612c425c838315ff10dc1a6831c95cb03e486e4ad58606287a31ec33d0c792a7621b8fd894ff0b3c2e94657965e195c58f4a65807a12c425c85550aae10d402686f51d4e0e141e383ed01c51a6e2b284cf0d3529460878f628107012406c8082947b12e425883848d730d3c35c4a2792aa049447a4a1595aa28f45828a51079e3cb45818a2707da2bfc19e8137027a05045328ae514fe28540848a9d2056186c7458403084a2c02796ca51160a0f7c5134a5195aa28f413e8a2794a22b5451e813d144e29fa562c0471e59289e56a8a3d028a052c5328ac5144d385606a860c958b011c70a4a9d83b6078c0f08a9d07962b12041c439086e00dc0414f55835a085471b4f3980fe02e404b4ad59e722b541348ae49e931b942c94f4384323b1279cd01915ca09b454e4f1b81a203e40774e5186a20dfa004c009012d281619b840f160d121e0dd851b090d1a662b485671109147e25884a9140a394434c851e9ca3) (ReplayFast.packedGroup 6 0x202c3a184c70d9a1cea286c1ff0d96207c35a850d0e7f08b4398450d83fe1ad439f882b0ade143440c86cc8a1b1d140ff86cb103e1ad427587c10a191d160ff86cb103e1334398cfc30e611cfe0ff873f0ff51d0e7be86b48e7f07fc365881f0d6a13ac01c803d208a1f1c85187070d3a202c263873b8f72143a365c1ff0d6a1b2c16d8f510e0638cc3d287e31cc614cc6ec472384aa3e6a365c1ff006e00ec36987308d6b0bb40ff874c8cd7099c50a45df85ae177a0ffc66b05da00e401e81ff0d6a1bc46e6873b21461e1c82288070f411ad60ff8ef30f2507fe39181ff0df23c2c3f8880883ff19ac28080370d6a0e3c2ed87230c062d9401e8dbf06d200ec6958b1d09c61b2c26485c705da1a74350850b0a1e10ec404874303fe3fe2391c6b50cd6138c36590a3071e13241768039007a411439e856721561be4378869d1bea143c3ee822d0eba113c38c46cb871e132417687070e061a74303850f0fe208ac7e18743045a1c8a35ac66b09c6176c01c803d0d961ad482287b30dc21f3a365c2ed0e8219ac2b7855f21562064378466b8cd6159c176874709d61b2c75786f11b9a1cfc73687bc8e7f0bb43a38039007a411440381cc8de70b4426a843102ea2b4c6f38dcb0df219143ab86a08cd7159c37986cb05da00e401e879d0e1e1d0c1688dcb0df20abc765845d0e7e19ac39e90451e4e1d2484a87448f3b1bcc2b386cb0f3a1edc38186071d5d1ede27587b71cda1c623dbc039007a4114403872c8f3b00e401e879d1b961bc46e68f590ade15dc40490450f6d1e7616881c109d61b2c2e38e9b12321be4157879d06d2379a3cece9b0df2191436581c109aa05d40f4475786d207a2379c03700761b4a365c2ed006e00ec379879d0e761c543ab82d70d951d5e3c984cf05da1cec01b803b1a621b2e3658756902713b44ca45df838a177a379c6f3102520666e68f589027372c3788dcd05da1e8439d88078ade3d62379c56705da00e401e86f30e8e372c82284eb0de21ef46e68e6c8de70bb400b80690e7615ac3798fe10eae064c1b947dd85ae3d4a3ecce530faf3874855479986d21a82394cdf51b9a0b64497471197e6308c2128c248c971914750444989c61432176c44905da00e401e90450ad61c443e385770e521c1c34e87990ff6192c3988e89103e138c26387d708ba117c50147d78a161ee61c787a48c971c1c15784491d9611747da881908be192c40f47998e22202a394c44905da39742ee881909c61b1440f47118e521c42392c5670ba11c463cc87dd099200f42248039208a1e6439287110bad1ca63cc8449007a00e482284cf0e4a3a6c388cf69144a0b34388472585da1be4378869d1b9a3974392872909c6428c495871905a60724734472988921b1484787288e4b0bb439287b91d12428c4094799889200f401c904505da1f648748e5d0f7215dc2b385dd0f323a643eb47d988920bb43628fb508ba43a46a6880721461eda3ebc44905da138c27387d90d8a1f5a40ec04115c91fc62b28eae8fd318042db47dd93a21c8a3e0c80b08d6207a370c35d1da51126034806b0fd21124370845d091a3a2438a8d4d0f491b8622487e905da3ed43cc8e5d0fba1e92224c7c10fd21b84230845d08923ed43eb476180823aca370c7f108920bb43e0856f0fd21b843ec8e89103a39742f082d305da1f5c40a82d90ec1207652b871a8fe311243e747dd93e61c0a224c7e90f8211242b082ed0ff63abc4f586f10f6637347238e5d0fe1112622482d3145d11263ee87e90f821584176856f007200f4034806b08921174244881d0b2616541fc829d14aa247c1e64a5585da15bc2ac8eaa903b20743f444498fba112417687e91f6a295452b8e5d1031295e76e870694ab1f043f48461103128be3ee82ed0fd21f04224856f0bc21c1c1578ecb08ba1184501cfb51031207676e86ea902b393412b8e470322162c37347dd85da1fa43e086e10892207c74487308dc31344271846b1039112617687e90f8215842b785db00d201ac74c8e250dc239743ee88151d12123422448158e4a391c38c47dd8fd20bb473e81210f8215847128e9906ba1f747268815059e107a40ac2ed1cba391c18647dd85da1f042b787e90ac237747308e4d0eb91f063f482ed0f4220ac2b28ef30de237343ee8e991cba1f0472388148fdf14cc72947e990121fa43f74803871e3f8a3f4c80300d201ac3c987e90912202c2af8f0b0dee1a2c3b38e470f6d20761c7850b0d9a3734852480388ba1fa6404879310163c2c3788dcd05da39747da880288931ef479388d685db0bb422487aa8f97303c1368d7088930bb450188250f9620bc41a855f14aa01a403587e906ba3abc37b86f10d163924517848d1f6a207427082e308912956033806500d201ac2358e7e945f0bb43e5882f0abe00e401e8417073e14cc5174a0385da20d417687cb101e3a5c6e586f9055e3b2c22e8fb5140528ee2188e8c8f971604176883505da00f401c9045002a019c07a87e9144a1cd4176803d007241143e583a10b8a0b8c1548291052a06442b38dcb04a620742bc8f2e8ecb019c01c803d00d614fc3b249d19d12201a3d8cde91ccd1e3626485d68ecb15342c2871f882a0f32176c039006e0054009803d0e3e050c09682ed1d6a151c2ac83cd00ce01ac6fd90cd08291c7e0998a251c9a))) (q (ReplayFast.packedGroup 6 0x1edc3448f5911821ecc75a82d30bc11a262af856f0d111ede2af87030c0e3bcc757894e8f67157c2b7839f0f661a2634485dd0de23e123d9c55f0ade241c4a68eaf0dee1784345856f0ab20e7c1698eab134609547a546898d12157c2b783fd07ae3ba42f0814d08511eae2af856f127a3c2c37b86f10d1637346fa87a511f21f7412a82cd1a4e22dc7a582d31d5625f23d2cf591ed222da350c39f1de90d9e265869d06ce1a823cec56f0bb90ade16682b68f27126c24b8fd48dff41ac07a4667891e17842f186a71ec112760d38a22891f1c247b387091ede127437d8e3d0bc2178c294848f09d617443d5449d8e1224ac37d849d0cce17842f18529091e13ac2e8879d0dfe391c4cb46678e123d9a29ac57d102611dc18f85b707f20f5224ec7090bc61c2437d848f093a3d742f0449d8e12178438485c1093a3dbc33385350dbe1e4c3d246ff89d611dc37f8e2e8f571e644fe47a18f42229a3d2ce3d061a24ac49b86c512651e8672388fe8f3b22f437f88de8f33266c72388e28f273da42e045f18bfa17c23c3c1ab20c91e0682780a08ef7162c27b90691c76063c1fb83af06ca3bba1fbc58b09ee41a41fb477789f612123b9c22d1f6117262e490da8ecb3d6c3aec7491e6d1d5e0b18161090116b62da830e8027004c2d644818026120207bc01301ed0fde00983f688b7004c22d475180263fda3a6c01319f51976009865c8e93004c77843af80260eba120c01304811d1e0098e028e8b004c7424743802639ea3a0c0131c810ea600983a88e7f004c716473d8026381a39dc0131c0900b6009802c80f3004c03c473596be077c691473189fa13d40c9472d9c7e055c0a78c488cfb011433e463d808a18f215fc577057d1c562b38fac8d8f159438a44bf897e1b1a02dc04500b51c7e26b8a7e8d1b157c346403d86ca00f2222c0c708890ba617488148e370eb4853471985ce233a00bc2e7002d128616a84a08e2b1714788470f8b923cba37ec5771db51b1e2578ece8133159c3634017839239c2005c01306ae06ec742400586d6001430d80990002002c00b46f3a0923e9233ec0bf0cf90ade3038ded04aa3f3c24a82b681bb0a6c14980dd1d791bb62c683f48cbf0134024857f0816192e1d383f4895b129c25683828beb053c0ab8c408407066475f82028be7053c0a68b7e8b87012c023804905c60a4417f822089870df42614569822241247d344a583c23ce220ec0131bed016e19f805a864b00bc19242ed868200d405f81070c090aee01780af05750b867a0842284df16042de420b874e15fc25241ff80e201bc24541b985223d1414a409386820d246dd4069871e399c72486ad216d019e26681c1045a0792032c2cb038609540ba856909a61be437b86f1055e191432a8df51bce07947c4826f04e20af41a281a50206299202dc0331eed00f60ea80a9012500ee3338e750d4e1bf420e84930bad00e60098079037206ec2dc4037802601243764017806a0dac1a08ed0802b159c855401380b607fc0098835104a00543c0828103fe004c02d882505da1d4400b8735045a00543c081c5106a0b3437c86451d42203a00bc01704563f0a00bc1ff002600543c0805b104a07fc3ff81ff106a1324176875109ca3f3c37c869d0a1e0e3c3d5401583fe016c0098825002a07fc1768751045608b47e18734802b07fc00987ab0026113c0ff805b104a20d426485c505da1d442728065006e00f403482510e6a0b440e08dcb157e352c5aa87990df1004e1768013002a08243a44015802600ec00b822b045a1cc410484c909f600548468776802b3d3c7e1872c802700ec00b801304560bb401c40138026158c00b822b05da019c00a820b05c23f0c835870f01ea1cf46e585730dee1a2c2c38257052a1d0414e8f28841700ec0098017045608b47e182e120d61c6438d8ea50e2901ae264908c80731cfc3a6401389f600e401b80150026161c172906b0be6170c0968301028500ee105805b041207340338039007601ac172906b0fe610543de83fd183e34941368d8a8417016c176874709f60b4c16a877307b21212104c4fb05ca15ea00bc2e520d6082427d8587090a17cc2e1857b06020bfc00b8fc300ce01ac20a82ed0e921d0439e870f07fa0b446a84017802a019c07a856700b6197c176801700d2095c79b829b037e05fc0c983d92156139437c864d041a17d4264820a8beb053c0ab8c368b87161c2f9801500ce03d414a85470ab217f40338039007a01ac38f420989f60bb40338015002601ac3a68209053a0b9483587c701ea15ec4158587052a095c3fd84150fc604b43bd83fd024a3d322bdc57b1fd1082610484210ff61f8c3e383a105ca3d042fe882b0ac60ff42b985970dca38cc73187a4841313ec17285f50eca17e2102c58705d6170a02dc2090c02016c257803700761b4c0ff90811e6e20d439a87810ace0812104c1ff041242044174209a10200dc01d86d303fe20d439a82d10c960b7440781751a3600dc01d86d303fe1cd40ba82ed0ea2070441a82d10b8a019400980ab0f562e6c10486f28c9700dc01d86d303fe1cd42b18781040b09540ff82ed0ea2070441a82d109ae171440787ab0de6174c85786f9040a192a365c58721d91ad62b48f3c8cd719ac3e5450d9a1e2d640f18d5683ff143411581ff0d96207c35a84eb0ff6) (q (ReplayFast.packedGroup 6 0x19637c82af00ca3b2a0bbc16702ed190e25984bd0705171601080aa8b833f1c7f645b18b8a42422bdc147149914f603990a88a6b031c03c45118846125e27d857a8927334c6bf84251af51246024804b052106c602581b100f111fe6e28dc288ef078c22bc43b04c90946038807704a111561c78934888f30c40a58b8a88330b6c41d43d5892614b420b42e9871e278a132c2e904ca212218fc48f0d4e398a174c31f110e0ba416983d5110224ac3818607050222121eac31f110e0ba416983d511063dbc381841911090f5617482d307aa1c0c15b888488330ba416982b687ab0c7c44382e905a638f47a8887f0d8a20f21e8cd1b1ad609ac6094265910a0c7c4438e4510d20484358826485d3221418f888707a2220c1ea82e910910f562af831f110e15bc16c8f3109aa215a1e8c3d1063e221c44286990db21bc46e6826510920b3439443d18c020aa4442831f110e0c1c1848243026620f47228f5105b6212415b8702863f21d417283d11e7e17fc44285fd1106157c36c86f70d161a3c44083fd0ece242422e887f20f60c7c7c6886887a341ac43043b7834a3a3a1b0c42b0c86175a1afc13319950ba62b78f69107a0b6c4348f1d1e3d09967a88e5d107a0ba443f42618ae6386c3458f4b088e0f442c9424b89960e3c288417189ca1b0a0b7c4ad0a45049e2b28e98802305c4008824b0faa0e7c130812712ae244426a8567059a09542e986f7147626d2093c26102e205bc008824b0faa0e7c2b3826511ee049c12a8491092614f2132c5671d3109860b7824b138e25dc73386a302e224ec00887d5073e095451d89f484bf132c1c790ce82e315342ac875d05ba397a0b7c24b074e0e7c4a589850d12267a093c56704aa0b3438785d28023092c1d3801112962614741899e8023092c2b98011138a25d47418a08802314a412583b1073e15140088977138e399c35282af0d3a3cd44f086011c1a281c22e84cb071e27d433f85111d9610fc04a822b20fa2262008c529049600444ae8e991355004612583b1073e151479a85290c0200444ab89c109aa3abc706838f0df211744da82af0d021a7486f8ecb20ae14440b78873012a08ac0f840118a523a0c3d487ad12e2383426490ab08ba259c37c86f121be1a6c34e8e4902ea05c420c86b710ba126c1af8361089e142c47b8395024e004418d424b84960f543ea83a70ab20e7c2b3825f0b8214d44a984d51d5e3cc437b86f105a637342ee849709d61b7446482551d6a243212fc24b0faa0e9c1cf825f04c215dc4bd8e83128109862b38eeb04c2098c4a78eaf0dee1bc46e68e5d0bba125c27586dd04aa1aec4d784771f6a230a131c7d7214509862b38eeb12f5097e1258567074e0e7c77986f11b9a097c85182611dd61b1c12a85b084c31a841258ef30de2373412f90a30df21a7426783b1074e15141308455127909861cf83a704963bcc3788e491b9a098c1d8854d0ab21514333841705a60d6c27b8e0d05520a4c22890e084bf092c77986f11c921f541d883a7076e15341cf825f0aee11fc13042638aee15d44be8e63128509864bf8e631289097e77986f11b9a159c77586c704aa097c72e85dd09be13ac35d84571b92108c131826104ca305a131cbfd04c6347a35dc8c51ed20c322d8c7a511f1097e3638ef30df20abc37b84cf0ace117486f86bb04ca097c60d85b118111a8612583a70ab20e7c35046bb9d8e28ea350c6a10aee159c877894d1d5e1bc46e68df51eb2230435d8eed120d1aee2bb82cd05b2349a350c93f12f21a2626a835d0ace17443788e49082d17062948577130214d67758eb71d06251a1ebd069102d092e1d883d5049625cc1eb847f8c023cd220ec25514750f5e1d38545073e0ec41ea824b129215dc4b7895509c63b4c2498d851dc61b344b983d7116a383422e8449045a289c227885a87af25544b784e31b0a3da4513424b8a8a0e7c2a683a707620f541eb824b083a398c35286a70d3a1c242478e5d05a614d423f899a8a6b15342ac8e6d214613ac46b88df0322037223fc997099611561c790c308ba383220ec983138626fc2bb84cb071e394c383869d21861174705424b87aa15141cf854d074e0ec429a86a71cc6260c22a8707055e270c4d985c10b7616dc22e847f0fca10741258ecb10e117061cf83d50a6a1a9c7318601138514d61d883a70a9a1514384853508ab15dc77084548a6b1c2472e899b0a6a264a22ace5d076215342a28455138626e429ac4770fd111562bb85e105a6177472e8559073e151435b86a30d1e115430085350b823ad479d830c88ab15dc2f082d30bba13ac2ac839f11c63ad479d893687af11044c589a912b615dc1ae87b70d461a9c34787091da6397427189d313b2180429a43d58d120e7c2ac83a70d4215bc2a687ab0e0a1c0c384868f0d1638cc30487b707fa10a41eb83d508aa051435d44558f721d9c23089b287ab15bc3db83fd08520f5418f86fd137213dc22a845d0b261ee62b089b28dfb1bf435d47b79352398c4ad47ab8ade1eac4d48e6d0bc213ac16988d11d6a3cec48d47ab8ade17742f084eb05a61eac4658eb50f670b6448747ab8ade177424d85e107fa3b8c20b86ad0d4610a4347814d07ad1a864c189491cc61a9c384848f0f3a0b4c27588bd1d6a3cec48146898faa0e9c2ac839f0d421eac2b78559073e) (ReplayFast.packedGroup 6 0x3e9a0b5c02d07520c5a070c0e10bda0c140708005022617f40d785eb0bce17b42e686ff01b60a4c1de816b20b105b62d7908282d712e47aa838282d3044c20a807702f2009c07a40e185ca00141de81131e0a41ac2a585e8809f03840278c1504d63472070c04f04d2099c5fd40938cd63482042c4c9099a430203dc8a51f7a279a039c10114c9013e68a8c0d04da35b2002c005009e161c1728168809f0b94002873d060a06cc0bc8023004e3c1c09640058bfa001408e82ff11ba06bc2f385ed010a1734280807b01260efc1de83b107763ecc0a1907b02d6011c08e81af0a023ecc039804f019e03842368a53080a11bc3ff850902b6184c22b416b8bfa2374002811d0bce17ac04283bf02860ec41de82ff0bda1f7403b850103e213742e6816b0536155c12b882482d709d42ad84bb0d89024e2fe800505fe23742f380850b9a14041df83bd07620eec7d9846305de09d42ad407b903221d2002c3bf000901ce23380931b820ce46de405b829a052c5de404f811243941ba8f070d11001646e85eb0bce17b404285fd0a0201cc0a183bd07620eec18285cd04ba0014027834f20120f742ad80e106f2050c2e6850100b63f140b587b9009a215c314861d05da2124197802d00f6023c26e81db012e1b7202dc335004a095c096404f860a1734280907b009e18b41ba823b09ba409c109404f809e0bb442e8848809f202417687b902da215c02d8628800b14040398005103e3334434804e84bb1d8c40b855b01c2011c044837921ca09741ba868882db1ee4020814d029603440b68bc280e70d5c246862100e606ba412c5cd10490bbe65982ee872711ac44542ef90ea32fc17783928c471ef431144638a0210d42418462903302f440c48759032030405c8b4c8e7b02141df8142895732bc0a28c7e88e3142443a446d800607c45078ac1159a11dc5494085895617b42f3846d010a05a60b48dc9053506be1a78e7682db1ffc23387b902b6184a042c4ab08da047417f85e70b9a021404f809d08e2012c0d7873d01ee3b6413a8ced03e612a4443902f02da0ea41de855a910f0a642f5838288e311b417f8085053202742fe84ab0bda04742f383bb0fba018c1a7829b0ab20c5c3a840858a0217f425585ed08da0bfc2f585cd08e206bc26e80850842089a042cf9101421e0404286c5844a38da238c4ab0bd6179c2f685fd0b9a140426e8421044e1e042ab829a88db04e436240938676024a233c46d08e2119c4f24885a05e1b0a362c4ab0bda0c1425586c5205e17b410a82908d8b12ac2f686c38d8a1b0a255c4ab05ea1dda441c587037112ae25588829103038c39f44ab91020be411d84ab205e13ec1c2838120d60c543b848819102220e172830491033e4406580871e0121fe0a98c8490eb32ac0a28c7890af060c42b42ef85de013a2facb7d0bea31c2361ca410d862e140ab8c2a87270e4c5f7480f828a05346534809820220223dec1a7033e06943ae8d16814b00fc03e802f0c22029430d822d012d188e3ae86228f6f023c016475d9b921d72311c1a1035234321c9cbe70a122fd2177c7b70a12203a15dc2ef0521029605282ba809f32fc40e8c40800b00144348cd1034632d2002ccbf000a013c1c98874800b32fc3db881f0c461ef440e8005187d21d65a28cb7017600121c9c0bb072e0e4c5a78b4b08762562434c1a1035232ea430c04b035a01e242bc857189609b462d485d834206a4627814b173d215e134826b189921265d5814d16e920f61bc8d5e906b332c0a28c588e5b1cb45e28ce7029631da3ffc7ff088120be0118027025920ae0f784dc904b13ec62f4807817e201a311c103020203e461c42ed8296053c1768c5c88df11cc237846913c914d60238534814b188c052481f97de32fc5f48bd516722fd45f680fd103d1b1636186c5029e05345b7481f8352001240cc819016e02fc5ab4819968e02ec6624817902e207c40c480b90162e4a40fc0bb016a2cc240ccb4d015e2e4a40bc0b7017e02c459a4815991a2e640a88c48901f33146648c3706922072405c5f519c1202608380fb17ad17a62e680f50bd2161c226480781622f323e0c7c117ed1ffe23289c880b72dcc5c0805b16f51fee5d38ccb029631623f9ce9b0aca3e2a3f4ccad0fd233f23e3c1010f8d122e245858300f11fa60a28c7a8bd3173407a85e91f8d1f8e1e9862688af30740a68bdc83bf077c22b47dd884210523ebcc8302962f4a3e7c14b17c11f1e08280f918851ee63e387b916cd1f2e07d810917bd1f1e0a5814f17b51f065f1814b16d91ef659e8b4b068a20722d2c5a501e91ee60a68b6880033a1c00080968f6f2fd440e8c4687c70d3c1f187ad822610523d5c5cd08450dee1a0837a8f5301fc1bdc31106f51e9625984bd06fd1d763ae87a5034e066469b47a58eba34bc0ce8d448ebb066c0d481a51a651d3669c81991a8d1cd6134826d1a250bb601f8b3f18de31d4638807d035241c474382ec8e1f044c07b46fd835241ba36ec26b166607bc33846d984ae1d32363cd431af214246c043f58b120fd2362cc2f190e052c5c346c38d8605540a4815316e11b0e5208147028a2de22bdc6bb0af605145bf46bb991615ec5cb46b78206184a358c1a1034a343a286c50d0d432d4c39a469996da2f940a88be282e307140b84689862e00b233fc4651f91))))) (q (q (q (ReplayFast.packedGroup 6 0xdd61ba84f10b56148a4f9c4d51ead22566d784251b651eb607e810718911d361ef87ac8e931d243a647ad912a1eb24bcc979052927b61488feb032521fe4f689f310fe30ea4f9c14d029230b24f6ccd518c6051464d49eb8bda0c124f3cbb118c6054464d49e5881a047a4efc33307e9185e058861716a12746204832706b1083e275820e92cf12bc70f41a38352068c68847c78afe102c4e8471b942e0f342a0904e88a3277c6cd41ff8e361f1c4b380ff17a906c60d8845103fd1cd66c58d6b0b22363a101c73517f2099c60540b38166080a0f4c17509a607a23d8c38f0f61278e72e88d693bf365c2128cdc92130ff4484425f88ca097a368c56f0abe1f62130c46504c21b4412f44e9886613a42e449d18ad616f20c7c58b0d0a414c197818e939315ac1d48f5a932b157c2b38a0883cf133411681c103cd2176219885c88fb01ec4f64189831211f47d7432988f20ca20b6c25502d916c621885b092fb1a9c37d8f6492f7159c52749799f560a6a15fc255057d25a674d85d309ae09922d8c5670b610ca619486848e0337bc38042418826104412049198e8205aa237c46f1ab5203e48c880f19c91cf6248873c92cf1c6c3e38bf08e93066c0d28d348c2f02c40578b98859315ac7ad8257059106c61a8861703610b263a482c892c700c40178b3a8c7f27e4710461f8392400223fc47f1a0512962a1854b0b7908d605c84a503c2187c31f823487d702e40d283ea92a325444b18ce2903f207c681496392a232240aa8b9492bf30a46d082691b050fae0f083eb094924664078918840308040cc900292b325640a489f692b3329c0a78b8a901f2564407495d848618b2407c80f186125660a4814518e525464a88ca5028e2efa4a8c149029e2e224a7cdb7029a32023e7c7cf16d5251e5e08c7302963392470c3050a320c2243dc30511c20c2a1e0c5810781211e43d82d1108d21ee43d82cb1235182e2b382550c15250e846830c928342cc713493f83da389a497c1a91f6d246664581531889154e2a48553052924562a085490b791c0616b87008b4720bc0bc45998b4616642ad48e18552180a41ac2d910a120ae41582d9104b0b4442643e58a7e0f921f3c83510490b7e80681f083a7074c16f83e69093135c42448cf854e0a9403c4419918a0b641688418918b0b6416d88aa813f027c25f441d8b9610720e5c1cb005909be7d3826e9187399c353848e914b2e5c0ab8c44906b0b6441a47b7905e3f0406c87b6912b0d5c290488b86ae1492443c003068a0ce4588409985aa0262440c1870521167e73a859e831f063c01648758e520c321eac5d707aa1752434c4f1122921762e385751d92397242bce251cb921262678264906b0b6c453482b85b224ca412c93505aa238201cc0470071207e0a48db6903318b43ff46bb8d7620640a98155170520665c6815718691aee5e28c7702a232a22bdc1491b5d111e2bd84470d75205e5448a6b028e28b240aca71028a296a3dec7bd151120266108be502a62f8a3ffcbd11a051cf63a8829485db0bb439e40dd8ab203723facbb719b915ee090857a8fe7133c3f947dd8a2e20aa3b9c4cd0ee51f2e1528a1c844b089451e40938b0e024a38dc1010f9513ce1b1871a8407010c101423d89e608f2192c0b706491276060849c896b159c25a47d789c2277a22dc58908b51ef657d814914d51ee6186845f12491d766608c5302962e8a237c46f1b5d09d63ae82748bd7370c6e38d6688eb0d2423a404f809e17aa3b1ce23089338a422444a7894e12bc111473d9a02331c2848cf88e631d4483b46dd8dba02fc05e8d608dbb331c0608cf88db73014613850918451b166a98d9f0a12365a344c0311d0119ae7e6850e8c47340c6588145190117ae4b489628bd304040838c1089571fd466f44a18fae3412246cc59029a356a058c0b1016e2cda242c0f902063182238c0fb020e3182237c5091b71119e0028f3e88c72f34656815118f5115e1d084a0811b0dd40464405902a10145c6814b186910160a38145170500e6063803887c720d464a437f89820dfa1eec14d029e2dda1d8c4e106190a26232895084530a2411442ef8aae155444042ed895611c462b8145192509d631187bd1a12068c6a2425d80ee3efa12ccce914f21adc51941bb837614d2112d00913f507e625484bb03f1084e25484bb03ed0746253909882db158c36d8f48809f11ac232895e800b0014180804e82d30884112804b098207440ea816a809f013c00282fb20d5013e2fe804e81431d041c1404f800a013c7dc806300ee0d3c1a98ed905f602840b680e90b0e0a54441825902d23bfa0b6c0a1000a0bec7dc8ed906a60d3c03b8063009e0ec409984fb0b0e28642428295110609640b4c375015205aa050c00505f60c0c0278fb91db20d3c03b84fb07061304112888281270bac7bc404f8bfa001408d80a107be05b430680db2092173401481fb20f6413470a816906063914027809304ea097410942758cd62ffc1348d1684bb01ec23282cd0619084e220838f12e60b344794093801e142404940a1800a17f417d906b0141038644a82cd109d02867dc8fed00ee161c242802701b61cc414940058b9a001407085b304fe0f8c109904d0bce0f7c113860d04fa00840a183bd0142416438c89fe8427038400285cd04f6121425883bd0762) (q (ReplayFast.packedGroup 6 0x15542a18aaf0ed900e601f84bb095200140fb80ff02f611b421b81de800b04fc000c005007e000402c8f9703f200e202cc00b096212e4728840e800b000421c8c03204e10e460182ff094900060018035097612a407f800503ee02e40bd821308da077c0ee82651f020d1437a809b087614045068a350472040432780012025001607f8059007e045413a81a302f637240ed8139013a1cfc1778a17019e1ae44438ab3000a14042434005910e285c00580030632180c0028a23087a09620d1d027022b03fc25884a90a42016401f854b001612c417a85f90c0503fe01f8115087212ec25481f710f203fc8134115801610d408a81b709120d5c50b4115897612a40f9803f08ed03fe005843520aa0d4480e4059807e2cb2027cf97071100fe027803f027a27a201fc04f1f2e013c00980590ff204dc0a0803f07120be41df81f913fe03fc57881a3044903fe4fd884714520acc57b40e58042032a02cc013009e00fc02c8141052d016617f8f97094900fe0058003063228142588435155e40d4241840f200e14041a8803f1e66147c1e5839d0282211c53d8a2b00b1013e0fa813d009d026e005843504ca3a541c98888809f07d41df81f50282004c09b80e5001612c42548521009e16b40d5404f895212c429084bb03ee002c80c811508da013c74581dd048a180c2f682c7013603fc06a86fe858f002c21a80430e561ccc393868d0e5d091625484b10a42401c32b887681cb12ec254814103ee10e443c800b086a120c22e81370962148c12289fb13f2026c02183050bfe0b4c07289a7061a1c9c3318804848b12c40058435090612a429184bb028207dc21c8879026e41541a88a1105ea17fc0728245013603fc507827f04461064423815b14f9091621c8879048a29dc0cf8a72848b09140cf8ac115922b1c2128846848b2a64505884681370d0405c8003006a18142d08e87080e28a4584809a842712ec25481f300060c6412241f5942e002c25884a9086a084c0fa85ab0a420e1c55641f5897612a409f81f7001610d4241817b03ea0c04813417b887205ea109c213095212c42dc85208427084c00585ad2032285c10985b9097612a40f982c7028611b402781dd04ca04840058603000a224442c8e7d10d90b1e25d84a903e6155c50b4213861e16e450b9009110e28442528a25042604e46e48a2315560b1a2dcca17001610d41ab89cb20aa06dc81345ad93d6180a1ceca0307390a5e80c82ff071101661a0800306323c0c5078058844b27fc00183191e06283c14b8795044911de7c88a3c873b000c01a8a8d142a28ac747404f8016000c18c84351e060a5c578804f12c10c961e78e0880b3016450e815f0c7619ec1ce89f680b3000c01a80591d1e19bc1ce8a828357002c25884a9086a148c241865720220732005c3250356002a01cc43715d9002e01c83250a96150c23b800b0b5a0c0c2dc45ad85fa00e223bc039027e04f425d84a9087207dc23b817b204d11de25d84a903ee16cc2da8a250b5910de0018b2b143611dc55143258a8600e400183190aaa1db214bc003153210ec5784039852e0efc01c422580062bc45098a63068a0c9201cc2970072000c18c84b1097210d421b90450ee217f4870403980720a5c0d5c047044900e614b84130356152c2a180390b720a5c1ab87431c3100e601c82970b6616d480c8141071307e42d6403983560a5c08e85b300060c642a584b1097210d421b8543208a10443b8803907120bc428845ad80062bcc5978a1f08ee2a9a252caf3148a09b4553443d800600d4515843d21aa376c51b41ab852e0efc14b84a50b5e000c18c8b07144616cc01a8435087210dc13a90450ee216b40bd8179003a06ac0ed82131566027401680cf04b2435421e8a371486410451f45ad852e12942d9902683bb07740f08a0c894b12942a585430b7212a425d85ad03ee28940fa45ad852e12942a585430b72406425484bb03e6155e7c88224894b16b414b4487800600d45438acb202610f60808107147107d625d84a903ea000c18c870c858f2a34522807314dd0a5e50b8137055212942a1854b0b760a5c2438351058e28b42ab42b380060c64515903d141610f415981e30342405c42045579452000c1a08557150629743d48a808aaf40f40a482f915ed00fe01f8f5515650b1e14b84bb0aae0b1c15485430a9616ec38982f9108e29ec531814915c51c4e50b814118a90a5e25d8557058e0aa44fd84a5095210e45118297080e28b40fb8a2910f227e4413843d8682000c01a903d141601fc0f180970c36184438e81250e250a5e1548a230682285c4fd84a500060c6425d84a9087205040fb887913f21684390878f1ce60a5c1338f02848b29cc21e824504c927fe0fc89ff000528b60a08a1694172a842128a9e83bf000c5098a9903be2bc205cca2b14ee02e4505409b800640a404d8a6694532be45054a2588723e52511ca2b1506030453b45a1800600d43028e8f1d0e2a0c52e85a114152876539819714e9285655381971571283e53d810915d527e64fc8e31033e2a5207fcb0501fd27ee4fd8b01150900fe022803f14510d06001834106862c5a501d033161527fe5398a7b141611dc54549fb8216042453c49f99c622af207fca8501fe29224fbcab5032e2a7a3a6c88b08291c36573870d04c916ae25884a90e99) (ReplayFast.packedGroup 6 0x431c1ad84c10cbe081c12987031c66181c1f48e251de61f4a129ce5d0bc215dc3dd42078f4e1e6c3c5879708da15d42738e5d0aca133c1d087031a8221745618e3304a60ad47f88f6d0eb1074e0e989dd008e01241038407091612342f685fd08821f8421087c50f460e3c3d8815900b512364ee8407091a180a248c6070029123632f8422880f081c0e985ff0c0220c43d187e11c4a3a0c7af85dd05a613ac203874a891707342fe882907b21dd41f1cef70fb5081e0e989dd040e163c301855f08420f8c85586fb0c12122c3c887d11d4a1ed2245c58309161e6c484846c89170e3c3eb90b70f750f8e3cf87db1d4a1efa103c207080e0f8c02e804d097e3cda1f1c3c307c5101e025804721350f8e02380490d860c0424843c380360064096420785f2163c026804700c2018c1e184ad09e2122429041d393ba123410384a707c620e42b782dd008e074c41c874f05b601740268047218e12fc1ad82c5080e1f921f1c5ff040f1ff42c7805f00ba012c023806100c6208430185830bda122c40d84f908ca2f2c69f8dad040e0f8a253c77f0bfe20e41e185c310361d3c72e87031bda071416b87e504aa1b7a246c4a7105a17f424644f9871e1e9a246c8211072197c3e4848d2145129e026882d0bf6204c41c881b1cba12363818e3307d3197c3e487a71cce1f921f1c5c30e9d0f6e71d84228787013402584ed0ced0eee21e86fa876f117427c439d92fa399a147c6a50e0e1fbc20b41d1851e074205ec107017a0eda02dc80b00b617d21afc89519cd0ce63348e6485070e9c37641f79cd6174a0f1c0651f9d02c65dd80b1173204f45b6826d03ed02c60fb80b1178e09b41e38b6c8163012c5d18197006601245c180fb009a2f245d2833905062cdc05881e30c0a09b47438b6d205604dc5c6428384da2db409a8159009210120fbc01d174106760cd876082cf0f240a1405180a2332c09e8c0700a2332c0b381f718b232540a9819d1ab507de028835e83a30a1c13941af82121c2a0b3c167027a301c0cec1590d560a0c6a34167827a04cc6038d57060e09fc64a8d5b02c62b446b38155174e06740da802302ce02ac2538296833b09b4687417983e2074430f41018c720a7c34b405182b201441f1810102722d62080c05118b205641f187fb1ace04dc60380d1091a07dc6b18179078601040808d69033a4352080c05102b20f8c09b8c0703ee014462c8d671ac60f0c08080d10306186431b815f084a359408e85b5035e0eec6af8fbb1ab906760ce82791a6907de6a3815900a20f8c09b83da82f30cec41e40519ace07dc6b2854303ee35940bc83ed1abe0e7464a8137180e00c41e1833d008a040474781f702f20f3c0288d64873b07dc0bc83ed1abe0fa456881491ab609ec291851f180e0f241ce451f9aca147c2a1c4251ac5147e6b281010a3e358a291c28b0e91147e05f8031162505e613e817901ea04446a383db980e0a0e1348d5682f307dc6b2810101b232540a38149174e356c1e183791ac6357c1a3804504f6351c06a8c07019e009c309819502f21ac20fbc1f70506359c6ad8d47209a183464a80cf01aa0a2c0a38c071a6a1d245d3804307860de46b18d5f06761ada1e1c0bf1ac50a0e0fb827b1ab507de0a48c95209a359a080cad10212041c07d81011aca351c62c8c0704fa0a0c13b83c307b607da1f9c0f10b1a10341f9451d884a35f227cc40b0edd130e07589e4897727641fe81cc89730484202437186e209d2258c46508be248a254c6bd1d861d0a252ce9d06e9126624c82d1059a211224cc90f059621c20f2c4d70872191c0f2448789f63d3a0c7c685009a063a236c94908da252c23b88e7089e21547b48d55115d11de16c82b7859a1ca415b86f10e0637c2236c9492102251423688e7059a0a043788e491bea128c49e446d929242044a284c905ca161c2b38789089e3dc412b88551ed204a409586e71e5622bc83990930df213941168fd3031d11361d381f682db15c40b6443d8d4e1824348900b0852051472b443b85fe0bf4396443989ae174a0e7c58b20a5013e09284c90386013a0e5c1cf039508a61ce8228886f157c7f34435903e32c21dac3b50c45103e2a38292880f048434a432d8e820cb401643cb88ba119478643b989ca07147a385390b910ed676287fe8003000483c43b380022722164c00105910e760009062872700042cc4389800216721c1c00112810dfe00087b686eb0004833408d800202321a8c0010b490d0600085c0863700043c042ef80021d92163c0010de50ace0008568852f00042614275800242ca139c0010769023e000808e84df00042d4425980020ee210dc00104350916000827281bf000406f422580020eca109c0011bc107e6000844c83ef00042ad41f5800224c20efc1c51d61077612b8de31c2e0dfa0dbc5292155068e00084f1095e13040d141ab895e12dc28e41a386ea0e0a0c4c67f061905ee3e78bf282db10cc232816c822b3ed418640ff800209ba06ec3310cb902e62b785948137026c4ac8c8b02aa2e5a04dc95919c901660bf89a6809f0b34305403f8a9a037201cc4f90311004e7128e831ca5002e83f84990f25001624887308007185418d4001901a000409e814118aa00fc0008013077e2c8c4238aec800300e4000800500060c0c02740038072000400580030632))) (q (ReplayFast.packedGroup 6 0x4ec60d80b31aae24fc1358d22816703046cc40af9b3a00d40598b5f027602bc6518c1b01a601cc6b9810b017a3654022833d0c2606940d08d57127e348a05ec0af1946034c01a80c900e635cc085810f06f20ebc5d28613032a06a439d8da2816701cc6b98d9d021600d408780b31b2a0fb41d7805504fa033c60d839f026a184a059c0731ae63674085833d005e01140598e590c5202bc65180351f4204f460d40b380e604d2057c133006901ce01a82f31b2201cc5dd80af02aa328a057c073177600d4528904d025e04c41f6827f1b3a306c6ca8d3b020a0cf45af80af12c60bf4152820100a202cc0ed817c80e701cc13d82e080e700d40998ca3018a2bd41598547021e0f7c1f68d9d1b2a0bf4179804500a23644161813d027e306c4b18b5f020a01fc8358d9900e603f46d18525093a14240fe83e680e70dec6c94035806a3aa466f838d209a328c05e8e1506f2306c3068d95004e008402282591ae605241358d911a460a2c222900d0e92368c19f8072817b41341d98ca2806b00d466f83a9017a36541bc83b11b3a0ebc66f8035071a2e9413e8100876302f46ca904d1946337c0a38379177502f666f8045076241346518e15183600c41e18d73028e05243068bbb1b22009c010844500a202f419f8deb201a368a1e1c3b104b34134651825919bd0ece5dd814719bd0ec601a827d1b3a0cf466f8045006a0e3408083a98572328c12cc14904f63642080cc1b0202367209acd73034204d2080ccdf006204247478d7319be0424080815e826b0ea46914035806a306c1ef8d9d07da365419e8cdf02120f3c09a84030c4e1a4c0068634826b0f7c754403587de337c1c68af5006a0ec41e482b2806b2bd401a802f1b262d7c12c8135194605241438d90876335cc1ef8d9d07da365419e804519be04241e783b11d5238221d8c19b034234ec6e48d22875f0d1c6cc43a99ae6066c0d48d3b217e368a1cfc045174a0de46ca4399817636621c6c0bf1b310dfe0998ca28403010c17e82f300a214341008d9086d73a1c360406183660182040c08108890d6e806802b1fb10d4603386d70ee506de37c8707036e394a155cb41166e052c5a840b19f06075405841cb83b204ac16241b9a13e0b642cf403d837200f46fd89368373163c0dc803d839600f486688fa807b37e42ff81cb09aa0aac1c790cd05ce37ec480855f1e161f5c37c86f70de20c34340868b1c9223e41ae8e8306de106c04a8121007a02c2155c1cb219a23fa0e5c2ab1bf60f3c2b381ca855737e42ff8ea5120e242c093c3fd024e3c2a0e5c9011d3224320dcc90f126e246c866890300d242044994127a1761bea08cc89f024e227408c88a107fa15cc45588a307763bca093c12711550626210877a824f049c45384c90232157c1d385d10df21bdc37886bf0d16373485288ad084206241fb83b08313161421083f70311049e09390ad1159049e45181190ade157c44f8eeb073e0f3c77986f90dee1bc4157868b1b9a397418690311c7611746e485930d363b2c1fc83191076277c27984db049203cc0e581f2823322a408c88a71156049c45688a1002a1be4378869d1b9a428c72e903108ba3f5c44d41199152046445588a30aca049c456856b1fc20c34683889a82330b4c15485810c0204642b58e9f094a3f8415581b8824f17c444e889b113e228c09388aa84a71c04129432d85b224aa188c42307da431a024c049199d0bbe2ba84b485933cec29d82d91e290b0616083c11e2e043c1b982a905ba113c0b18f69060e094443042c19e2e0f0415482dd04ae0b0c528840b02de16fa15ac11306a1094e2758660816333dc755832f0161000e00184a88397000c0e5424180060cb2050c003014108ce00183b2840f000c12041d3800624620d1c0030591067600188ce832f000c1bf416b800605aa0b7c0030ead04b600182ee81fb000c72d40b580061202058c0030ea1029600186d880f3000c1d7406380061d1a030c0030e89017e001874280bb000c1d4404d800633ca016c0030059012e0018078809314746bc40479b6210946d5401f89c619aa00ec4c71251006e6f985dc803303f40ce40038006006400d89dd07b21dd441483e31041006e0e980470092006c0e980470162012c0248133027a04fc35d846305e60bdc05a87490d320144242801d071a0e543c8401d808e02c402480a5168205445a1401b8e5a101416e83c28033074c79f400383a60174001801d003e006c00c812d008e012435d401f89de17dc2e6804d03460b0200ec04d008e431c2608f37008e01348638233003a1e1416d8738803b011c02690c70466017a001c05d03a636bc280801f00c600746948003063a3692001c04b1a7a065c0268da70676011c05880b5009231dc1888061184205bc001839882df0dac0a08b6280c30cec05a881c80bf0b6416a875480bb01740e9804d008e13c4863816f06b6017c03082e5008e012441887af0fda157c17b8eaf0de2392425c841a80c3017402f82e50f5e1fb4408865f0aca3a643e6405f85ca20e202ec1d3008e013402e84f1218e05bc1ad805f105a15bc3f282d3008e012417b84b90d29017e1698047009a13c40b7805f1ede157c381860700c23cac124871680c31c0c3038f0a80bf1f843d18e251cba17842b683d680bb013440982d300be0174023806100c6) (q (ReplayFast.packedGroup 6 0x19043228fc50c921be40bf86b31b960b541284205840a14041288d490126248a128c093126d0816280806b05aa342c332869d08fa1dca0c7c2511336263c74d818f120208143e18064840b218c102899d04a2063c480899b0536073426482810bbe1bc445d8dcd211e39744c8429b831e2404102899d133609444c784cf0bbe22ec1718e0084a3063c48082cd133508160c789011336260479f85ff039a080626482cd1f9e06b63788e491bea128a0c7c18f133a064e2c3892d0125063e4cd844f1ed2218c6aa88ba821f38cc30383d481273da417582571df2121c7078e451c2e223c7838129021e0bfc29e82510126081402a81ad1dae064a087c10f090e3cdc722812901260a940c7410f9c8a04a4175810f054e1bfa087ce4502520bac087418f8b0e095c1758f0712f20a6c0ec818f0059043e182810f0dfd063e825818f05920802195c32b11ee0da447988f506fa157c2b7836711e20dec42084d71b96355429386f70232139c34582e3048602c4186437d91ea0b44420837b86f60cac47b836711e20b4c70080c486f723d41b488f3065623dc7ab84cf11d90da61b3812d11e10d9e19588f711ea159c85582630de21f642368dcd0aea24ac1868e4701890cae47588f5041223cc842846d11d2420419588f086cb3ee405e888a86b70bec01a4355806a271c16682d11222113c43943499ab2329c6ba83eb16c102d605a874c866315ac72a42f786620fd2014cf9306ea00a425e884a847f0d5c08e804a8437055c0aa8c32837732840aa8bb8822331946c48157176502ae66a84251b11022e3de809b101e022c079811105ee40ba045c7770f7a026c40783490286043413e8111060a031c11f80ab0116050c13e810d04720efc678821b064e14640dd854f0c0508fe121823f0a6a180c193820a8693026c407902f1f22072411d80c3067709fc18242f79e4a3e42088c11104ee08e60b382f70269015e060867b0ca20e6c02b82388657157c2b983fd077642aa18ac1bf1ba10c2622a88f6860f0c5401642c582260b12181c1c10c8a0d9c0f3411588ba118408a42f78b1a1132164c3550c410b162c08374819b0b1431f84b701990afe16c8125057d0b0e279802c857b15cc159c56304aa115a14ac94f1a0500ee2ea85d70a5a14bc24a803b057909b66b785ed1ad509ae01e8118845f39241d08fe5093e183a10cc4e5045d053e0a7821884b3045c0314007800e3e8a11bc2e301e5002e29b8539001507a632282af0862070c1658de71d963a840f4850306d242f2111cdcd0659087e22e84b1022908665d68b6b04d62e7210ac56b071216041c985bc840713646ea4201898207640eb816a816b02d429241fb8dee1c1477340c38442030c11141a1860200d20ccc40d0812017a023c04719c90656301803482fb1bec0b8c57307fa10f20b7c1c3059e04942ec84a3057a1a9c29786fb0e3d05260928f730bb21bc472484a28277199c3818ded091e1a9c164413584fa3d8c0a1412f859a00d2096c60105521604001830f02de3ab2082c5cb02e1040e178843a811b0df404641018ac21bba07cc3a707e503ce18380bd06110236063808c81b715ac09640d38822104c02540d18846203a066c4c10709000e15486010b02000a05ec3031e7e04cc17b82fd060602f43e5813d0522154c01a80cd0d76085482380ab09ee0d941c18133101209a41368d1881933c1c7b489ec817b0344181803501920bf417b8ceb01b6106416c823f048620ac069802701aa19c405e80f30845034e0878fed019a08ac74f80d30e7633dc24140d39f6a0c340428e5d09621122068c2490476034c181803501920bf417b822b01b603e41f380d1023224ec27280150df21a7486288f681a70c0c01a80c905fa0bdc423823b0492034c07cc0c501b735dc09e82691841034e46989e113b601ac48e40d185aa0b3447240c9821e033417e82f71e0e39147b48dd304ae294476a8293035a2184845832b0325031616c82db023102f66148d8304d634b205dc547149502ce2a285510ab215341d38341052902be10183d080e714fc207406189ca138446c4035816600d463680311b3a0f4c6ca8da100c2337c01a8c6d06f22eec0a8837e80c305640188d9d006a31b41e98d95015e3682018cda1017604cc05d80611b3200d463680731836034407c803119be12ac0a6862d1b2201441bc80e71b2a18a433e8199034a34ec13c8d72817700d46368ca30176051466f40bb994601846cc803518da01cc60d80d101f201040a881531776364481782f705e62d7c1bc80511ae602ec6ca81a5104501866cc803518da01cc60d80d101f2010405e80c5194605440a98bbb1b220bdc179821f00a21d24060861301ce0cdc0308628818b04cc05ecd99006a12ac01a8c6d00e6306c66f80bf03fa034407c804101ce18a430c814d0ca218dc6c8815f0432087c0288d3b033243541ca823680c300d46368073183603e401880411ae637ac03080510182069472c83e10692364c1ad8da2816700d463680731836034407c80e70c4a18bc78d4073827a01ca057c379095501ce01a8c6d19be04dc0a28ca2808b3da476240359b422bd401a810f209201cc6b980af1c2a183460d8029019e036c08181fb1b2a01146cc833b026a02cc09f8b5e816702ec30940af815e02cc1cc8b5e816700d40398d73015e) (ReplayFast.packedGroup 6 0x1045f282dd013a06cc2d140418012051c04480bd05f200d400c8041026e32c2020c007050e035408680b280332a3c0a38a7104d204dc523400985f228c4044800705162e8c01a801903a2002200cc0bd1732201c0cd810704d22db40a08b37005e2f3c5cc8ba5179a01dc1a38e8e801b3ea40138670801309a45b64007813a06cc04482f9006a02f43d680e103b608ec12381ed03de07ac0478041076a00340a58019011a001c30b84050556128401781a9001205943c38285051a09a43e080d700fa2f2419f865b0b2209cc5e7407d88a602441834009835200bc02087ad0eba09a43e08009179201f45e7834b111901f608b80f6801300bc49781850c36002200cca310ca62052003c08f001a052c17c80bd01c2091c11d83b5013a07bc0f681db01121eb401a808d0c2e0aac6e4875d04d21f04084811b179e2f240cd802f00820cf41e980190c22001a006c2f9017a0384123823b076a023c04e81ef03da076c04487ad006a2a3c5a8808d005e185c5cc807d012e186c336863304d22fdc07d8d05021233fc09880ef001a046c67a833d0c7a0c8c0cd84430f0e3302098ca8f1d9a046e1bb837082130d5c12c40fb80821bf467e408f85f202f4624809d01c207b45a080b7005e296c0f782470476076c04487ad006a0ed40468ba5170601f404b861b1d0e196431b815f011e0594629819b0211023e17c8035011202f404e80e103de296c123823b076a0234202811b011e03ec016836304e9046e06b826917c503ee05e82f901121eb4624809d01c207b45a080b703b607bc52d824704760ed40468b8300fa025c743863702be186c32c8ba5005e03ec01a408f817a0be404487ad1892027407081ed168202dc0ed81ef14b6091c11d83b5011a2e0c03e80971d0e18dc0af861b0cb210145d2802f006a008c04780fb81f60426308833700c60a8c13483ff17c6045c63e40fb8352066c641821718a50386713809d81120be401a80bd013a099c65e409d8112027417c82670069027617c809d05f200d405e8aa901120a1c0708ba10ca60204066c0cd028503860a38c8f04d204dc60040cd821a08e204ecc51029605145d08653191d022617882f901122d6c05e8cd301022ebc0a38c9905f20bc4044813916b5022617882f9017a0254044809d1b06033405e82f905e2124a066d04d02860a1c570810d01aa360c059c3c901bd02766308cd320be05143298c9881130be41788035017a334c05b809d02be18dc743808903b60b74423409d95c204242f4847103a235fa044d029012e326403e8653175d01de0708b9880df117c4e6405780ae022c3bb80891c42031c03780711e0e0c141858de503ba385c15484af025200b419784890a42180a02bc08b1d8a01b4038902f0c5a1b7403b809d016631cc6ac8b6119ca36ac07d81e1060a0c2c15490e50eee033430184150a02011c0af80570c75033612d80270b1a1dec4bc40b3813a1ddc316902f060a08340f890e5004e06d204ecc691b1a053466e4077a1ce022a022c5010c0500e604480d91e0e09047b1806d008900c642485d08053058c08d80b300963ee42b58077026204f405e8031013a04cc09f80f30a22166c2d7818b034603341f38039005222020d1c3491b19062e36286c704d21b6a0b4c253116900a616284b30f5600a2059c077026200c420880b30c0603ca059c34f06ae01dc05e842310d101de059841100ee17fc1b240b3826200c47dc85fd01e501de0998131006202cc1de813f027a04c41a98ed9069e01dc2e680bd0062161c1a085cd0b0e220c1488a1902f23bfc27e8169043a137414b413185ca0bec09e80310846257a069c865059a210a05ac9030596219204ec601016900c6179811b03460c0405e8525037a04f40288031013a034c1138fb904ba03dc19b81311b5e36e42378c211b4e03040d3881d18ee09fc22c90211bfd04c605e8525026205ae21185ea82630f9c0998e4281a70ab4069409d85e60c047a04031860237e408d80bd060206f409e81a305e600c415482271f72097407b83531ed2027409882e11b6d04c6292823305c217aa04ec0bd02f20724098809d0186372413f818b0532004450c816a846720ac67540d382c6034a106c0c519d506f60b18409033902960528de4834706f40b1823e82573c1c0d1812b046508161d18f890381079e0c68eab1f06064412d81d508b503865e784251799028e05180e083cb211c01a41d782fa3dca080ce9b1d8204020e7c8031d5d07060ba86730caa3b2c6f386b504e206a41a286b682e70ce436f40ad8a02024a051c2d1059624da033c067041a140405182051411028e6aa81c1045a140416d80a3031e13342bb87630bca05fc22e81cf08f9028e27280ad014606e449b40a385b607041168f371c8a12dc26081d903ae04a40168f510e0e193410780a31e4102b616d82d10b8e0704272822d099a372c2b38d490df235040f286450c9a1a74298857502e6079c10787730a1e0c0c056420d80ce1404471820585a20652033c50100ce238c168878d0de239246fa80930232128c46440678a02019c16582d104a1019e102806702e605d42208501041a1dcc3678ded0c0e372c36a8250841b110c0e084e5045a133422e8fc502fe27c43c686f90c8a193434e81e7041a143c86280ad815a0dac23a4067840a14041a8806708ba)))) (q (q (ReplayFast.packedGroup 6 0x1b2c01f83b911c5040e4b989c3015a24dc22080c389c210cc09284cb06ba0e3c6ef86a50d021a742e490bd06de431428581c5038e11a47ef40b7818602dc02540e785fa040a041c08301cd014e4d48053015a0b34483413b928e17cc45241318fee0f745c78c3a825b316c64b81511751027e2f680348087027c0f9403f85ca41ac3bb84fb0b0e173467b90cb03220de419782ff057600fc149804303aa0012083c56b076d02c617180b081ff16040bf86c90896117413f891501fd00960e48024804305dc7fa81068007000c010411f8a020c2208dc5010591045e2808194821b04b40104109a15a0082083ce4f0041040e4b3802082030ca401040fd8a0206c207dcf8f004103e673c802081ef1dac01040f58a0221ea077c88b00410396784802081c3140429e40df8a0225b206ec23d00410356840802081a33ccc01040cd9c020082065c6310041014e029802081931b4c01040c58d0e0082061c47b004102de23c802081671804010409d89e20082049c4ed0041024626d8020811f1404241408d8a021372044c5210041021e2928020810305d446a407d91a2230445c8ea51165002e298800a80ef132c10c405f875a0bda026c35d09d6178c3818e33082e14dc29982028087151c114404181ba03d2013c5cb02d9008602680270042036c0ca40278126008602680270086008402f89350de204947248ddf004e25c2010c041008604940268021007706b401d404d80420b3402680930083009c1728497122e073403b906b008101de021802102fa3bcc490404d804e24d40108027089e0b444494027808600840138e4501b604840e685670ade3c8a013c04d0086008401380c51ebe0caa013c027009a010c2ed8021211e0cac42b88d6804f010c010804d0ace3adc2ed884d004e355408787a10e06278a02fc0211d3627ba023c2cd03ad010e02183a70042011c02f890b03ea084c22781cd135e157443682d108721be41578ecb212a3dea02fc9c1009b11dc0104047a10a010e0108047089e21b4168804d13823dfc021404d8126011e023897f0042242c16680430de237d402686d5118d01364d280210ace073416680430dee1a2c3b3845d07fa3ed44db8101135d012616c8678808f008410489c101b611dc485404380423a6c4d740419332024c47f4037861e001c0794027859a2092010c021006e0b945034021804e24cc010804105b2010a020c0210082010e8358a06808326fc013813b126500de0138933137e00be16c813a804f008484b8a07137e009c24786a71c8a04846ef896e804f0b6c7b488de804326fc01088df004e281c27589971cda1c0c7198e6712dd009e01088df132e0b9424b81cd0ae626fc04982b31265009606181788043265c0108a07137e0afc7b489328043265c6fd81cd097615cc2b180931266172c12a89bf045e1b8c2c9845d1f6a11f200cc90f1196126439140118ade15dc0c740038022000c0cc80270041004605e80030332006400380110492090c01282ff1c8a00d4423820d06bd009600380f30a36145405e88e100420064001801103320924121824f004a0f1c4e84025874e050c81780cb0636021c38d854906220d341f840218032000c0cc83a7049209341278007017a017c0108037021a03cc47085150286032c012831d0e35008602f824d049e00840268019000e090c05e88850285008600180bd09850066001895d0486093c00c802107da13c42568643097e3cdc0cb4021800606644ae8021004f0c9c1414021800602f402f80eb0206279200cc00312ba438c07c805e802317fc2f74003800e000c8408249048602f40088019004218b421187f5041a251a010c0bd000e4204211808a8033044c0104011849a001c00c80c909fe3912001d0810492001c008805f01d6009c78386710006093c0038423005e1104020819d01e501061218007017a015c17f851b008236c46da85911ae901060a78cb8805f02f401782ff009211441348710805f090c00380bd00ae093412780f3006e040a013c01100be03ac2118243000e02f402b8249054e03cc470811f0a2a009c017820d08a100be423809b15de065a013c047108e3632008c075017a0924008802181ea039409a401180220bfc1248243049a001c05e842300ae1fd401080c9108d008602482690e2204dc40740118022108c1218007017a206406840118042001c0798075049e004412480bd004e03f42898517079a150418d8134804f001c07982770356378c2118249017a11fc0f24021826e09f400380bd01a10066126824f05fe08fc0d58f36801b377c805846c80131fd43b4826902f5001e0048007088a0204329809d051606cc04482f9006a02f4143800d00322a3c55d8a211652041c021819b04d200bc05b8a47164209f421283470649006605e80070012194c04082870199003601080c702261c3c30687a504710026003808905f200d405e8009003201040e8800d01b241347d48380801b001c04e80770ce20034013860d070101de04e80bd03da050a020c089017a0be40208035001200646818007050e022405e809d05f200d403b826917ee043406a80df127e059a03bc00705ba022405e809d05160be4660819b19fe2e94178813900ee185c09b8d051d762fdc1a5868880830be401a808904d2010203bc82f20190106004814705f2) (q (ReplayFast.packedGroup 6 0x1fc21584e500ee025c0e7861b08e606ba05ac0ad11f2049c01340a5804e0b34050c8fb1d4a241a02dc0ad0412016c051408b811602d202dc0ad00d20284045805b108d02860568499108e009c05680690abe3abc3788e490df21a7412f8e6503120c3202dc05b0df61824013838f216d022e16880d280b702b40138f0b00d100ae211804f09f61eac01581330012022c02d829107ca07e407e80a0805700ac011873c8117362c6338157176901f6056807d00d20b540a2405b93ce04b42c8821b1771014e21185ed0bfa013c04581310bce016c02980ad004e01f40348ea500d623ea02dc4230bda016a04dc0ad004e01a44b28f0b0de2392400688b7211a23e2045c131015a005c423805b80b602261c780268013119c21180290116022404d82f5014a111c09b8008814b0224014808b08ce13fc40b82b50089026e09d84ff0135022e01480a5022613fc09a80c301150296044802908ce029400380c7101e3b141038044814b022423380a50b660112061c2e3205d02960448467014a1b1c2d78044814b02242338045011200a42d786c505da09a409b86da811302940148089018613fc13d843481870364044811d014a00a414a80070185036615480888187119c841816a814b119c2114089805200da01dc125007501be77b89d680db071416a817280c701a449d806d00c6267c01389c71cce1a943548e7504aa030c7a38a0111ca27d484781e91131018e031802700da01a449d89c700de01140618a01066638ec2c4864b04fe0a2c079406f804e01a449d806d00c615fc2c789c706ba0f3c1c78833106e132c73280c30d4a392450086810d3a1ab479383331c760db4213842b08ba0c641a1815b02ba092c8228f6b0ad6082c32580eb01d206940cf8dc9058e09fc54b4063804e01b41c7806912760fe40318159138e10bc3578e331cc9018e037840b00da01a40378117011233ac08e8045004e0e3c59083a70812018c18583bd048902260348045006d01be034806d004e0e3c1fc899f004e1a7c4e3406d93c201a61728027210a01b41c78ea30b0e119c787806909360d744878983092e040c1fe82550ac609844dc803f00dd01a6013908500da161c787838f1d46119c034890f1306125c08183fd04aa158c037803f13721384130406f91960b546d440698b0e3c3c24b810300d2240c0618e6104aa264c354803f1cea3d1c45e406d9d46246c4c589a907420d747f282e51e7e125c351810300de158c01f82551e32274a013c08900da25dc06a808912aa01b4044897705ca125c4b981930656256c052846d07fa0e8479f8027057a25ac01f88b4814b0224036908512ed0226016808906560294036820112ad0296036895700da0cac0868975059a0522044c02d0656022410080d481130cac044810900d643344584089929a0cac23680d5025e17f4027855f0ae60ff4140806b0dee22c4345803f0512164a036c02d06560b6403682b7065501e6001809d01c901b6016832b00da04344b9807905c6375c066885a80f301e43818ded005a0cac45a82d7144e077a03cc06d021a25cc2b7802d1cde0caa036c06d12e6158c2b785db008a256c016832b04aa02242368e530e0a1a2c03c80f3053a23bc81c845d1e4e25aa044c56f07fa428c38287090d1618242c98597053a03cc01b800702b20144284842c80e316dc17a85bc80db25542b58071011201b4236408983ea0cac12a8079074e138c513832d0372094c383885b116a1afc11d908f004a03fc4b5407986560b8c513816880db036c036407187f2102c236857721461c1434789551cae03b41e0806d857e0caa02fc7351942054c6354057993e319c0a98d8a8083000c044402d9c8a04cc0c9804102520b740e58f07005a095c77685cf00be015c09d405f80be108a02ac0f30006039c185404182663da416e844f00da02940e580d91e0e00b41e284f28073173c1698f6902a2113c12b8f071c8a3cdc70b81d900720b041e083730b020aa406c806d029603c403c80410b4d00e679b81d91c8a0b4c783825702a23da40c985cf0072015409d8129084600b402fc58d00be13ca02ac07105a63c1c79b81d91c8a0364016831300a901c61698f6902a2113c722806d1e0e036479b81d9058501b607082b900d9015679b803900aa18aa036c003060901561698f071e6e076472280d9005a00e42608e1703263c8421140399e6e12bc70b8e4505a605447b481930b9e09bc762830501ea01c40368089029e036401c827f00aa19dc82a414f9e6e3da42e7815105a6064c7228f0703b2130412b814f06f204a4211802d0b1a01e418b805f844a017a0a8c1331c89053e169805682973a4c182405f8b1a017c4bc40e185723d8c0708304828b241c195839d11f504f662d8c9702a609b2037c4411352262c15e88d080cf01bc4e9404fa10a040c027818f099202b42b387251d321bc4724900b024a0caa027c103099202b4486804f211a2322027c04f00ce0b9c11d813902f1019e056890d02060b342208953071e013c08184c906c20564173871904760c1413f887e809f040c056813d009e0804427404f827a040c0a280ad00ce013c0a5803f0619052e49184b11a9905166fc8066827b21bc08180ad121a0b3c3ef8567087201944d8410392e6132c4e180ad126e049408189fd09ea377c35286a91cea) (ReplayFast.packedGroup 6 0x4009808f00d60232000c5670992004c01285d10df21bc434e8e490002009c1c78e67007a007484780728003159c26485d10de237347248013005a009c7338001013201da009c0c3019e004c2b3801504c61bc46e680af00720cb447c40af818602bc49540cf8186009401381b70d3a3f5c22e8007018f15ac2058e0c81130b6c04440c3804e031c0048025018624ac383869d0176001c7eb845d0a9e16fc7e889150429031e00380bb004a030c49587070d3a009c0838fd6818700e400987b281770aa40034013804a00b4009802f09c6009c1ae86e1051e240c34e8fd708ba3c9c3dc40b5861a391c08c40af89221c0a005c52b0015022601c82d9023101864a18096808b099c85c89b2803f270c6eb8870800f01140168007003e132439286f11b9a01842718e4b0da20cb4486406189921c943788e49004e377c05a401f805a0094030815912ca007a030c02705d2034a00fc025011200b4030822b00c6138c00f850f0ade1b34111893680c3011401b802d005602ec169827901a6001c022802d01861c1c381869d1c6637b403f80af00c2142c06780c7016a1ba403440cf879624da063c02f03be232a003c045005a009409080c7000e009c26580d50e4a034c067870881ab01140038121004a1bec067c6090856056406740d380c60cb48528936819f00dc05d827b0fd1001e00380bd0af633f2063c0890049030e0228025004e0e3c6e140018002037a05fc001023d020600080808177000407a40458002011205ac00106a902be00083da815b00044ca40ab800233aa052c0010fa9028600087ea813f00043f3409b8002214a04bc00111b502560008752811f0004482408d800222fa042c0011271020e00089c480ff0004211407d8002244203dc0010f0501de00088cc80eb00044c24073800226ea034c00111c9019e000893a80bf000444c405d8002271a02dc001112d0166000883e80af0004439405380021cda027c001124d012600088d4807b00044da402b80020b8c07a4025805a009c000803d004a247402984410ade00ac02784cf0aca01240018e2501423d5c0fd8e5d1eb20b4c345809d061a079c08c405380920432027c025005a246a024c001004a00b448d891d002600f6012802d120d009601e8001004a234412a89a913c20494129402580020b8c4d489e10562107c16c88470476423c066802513a6019c02c403d809200f2009c013004d012602782e30091013e166802b099e177c20f88c080930b340158e9b0de237d484f82cd083e219c84780cd1346138c177403d80020124166802b099e10c4400898d135600f443e8053021a0aa42b5840b0ede009c74d804f08ba0d7437887f3020a0c644699045047605040bc405380020b3401584cf022e013c066908d11a5013e00082cd04aa00ac267856505a60b8c0fb88d2807b00f40154049800200ac26780491002013c0f1887c809f00044d583a1059a00ac2678431009e15cc2bc844113aa0434847802711a60d744c481050de1013e01584cf0b6101261668255005615942bb8048809705d40e184d304aa1be437b8645040a107201fc2e3019900f626781e280572734015802d12263bdc4d0402b8002273a011d09f1eb2046200bcf651c26398a007d0eb1e15003626a84368003035400680350bfa119c000800d015a173427d88dd084217b4027800f04fa005c0158023176100ae13e8cd5028e326c15c8197060a1cd43ee80ae802f237421080ad001a000423385ed0bfa013c00784fb0b9a00ac00b81211ec63f040cb8075095a0cd401f802700d201f4093809a802f00ac46e8421015a003400084670bda17f4027800f04fa050c4a88095004e01a46e786f90de21a046fa801700fa132c1fe838f06de22dc36a88f8802f00342fe88dd009e02b401580010bda1084233895100d2009c6e786f70d161be434e855f002e021401e8e39009600fc4c3839d1345012e6e786f11bea0ff41c7803b06c2384442f402b801a119c00088dd084202b42f6800f04fa008e8738143205e41d4000823b06761c62007c05310fe0de487280cf01ae07fc007802318762f646328c67017e10940414023829a2fac66c8cd719b633bc1e981830c4e04e43128629071e0e5c5a486750c3a4174190400f98c636246c58d87182602ac1a387e28003003402d809f08ce125c027800d034200d40078001026604f402b859100bd000601580010152016c1bc800f08ce125c05e808f023606340e9805d01d202ec09980e2800300ac007800d092e00d4233804f09f6068405e85cd1fe640bc47e8001027a015c011859100be0b7c046402b801e016c0068497006a179c21081a10055003e02d800d092e00d42f3842108ce013c27d81a1017a058c0b080ad0b9a3d8c1ba8fed0aba01cc0078dc9009601ec03f845d0662046c25f84ad00ee07cc2828507004e01a418d8b5d039e01f203fc7350376142403b407b8342247c04787350376087c235846500f600ec4d6404b80b610842e6800d092e00d42f3816106ea06840398fed08ce058c1bc85c5123e061c047804b078a0d6203bcbb31b1204440aa8f631939016e006835b0eed00362ed80ad00c60034104804e801b421402d80ad014a0b3426480b50e4a1be437886fb0d021a74724860902e202b42af84c903b61d7c3ad8027001a0e3c13589bd06de))) (q (ReplayFast.packedGroup 6 0x24009802d004a011c0be8ef3009d001600080070016003c0598011005a001448182d90bc21c0c0138e331cca260a002c001004a002c00780b30022004c1fe80050bc21c14345801508ba158c2c9401580020054005800f0166004400285e10e0638cc04e8007005a000c0138e650196007a00ac00b000a001c016801d004d00160038025002600b446282d90ac60014382868b0ece0454492400580020b640168007118a0b4c04e80031cba005418682210cee040405380a9065e067400240078002002c00780b30022004c01680030ace001c75b80190bc2397416c8089061a423c0588499002d006600c8012800f000400780b30016004400980070112178400cc7030c0e3c2c01340078002003c059856700160044009802d00060b8c00380170162033442489690a4e1bc42738874800f00b400580070115005e000800b001e02cc00886e50dc6181c6e68ee50bad0056000800b001e02cc008802d1cba177418684eb03220462009c001001e02cc0168015126e002c0c78013057e00aa00ac0010026003c05985670016063c75b802d121a11dc009c02d0031002e00b800b002611dc013801509a226ca00ac001002e004c23b800b004215bc16c85e10e0e00b400f80071196027484e80910ac61c1434582af0082117405c8267087e26ca009c00b0042005c016890f004621140038027011227ca005c001001e005c017800b005a02940598003002a0244014801b061a423c0448119002613ac381802706ba38ec4928dc909a20c540f9401b800200b400b8025005e00a43bc877d002a024401085630ade0f3c72e87070e0a1c0c35f868b1c66001c01380890232398c1d2809d00360e441c5804108ba02e47ed82a1053e37f200dc001004a39743818e331bbe1c1c326868109ce076c2b78f75003605740ad814707fe00c40df849521ae03da018c00109ce084410781811bb500a600b802d005201bc71280268053005c00a908f0051005600080210ac6005c017856f005a000c00a81fb0d1600c47a8866700de0464169809303cd00c638186070061008e01080170ade00b41688d55006a0eaa00ac017005e00b44288015011204640268026802b005c017802d10a2008c15780211c8e0052011c0010042158c0078017005e15bc01680b3000619943758707002639743ce802305a60c3426f81e6803f000400780b3003e243a01ac4e70169005e000802d002e01f400482cd01420264789807705c600f4066806500ad005e0138009005a00dc0558f130df20abc37b8035013601ec010897b0246013c01280170a76157c7658715038216441c889bc806f000401a802d001200840018091000e046401384d5009e00dc0308e3b0666372402180c8806f00042af8eaf0df21354048800309d211840df8fcb21bd00d60048033859a00ea015c0010032003c059802a8043000400780b3005a0064010802b938611dc4864021800200b400780b300320084017893680430004016800f0166006401080a3000e00a60448f5f004d00860168021021e02243818e4700dd0066000800f016600240418085003200ea010c667021e1c0a00ec90f1186240a00cc2cd05a20214227805a801f000400e80030032009404e8027004205640b08163005a0144014802b001e03041c5808708ba02dc13290df0fe200cc0cf86f10df637343048429006a016c02984011bb500d60378e5d10d5003e007842b109e016c35786ad05b2181c6e68eaf0a521782015c00101a100a600c82d10069008600080190006009c26a8025013a007418582d300420344754802d01463d5c0554021800200dc001830b003a03bc08e8415010e0e1c13c8e3a803b000400180871e6a102c01485b5006d0066000810d003a008400c80268043000400e8009005a243c06e801e803300044e18563001215bc04488cb1ede1c1c38282af0d160274016890f00321c8c07d845d008a165200ec01d004a009c01080010012123c3538e65005a0464026807910a100860008009091e1a9c6ef8e65063e14cc2968683000607f4016877d0ef224dc0288035002608d4382868b00420a7411b40218002000c02881fd0172165c22e8401018a1274262836e803b0004001800905a600e404480f300aa0a9406e80f900a2008441a8f910d41005618690951249004e0048e5d0bc23d447b789fd0aee1e62004c05d004e00040168067024a0954732806d0d5201a473a82e3019a019c02f80ab1df9001e01f80018002004c01680628003000400384e50ace009401886f90d3a0024132822d218a009a004c02d000e352400e40078026000400a8059010201242b38095000e15ac01890df00ca117422f8119012e04ac2be80711e4e002200ec0150002004c02c806b01350056012802d0002004c055801d0012005403f8450803b00b400080130156009400a84c9000e02ec3e3845d005608ac01385d71c56092a00ac015005a000400980ab0342001c2b587c708160e9c22e876d06321fcc132804f02de00f200ac02d0002004c0558025034202f40ac84c9005201fc6a98d6f1b36005405f8360802b069408580250002004c003858f007601d402b80a1013e0fec118865a80030004171823b005604fc0bc400180021174012802d0992159c00a811909ca073c0134015802601ac166803b00ed000600380c7005a) (q (ReplayFast.packedGroup 1 0x1400480ad002600b4001802500160ff42b98007014201f416680271e16003422e80cb00ae012c01e400b800a0024016800b011e00cc03a4007800a) (ReplayFast.packedGroup 0 0x404e800f0166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23413 : (runProg 6 (evenMask 217) (s23413,get4 s23413 0) p23413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h47 h64 h78 h91 h94 h96 h103 h104 h106 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23413 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4671 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1134,(R Z5868 u126 126),Z1134,Z1134⟩,⟨Z2261,(R Z7094 u64 64),Z2261,Z2261⟩,(R u96 Z3308 96)⟩,⟨⟨(R u65 Z202 65),(R Z5179 u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1376 91),Z6322,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2710,(R (R Z7291 u47 47) u64 64),Z2710,Z2710⟩,Z3675⟩,⟨⟨(R u4 Z557 4),Z5556,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1651 96),(R Z6606 u104 104),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2859,(R Z7486 u47 47),Z2859,Z2859⟩,Z3881⟩,⟨⟨Z924,(R Z5793 u109 109),Z924,Z924⟩,⟨(R (R u103 Z2025 103) u104 104),Z6915,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7730 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4716 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1176,(R Z6028 u64 64),Z1176,Z1176⟩,⟨(R u103 Z2444 103),(R Z7144 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3380⟩,⟨⟨(R Z277 u102 102),(R Z5228 u112 112),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u26 Z1410 26),Z6382,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u53 Z2732 53),(R Z7360 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3735⟩,⟨⟨Z599,(R Z5573 u114 114),Z599,Z599⟩,⟨(R Z1787 u39 39),(R (R Z6672 u64 64) u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2908 u104 104),(R Z7529 u94 94),(R Z2908 u104 104),(R Z2908 u104 104)⟩,(R Z4163 u112 112)⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5817 u109 109) u112 112) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 Z2095 57),(R Z6958 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3088,(R (R (R Z7767 u47 47) u64 64) u94 94),Z3088,Z3088⟩,(R Z4502 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5103 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1216 96),Z6150,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2585,(R Z7196 u104 104),Z2585,Z2585⟩,Z3527⟩,⟨⟨(R u4 Z353 4),(R (R Z5285 u109 109) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1495 u94 94),(R Z6454 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u117 Z2751 117),(R Z7422 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3794⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z5674 u102 102) u114 114),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u4 Z1831 4),(R Z6763 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2931 121),(R Z7633 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4226 u112 112)⟩,⟨⟨(R u53 Z1027 53),(R Z5834 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2176 106),(R Z7006 u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3104,(R Z7821 u104 104),Z3104,Z3104⟩,Z4610⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5159 u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u26 Z1293 26),Z6250,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2668,(R Z7247 u64 64),Z2668,Z2668⟩,Z3591⟩,⟨⟨(R u65 Z431 65),Z5309,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1583 96),(R Z6532 u64 64),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u53 Z2807 53),(R Z7455 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3854⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5694 u102 102) u114 114),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u53 Z1891 53),(R Z6853 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2948 57),(R (R Z7675 u47 47) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4390 u109 109)⟩,⟨⟨Z1090,(R (R Z5852 u112 112) u126 126),Z1090,Z1090⟩,⟨Z2223,(R Z7050 u47 47),Z2223,Z2223⟩,(R (R Z3234 u47 47) u64 64),(R Z4640 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4682 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1149,(R Z5872 u126 126),Z1149,Z1149⟩,⟨(R u106 Z2270 106),(R Z7118 u94 94),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3337⟩,⟨⟨(R u65 Z212 65),Z5183,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1381 91),(R Z6340 u47 47),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2716 u114 114),Z7302,(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3692⟩,⟨⟨(R u4 Z564 4),(R Z5561 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6626 u64 64),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2878,Z7501,Z2878,Z2878⟩,Z3885⟩,⟨⟨Z950,(R Z5799 u112 112),Z950,Z950⟩,⟨(R u103 Z2029 103),Z6927,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z3039 121),(R (R Z7735 u94 94) u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4480 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4720,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,Z6074,Z1181,Z1181⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7171 u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3417⟩,⟨⟨(R u103 Z323 103),Z5232,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z6400 u64 64),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u117 Z2738 117),(R Z7369 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3741⟩,⟨⟨(R u78 Z631 78),Z5577,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u103 Z1797 103),(R Z6688 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u57 Z2914 57),(R Z7538 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4174⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6982 u94 94),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3092,(R Z7782 u104 104),Z3092,Z3092⟩,(R Z4509 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5109 u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1223 96),Z6174,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2635,(R Z7201 u64 64),Z2635,Z2635⟩,Z3536⟩,⟨⟨(R u68 Z371 68),(R Z5289 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1499,Z6474,Z1499,Z1499⟩,⟨(R u53 Z2755 53),Z7432,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3806⟩,⟨⟨(R u15 Z708 15),(R (R Z5678 u102 102) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1837 4),(R Z6783 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2935 121),(R Z7643 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4242⟩,⟨⟨(R u117 Z1053 117),(R (R Z5838 u112 112) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z7021 u64 64),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5166 u109 109) u114 114),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u26 Z1300 26),Z6274,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2673,(R (R Z7254 u47 47) u94 94),Z2673,Z2673⟩,Z3596⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z5524 u102 102) u109 109),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1590 91),(R (R Z6546 u94 94) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2819 53),Z7461,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3861⟩,⟨⟨(R u65 Z845 65),(R Z5699 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z6892,Z1931,Z1931⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z7687 u64 64),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩,(R Z4400 u114 114)⟩,⟨⟨Z1101,(R Z5856 u114 114),Z1101,Z1101⟩,⟨Z2228,Z7071,Z2228,Z2228⟩,Z3244,(R Z4646 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4692 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1155,Z5986,Z1155,Z1155⟩,⟨(R u106 Z2282 106),(R Z7127 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3353⟩,⟨⟨(R u65 Z219 65),(R Z5188 u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1388 91),Z6350,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u53 Z2722 53),(R Z7333 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3722⟩,⟨⟨(R u68 Z580 68),(R Z5565 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),Z6646,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2885 u64 64),(R Z7512 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4134⟩,⟨⟨(R u91 Z961 91),Z5808,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2045,Z6937,Z2045,Z2045⟩,⟨Z3072,(R (R Z7740 u64 64) u94 94),Z3072,Z3072⟩,(R (R Z4488 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4728,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1198,(R Z6100 u64 64),Z1198,Z1198⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7185 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩,⟨⟨(R u4 Z339 4),(R (R Z5250 u102 102) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1447,Z6414,Z1447,Z1447⟩,⟨(R u117 Z2742 117),(R (R Z7396 u47 47) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3762⟩,⟨⟨(R u78 Z680 78),Z5581,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1805,Z6716,Z1805,Z1805⟩,⟨(R u57 Z2920 57),(R Z7568 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4182 u126 126)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5825 u109 109) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z6992 u94 94),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3096,(R Z7788 u47 47),Z3096,Z3096⟩,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5113 u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1231,Z6202,Z1231,Z1231⟩,⟨Z2649,(R Z7214 u64 64),Z2649,Z2649⟩,Z3548⟩,⟨⟨(R u1 Z389 1),(R (R Z5296 u112 112) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u26 Z1518 26),(R Z6492 u64 64),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u53 Z2759 53),Z7442,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3828⟩,⟨⟨(R u15 Z716 15),(R (R Z5682 u102 102) u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1854 68),(R Z6792 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2940 121),(R Z7647 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4250⟩,⟨⟨(R u117 Z1062 117),(R Z5844 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2191,(R (R Z7035 u47 47) u64 64),Z2191,Z2191⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5170 u109 109) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u26 Z1313 26),(R Z6292 u64 64),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2683,(R Z7259 u104 104),Z2683,Z2683⟩,Z3635⟩,⟨⟨(R u91 Z529 91),(R Z5528 u102 102),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1637 96),(R Z6562 u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7469,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3873⟩,⟨⟨(R u26 Z873 26),(R Z5704 u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u103 Z2014 103),Z6902,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z3001 57),(R Z7695 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4404⟩,⟨⟨(R Z1123 u94 94),(R (R Z5860 u114 114) u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2236,Z7077,Z2236,Z2236⟩,Z3258,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4702 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,Z6010,Z1163,Z1163⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7135 u94 94),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3373⟩,⟨⟨(R Z250 u14 14),(R Z5192 u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u91 Z1392 91),(R Z6362 u94 94),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u53 Z2727 53),(R Z7352 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3729⟩,⟨⟨(R u68 Z589 68),(R Z5569 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1712,(R (R Z6662 u47 47) u104 104),Z1712,Z1712⟩,⟨Z2900,(R Z7521 u64 64),Z2900,Z2900⟩,Z4154⟩,⟨⟨(R u4 Z976 4),Z5813,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2053 u39 39),(R Z6945 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z3083,(R (R (R Z7758 u64 64) u94 94) u104 104),Z3083,Z3083⟩,(R Z4494 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4732 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1208 u32 32),Z6126,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7191,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3471⟩,⟨⟨(R u4 Z346 4),(R Z5278 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1470,(R Z6446 u64 64),Z1470,Z1470⟩,⟨(R u117 Z2747 117),(R Z7408 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3780⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z5585,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u4 Z1822 4),Z6733,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2927 57),(R Z7587 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4200⟩,⟨⟨(R u68 Z1013 68),(R (R Z5830 u109 109) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2171 106),(R Z6999 u94 94),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3100,(R Z7796 u64 64),Z3100,Z3100⟩,Z4602⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5134 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6226,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2663,(R Z7237 u64 64),Z2663,Z2663⟩,Z3583⟩,⟨⟨(R u65 Z424 65),(R Z5305 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u15 Z1569 15),(R Z6510 u104 104),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2763 53),(R (R Z7447 u94 94) u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3833⟩,⟨⟨Z758,(R (R (R Z5687 u102 102) u112 112) u114 114),Z758,Z758⟩,⟨(R Z1865 u104 104),(R Z6828 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2944 121),(R Z7657 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4376 u102 102)⟩,⟨⟨(R u117 Z1069 117),(R (R Z5848 u112 112) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2214 u47 47),(R Z7043 u94 94),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R Z3183 u46 46),(R Z4634 u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5175 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 Z1372 91),Z6306,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2698,(R (R Z7280 u47 47) u104 104),Z2698,Z2698⟩,Z3645⟩,⟨⟨(R u4 Z548 4),(R Z5551 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1641 96),Z6582,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u117 Z2845 117),(R (R Z7476 u47 47) u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3877⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5789 u109 109) u112 112),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u103 Z2021 103),Z6908,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z3013 57),(R (R Z7720 u47 47) u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4413 u126 126)⟩,⟨⟨(R Z1127 u94 94),(R Z5864 u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,Z7086,Z2242,Z2242⟩,Z3263,(R (R Z4665 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4674 u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1135,(R Z5869 u126 126),Z1135,Z1135⟩,⟨(R Z2264 u42 42),(R Z7108 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R Z3311 u112 112) u126 126)⟩,⟨⟨(R u65 Z206 65),(R Z5180 u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1377 91),(R Z6326 u104 104),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2713 u114 114),(R Z7292 u64 64),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3677⟩,⟨⟨(R u4 Z560 4),(R Z5557 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1652 96),Z6610,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2866,(R (R Z7487 u47 47) u64 64),Z2866,Z2866⟩,Z3882⟩,⟨⟨(R Z938 u27 27),(R (R Z5794 u109 109) u126 126),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6916 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u121 Z3036 121),(R (R Z7731 u47 47) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4419⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4717,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1177,Z6042,Z1177,Z1177⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R Z7160 u47 47) u104 104),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,Z3382⟩,⟨⟨Z281,(R Z5229 u114 114),Z281,Z281⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6390 u47 47),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u53 Z2735 53),(R (R Z7361 u64 64) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩,⟨⟨(R u15 Z612 15),(R Z5574 u114 114),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1789,(R Z6678 u47 47),Z1789,Z1789⟩,⟨(R Z2909 u104 104),(R (R Z7530 u64 64) u94 94),(R Z2909 u104 104),(R Z2909 u104 104)⟩,(R Z4166 u114 114)⟩,⟨⟨(R u4 Z986 4),(R (R Z5818 u109 109) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2099 57),(R Z6970 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3089,(R (R Z7768 u64 64) u94 94),Z3089,Z3089⟩,(R Z4504 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5106,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1217 96),Z6162,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2613,Z7197,Z2613,Z2613⟩,Z3530⟩,⟨⟨(R u68 Z361 68),(R (R Z5286 u109 109) u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1496 u94 94),(R Z6456 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u117 Z2752 117),(R Z7424 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3801⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5675 u102 102),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u4 Z1833 4),(R Z6778 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2932 121),(R Z7640 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4230 u114 114)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5835 u109 109) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2178 106),Z7007,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3105,(R (R (R Z7841 u47 47) u64 64) u104 104),Z3105,Z3105⟩,Z4611⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5162,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u26 Z1294 26),(R Z6254 u94 94),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2669,(R Z7248 u94 94),Z2669,Z2669⟩,Z3593⟩,⟨⟨Z436,(R Z5310 u126 126),Z436,Z436⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z6534 u94 94),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u53 Z2808 53),Z7456,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3858⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5695 u102 102) u114 114),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6855 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u57 (R u26 Z2950 26) 57),(R (R Z7677 u64 64) u104 104),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩,(R Z4393 u112 112)⟩,⟨⟨Z1093,(R Z5853 u114 114),Z1093,Z1093⟩,⟨Z2224,(R Z7052 u64 64),Z2224,Z2224⟩,(R (R Z3235 u47 47) u64 64),(R (R Z4642 u109 109) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4686 u114 114) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1151,Z5970,Z1151,Z1151⟩,⟨(R u106 Z2271 106),Z7119,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3341⟩,⟨⟨(R u65 Z213 65),Z5184,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1384 91),Z6342,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2717,(R Z7304 u47 47),Z2717,Z2717⟩,Z3696⟩,⟨⟨(R u4 Z566 4),(R Z5562 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6628 u64 64),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2880 u64 64),(R Z7502 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3886⟩,⟨⟨(R u91 Z954 91),(R (R Z5800 u112 112) u126 126),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2041,(R Z6929 u47 47),Z2041,Z2041⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7736 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R (R Z4484 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4722 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R Z6078 u104 104),Z1182,Z1182⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7173,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3418⟩,⟨⟨(R Z328 u79 79),(R Z5233 u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1429 91),Z6402,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u117 Z2739 117),(R (R Z7385 u47 47) u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3756⟩,⟨⟨(R u78 Z633 78),Z5578,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1799,(R Z6702 u47 47),Z1799,Z1799⟩,⟨(R u57 Z2916 57),(R (R Z7556 u64 64) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4175⟩,⟨⟨(R u68 Z999 68),(R (R Z5822 u109 109) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6983,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3093,(R (R Z7784 u47 47) u104 104),Z3093,Z3093⟩,(R Z4510 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5110,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1224,Z6178,Z1224,Z1224⟩,⟨Z2639,Z7204,Z2639,Z2639⟩,Z3538⟩,⟨⟨(R u68 Z372 68),(R (R Z5290 u109 109) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u26 Z1505 26),(R Z6482 u47 47),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u53 Z2756 53),(R Z7433 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3823⟩,⟨⟨(R u15 Z710 15),(R Z5679 u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1838 4),Z6785,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2936 121),(R Z7644 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4244⟩,⟨⟨(R u117 Z1056 117),(R (R Z5840 u112 112) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2182 106),(R Z7025 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 (R u53 Z3123 53) 57),Z4618⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5167 u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u26 Z1302 26),(R Z6284 u47 47),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2677,(R Z7255 u94 94),Z2677,Z2677⟩,Z3613⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z5525 u102 102) u112 112),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1592 91),(R Z6550 u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2821 53),(R Z7462 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3862⟩,⟨⟨(R u65 Z851 65),(R (R Z5700 u102 102) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R Z6898 u47 47),Z1937,Z1937⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7688 u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,Z4401⟩,⟨⟨Z1103,(R Z5857 u114 114),Z1103,Z1103⟩,⟨Z2232,(R Z7072 u94 94),Z2232,Z2232⟩,Z3245,(R Z4647 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1158,(R Z5990 u94 94),Z1158,Z1158⟩,⟨(R u106 Z2284 106),(R Z7128 u94 94),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3355⟩,⟨⟨Z225,Z5189,Z225,Z225⟩,⟨(R u91 Z1389 91),Z6354,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u53 Z2724 53),(R Z7340 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3725⟩,⟨⟨(R u68 Z581 68),(R (R Z5566 u112 112) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),(R Z6650 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2892,Z7513,Z2892,Z2892⟩,Z4135⟩,⟨⟨Z966,(R Z5809 u126 126),Z966,Z966⟩,⟨Z2046,(R Z6940 u104 104),Z2046,Z2046⟩,⟨(R Z3073 u64 64),(R (R Z7747 u64 64) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4490 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4729 u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1203 u32 32),Z6110,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7186,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3425⟩,⟨⟨(R u4 Z340 4),(R (R Z5251 u102 102) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1450,Z6422,Z1450,Z1450⟩,⟨(R u117 Z2743 117),Z7398,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3763⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z5582 u126 126),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u103 Z1808 103),Z6717,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 Z2921 57),Z7576,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4183 u126 126)⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5826 u109 109) u114 114) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2164 106),(R (R Z6995 u94 94) u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3097,(R Z7790 u64 64),Z3097,Z3097⟩,(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5114,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1235,Z6206,Z1235,Z1235⟩,⟨Z2658,(R Z7226 u64 64),Z2658,Z2658⟩,Z3550⟩,⟨⟨(R u1 Z392 1),(R Z5297 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z6494 u94 94),Z1553,Z1553⟩,⟨(R u53 Z2760 53),(R Z7443 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3829⟩,⟨⟨(R u15 Z717 15),(R (R Z5684 u102 102) u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1859 68),(R Z6805 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2941 121),(R (R Z7649 u47 47) u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4251⟩,⟨⟨(R u117 Z1064 117),(R (R Z5845 u112 112) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2198,(R Z7036 u64 64),Z2198,Z2198⟩,(R Z3180 u64 64),(R (R Z4626 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5171 u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u91 Z1368 91),Z6294,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2684,(R Z7262 u47 47),Z2684,Z2684⟩,Z3641⟩,⟨⟨(R u91 Z535 91),(R Z5529 u102 102),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1638 96),(R (R Z6566 u64 64) u94 94),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u117 Z2836 117),Z7472,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3874⟩,⟨⟨(R u26 Z875 26),(R (R Z5705 u102 102) u126 126),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u103 Z2016 103),Z6903,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z3002 57),(R (R Z7696 u64 64) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4406⟩,⟨⟨(R Z1124 u94 94),(R Z5861 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2238,(R Z7079 u47 47),Z2238,Z2238⟩,Z3259,(R Z4658 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4704 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1165,(R Z6018 u47 47),Z1165,Z1165⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7136 u64 64) u94 94),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3375⟩,⟨⟨(R Z254 u14 14),(R Z5223 u102 102),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u91 Z1393 91),Z6366,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u53 Z2728 53),(R Z7353 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3730⟩,⟨⟨(R u68 Z590 68),(R (R Z5570 u112 112) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1734 u42 42),(R Z6666 u104 104),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2903,(R Z7522 u94 94),Z2903,Z2903⟩,(R Z4158 u109 109)⟩,⟨⟨(R u4 Z978 4),(R Z5814 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2055 u39 39),(R Z6949 u94 94),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z3084,(R (R Z7760 u47 47) u94 94),Z3084,Z3084⟩,(R Z4496 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5059,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1210 96),(R Z6130 u94 94),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2576,(R Z7192 u94 94),Z2576,Z2576⟩,Z3472⟩,⟨⟨(R u4 Z347 4),Z5282,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1471,(R Z6448 u64 64),Z1471,Z1471⟩,⟨(R u117 Z2748 117),Z7409,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3784⟩,⟨⟨(R u78 Z689 78),(R Z5586 u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1825 4),(R Z6738 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2928 57),(R (R Z7596 u64 64) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4206 u102 102)⟩,⟨⟨(R u68 Z1015 68),(R Z5831 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z7000 u64 64) u94 94),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3101,Z7801,Z3101,Z3101⟩,Z4604⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5136 u102 102) u126 126),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6232 u64 64),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2665,(R Z7238 u94 94),Z2665,Z2665⟩,Z3585⟩,⟨⟨(R u65 Z427 65),Z5306,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u15 Z1573 15),Z6514,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u117 Z2783 117),(R Z7448 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3835⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R Z6838 u64 64),Z1871,Z1871⟩,⟨(R u121 Z2945 121),(R Z7659 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4385⟩,⟨⟨Z1076,(R Z5849 u112 112),Z1076,Z1076⟩,⟨Z2219,Z7044,Z2219,Z2219⟩,Z3211,(R Z4636 u109 109)⟩⟩,⟨⟨⟨Z175,(R (R Z5176 u112 112) u126 126),Z175,Z175⟩,⟨(R u91 Z1373 91),(R Z6310 u94 94),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2699,(R (R Z7282 u64 64) u104 104),Z2699,Z2699⟩,Z3647⟩,⟨⟨(R u4 Z551 4),(R Z5552 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1642 96),(R Z6592 u47 47),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7477 u104 104),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3878⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5790 u109 109) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u103 Z2022 103),Z6910,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z3026 121),(R (R Z7722 u64 64) u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R Z4414 u126 126)⟩,⟨⟨(R Z1128 u94 94),Z5865,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2247,(R Z7089 u104 104),Z2247,Z2247⟩,Z3295,(R (R Z4666 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4675 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1138,Z5870,Z1138,Z1138⟩,⟨(R Z2266 u42 42),(R Z7115 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3327⟩,⟨⟨(R u65 Z207 65),(R (R Z5181 u114 114) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1378 91),Z6330,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2714 u114 114),(R Z7297 u94 94),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3690⟩,⟨⟨(R u4 Z561 4),Z5558,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6618 u47 47),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2869,(R Z7488 u64 64),Z2869,Z2869⟩,Z3883⟩,⟨⟨(R Z941 u27 27),(R Z5795 u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6917,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u121 Z3037 121),(R Z7733 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4420⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1179,Z6050,Z1179,Z1179⟩,⟨Z2472,(R Z7164 u47 47),Z2472,Z2472⟩,Z3412⟩,⟨⟨(R Z304 u39 39),Z5230,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6394,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u53 Z2736 53),Z7365,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩,⟨⟨(R u15 Z615 15),(R (R Z5575 u114 114) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1790 u39 39),Z6682,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2910 u104 104),Z7534,(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z4170⟩,⟨⟨(R u4 Z987 4),(R (R Z5819 u109 109) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2100 57),(R Z6972 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3090,(R Z7775 u64 64),Z3090,Z3090⟩,(R (R Z4506 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5107 u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1219 96),(R Z6166 u64 64),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2623,(R Z7199 u47 47),Z2623,Z2623⟩,Z3531⟩,⟨⟨(R u68 Z365 68),(R Z5287 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1497 u94 94),Z6462,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2753,(R Z7428 u104 104),Z2753,Z2753⟩,Z3803⟩,⟨⟨(R u15 Z706 15),(R Z5676 u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1834 4),Z6779,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2933 121),Z7641,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4234⟩,⟨⟨(R u53 Z1038 53),(R Z5836 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z7008 u64 64),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7847 u47 47) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,Z4612⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5163 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u26 Z1296 26),Z6262,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2671,(R (R Z7251 u94 94) u104 104),Z2671,Z2671⟩,Z3594⟩,⟨⟨Z440,(R Z5312 u126 126),Z440,Z440⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6538 u94 94),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u53 Z2810 53),(R Z7458 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3859⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5696 u102 102) u114 114) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z6873 u64 64) u104 104),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 Z2951 57),(R Z7681 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4394 u112 112)⟩,⟨⟨Z1098,(R Z5854 u114 114),Z1098,Z1098⟩,⟨Z2225,(R Z7067 u64 64),Z2225,Z2225⟩,(R Z3237 u47 47),(R (R Z4644 u109 109) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4688 u114 114) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1152,Z5974,Z1152,Z1152⟩,⟨(R u106 Z2272 106),(R Z7122 u104 104),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3351⟩,⟨⟨(R u65 Z214 65),Z5186,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1385 91),(R Z6346 u64 64),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2718 u114 114),(R Z7306 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3716⟩,⟨⟨(R u68 Z574 68),(R Z5563 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1657 96),(R Z6630 u104 104),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2881 u64 64),Z7510,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3971⟩,⟨⟨Z956,(R Z5801 u112 112),Z956,Z956⟩,⟨Z2042,(R Z6931 u64 64),Z2042,Z2042⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7738 u47 47) u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R (R Z4486 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4724 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,(R Z6092 u47 47),Z1186,Z1186⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7178 u94 94),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3420⟩,⟨⟨Z334,Z5234,Z334,Z334⟩,⟨(R u96 Z1438 96),Z6406,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u117 Z2740 117),(R (R Z7387 u64 64) u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3758⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5579 u126 126),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u103 Z1802 103),(R (R Z6706 u47 47) u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u57 Z2917 57),(R (R Z7565 u47 47) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4178⟩,⟨⟨(R u68 Z1002 68),(R (R Z5823 u109 109) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2123 121),(R Z6989 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3094,(R Z7785 u104 104),Z3094,Z3094⟩,(R Z4511 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5111,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1226 96),Z6182,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2646,(R Z7205 u94 94),Z2646,Z2646⟩,Z3540⟩,⟨⟨(R u68 Z377 68),(R Z5291 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u26 Z1507 26),Z6486,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u53 Z2757 53),(R Z7438 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3826⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5680 u102 102) u109 109) u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1848 68),(R Z6787 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2937 121),(R Z7645 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4246 u126 126)⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z5841 u112 112) u114 114) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z2186 106),(R (R Z7026 u64 64) u104 104),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 (R u117 Z3142 117) 121),Z4620⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5168 u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u26 Z1305 26),Z6286,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2678,(R (R Z7256 u64 64) u94 94),Z2678,Z2678⟩,Z3620⟩,⟨⟨Z493,(R (R Z5526 u102 102) u114 114),Z493,Z493⟩,⟨Z1594,(R (R Z6558 u47 47) u94 94),Z1594,Z1594⟩,⟨(R u117 Z2833 117),Z7466,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3866⟩,⟨⟨Z859,(R Z5702 u102 102),Z859,Z859⟩,⟨(R Z1945 u46 46),(R Z6900 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2999,(R (R Z7691 u94 94) u104 104),Z2999,Z2999⟩,Z4402⟩,⟨⟨Z1114,(R (R Z5858 u114 114) u126 126),Z1114,Z1114⟩,⟨Z2233,Z7074,Z2233,Z2233⟩,Z3247,(R Z4648 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4698,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1161,Z5998,Z1161,Z1161⟩,⟨(R Z2293 u112 112),(R (R Z7131 u94 94) u104 104),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3357⟩,⟨⟨Z228,(R Z5190 u126 126),Z228,Z228⟩,⟨(R u91 Z1390 91),Z6358,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u53 Z2725 53),(R Z7342 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3726⟩,⟨⟨(R u68 Z586 68),(R Z5567 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),(R Z6652 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2894,(R Z7516 u104 104),Z2894,Z2894⟩,(R Z4142 u102 102)⟩,⟨⟨Z970,Z5811,Z970,Z970⟩,⟨Z2047,Z6941,Z2047,Z2047⟩,⟨(R Z3074 u64 64),(R (R Z7753 u64 64) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4491 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4730 u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1206 u32 32),Z6114,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7187 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3427⟩,⟨⟨(R u4 Z341 4),(R (R Z5256 u102 102) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1452,(R Z6426 u104 104),Z1452,Z1452⟩,⟨(R u117 Z2744 117),Z7400,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3775⟩,⟨⟨(R u78 Z683 78),Z5583,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1815,(R Z6725 u104 104),Z1815,Z1815⟩,⟨(R u57 Z2922 57),(R Z7577 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4186⟩,⟨⟨(R u68 Z1010 68),(R (R Z5827 u109 109) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2166 106),(R Z6996 u94 94),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3098,(R Z7794 u47 47),Z3098,Z3098⟩,(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5129 u102 102),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6210 u104 104),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2660,(R Z7228 u94 94),Z2660,Z2660⟩,Z3566⟩,⟨⟨(R u65 Z415 65),(R Z5302 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u15 Z1567 15),Z6502,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u53 Z2761 53),(R Z7444 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3830⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1860 68),(R Z6819 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2942 121),(R Z7650 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4252⟩,⟨⟨(R u117 Z1065 117),(R Z5846 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2210 u47 47),Z7038,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4628 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5172 u112 112) u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z1369 91),Z6298,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2690,Z7263,Z2690,Z2690⟩,Z3642⟩,⟨⟨(R Z541 u79 79),(R (R Z5530 u102 102) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1639 96),(R (R Z6568 u64 64) u94 94),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u117 Z2843 117),(R Z7473 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3875⟩,⟨⟨(R u26 Z882 26),(R Z5706 u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u103 Z2018 103),Z6906,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z3010 57),(R Z7702 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4408⟩,⟨⟨Z1125,(R (R Z5862 u114 114) u126 126),Z1125,Z1125⟩,⟨Z2239,Z7080,Z2239,Z2239⟩,Z3260,(R Z4662 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,Z6022,Z1167,Z1167⟩,⟨(R Z2320 u46 46),(R Z7139 u104 104),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3376⟩,⟨⟨(R u78 Z262 78),Z5226,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1394,Z6370,Z1394,Z1394⟩,⟨(R u53 Z2729 53),(R (R Z7356 u94 94) u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩,⟨⟨(R u68 Z592 68),(R Z5571 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z6669 u64 64) u104 104),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R Z2906 u104 104),(R (R Z7525 u94 94) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,(R Z4159 u109 109)⟩,⟨⟨(R u4 Z980 4),Z5815,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2056,(R Z6956 u47 47),Z2056,Z2056⟩,⟨Z3085,(R (R Z7762 u64 64) u94 94),Z3085,Z3085⟩,(R Z4498 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5067 u114 114),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1212,Z6138,Z1212,Z1212⟩,⟨Z2581,Z7193,Z2581,Z2581⟩,Z3503⟩,⟨⟨(R u4 Z351 4),(R Z5283 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1472,Z6450,Z1472,Z1472⟩,⟨(R u117 Z2749 117),(R Z7410 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3787⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z5672 u102 102) u109 109),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u4 Z1827 4),Z6749,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2929 57),(R Z7604 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4218⟩,⟨⟨(R u68 Z1016 68),(R Z5832 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z7003 u104 104),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3102,(R Z7806 u104 104),Z3102,Z3102⟩,Z4606⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5137 u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1279 121),Z6234,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2666,Z7239,Z2666,Z2666⟩,Z3586⟩,⟨⟨(R u65 Z428 65),Z5307,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6526,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R (R Z2805 u102 102) u114 114) u126 126),(R (R Z7450 u47 47) u94 94),(R (R (R Z2805 u102 102) u114 114) u126 126),(R (R (R Z2805 u102 102) u114 114) u126 126)⟩,Z3837⟩,⟨⟨(R u15 Z767 15),(R (R Z5692 u102 102) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u53 Z1879 53),(R Z6839 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2946,(R Z7666 u64 64),Z2946,Z2946⟩,Z4386⟩,⟨⟨Z1087,(R (R Z5850 u112 112) u126 126),Z1087,Z1087⟩,⟨Z2220,(R Z7047 u104 104),Z2220,Z2220⟩,(R (R Z3232 u47 47) u64 64),(R Z4638 u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5177 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1374 91),Z6314,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2701,(R Z7286 u64 64),Z2701,Z2701⟩,Z3651⟩,⟨⟨(R u4 Z554 4),Z5554,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1649 96),Z6594,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2847 117),(R (R Z7478 u64 64) u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3879⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z5791 u109 109),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u103 Z2023 103),(R Z6911 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z3027 121),(R Z7724 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4415 u126 126)⟩,⟨⟨Z1129,(R Z5866 u126 126),Z1129,Z1129⟩,⟨Z2248,(R Z7092 u47 47),Z2248,Z2248⟩,(R u96 Z3297 96),(R (R Z4668 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4678 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1146,(R Z5871 u126 126),Z1146,Z1146⟩,⟨(R Z2268 u42 42),(R Z7117 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3331⟩,⟨⟨(R u65 Z208 65),(R Z5182 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1379 91),(R Z6338 u47 47),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2715 u114 114),Z7298,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3691⟩,⟨⟨(R u4 Z563 4),(R (R Z5559 u109 109) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6622,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2875,(R Z7491 u94 94),Z2875,Z2875⟩,Z3884⟩,⟨⟨(R u91 Z948 91),(R Z5797 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6923,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7734 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4478 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,Z6070,Z1180,Z1180⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7170 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3413⟩,⟨⟨(R u103 Z317 103),Z5231,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6398 u64 64),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u117 Z2737 117),(R Z7367 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩,⟨⟨Z618,(R Z5576 u114 114),Z618,Z618⟩,⟨(R u103 Z1796 103),(R Z6686 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2911 u104 104),(R Z7536 u47 47),(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z4171⟩,⟨⟨(R u4 Z989 4),(R (R Z5820 u109 109) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6981 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3091,(R Z7781 u64 64),Z3091,Z3091⟩,(R (R Z4508 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5108 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1222 96),(R Z6168 u64 64),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2634,Z7200,Z2634,Z2634⟩,Z3534⟩,⟨⟨(R u68 Z366 68),(R Z5288 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1498 u94 94),(R Z6470 u104 104),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u53 Z2754 53),(R Z7431 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3805⟩,⟨⟨(R u15 Z707 15),(R Z5677 u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1836 4),Z6781,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2934 121),(R Z7642 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4238⟩,⟨⟨(R u53 Z1043 53),(R (R Z5837 u109 109) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z7015 u64 64),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7852 u47 47) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4614 u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5165 u109 109) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u26 Z1299 26),(R Z6270 u104 104),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2672,(R Z7252 u94 94),Z2672,Z2672⟩,Z3595⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5523 u102 102),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1588 96),(R Z6542 u94 94),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u53 Z2817 53),(R Z7460 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3860⟩,⟨⟨(R u65 Z843 65),(R (R Z5697 u102 102) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z6884,Z1928,Z1928⟩,⟨(R u57 (R u26 Z2953 26) 57),(R (R Z7686 u47 47) u64 64),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩,(R Z4398 u114 114)⟩,⟨⟨Z1100,(R (R Z5855 u114 114) u126 126),Z1100,Z1100⟩,⟨Z2226,Z7070,Z2226,Z2226⟩,Z3243,(R Z4645 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4690 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1153,Z5982,Z1153,Z1153⟩,⟨Z2278,Z7126,Z2278,Z2278⟩,Z3352⟩,⟨⟨(R u65 Z218 65),Z5187,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1386 91),(R Z6348 u64 64),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u53 Z2721 53),(R Z7319 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩,⟨⟨(R u68 Z577 68),(R (R Z5564 u109 109) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6634,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R Z2883 u64 64),(R Z7511 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4122⟩,⟨⟨(R u91 Z958 91),(R Z5804 u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2044,(R Z6936 u94 94),Z2044,Z2044⟩,⟨Z3052,(R Z7739 u94 94),Z3052,Z3052⟩,(R (R Z4487 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4726,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1192,(R Z6098 u64 64),Z1192,Z1192⟩,⟨(R (R Z2480 u46 46) u64 64),Z7179,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3422⟩,⟨⟨(R u4 Z335 4),(R Z5249 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1439 96),(R Z6410 u94 94),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u117 Z2741 117),(R Z7395 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3759⟩,⟨⟨(R u78 Z679 78),Z5580,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u103 Z1803 103),(R Z6710 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u57 Z2918 57),Z7567,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4179⟩,⟨⟨(R u68 Z1004 68),(R (R Z5824 u109 109) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2125 121),(R Z6991 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3095,(R (R Z7786 u64 64) u104 104),Z3095,Z3095⟩,(R Z4512 u102 102)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5112,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1228 96),Z6190,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2647,Z7213,Z2647,Z2647⟩,Z3546⟩,⟨⟨Z387,(R Z5295 u112 112),Z387,Z387⟩,⟨Z1509,(R Z6490 u64 64),Z1509,Z1509⟩,⟨(R u53 Z2758 53),(R Z7441 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3827⟩,⟨⟨(R u15 Z713 15),(R (R (R Z5681 u102 102) u109 109) u114 114),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1853 68),Z6791,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2938 121),(R (R Z7646 u94 94) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4248 u126 126)⟩,⟨⟨(R u117 Z1059 117),(R (R Z5842 u112 112) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2189,(R Z7030 u64 64),Z2189,Z2189⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4622 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5169 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u26 Z1310 26),(R Z6290 u64 64),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2679,Z7257,Z2679,Z2679⟩,Z3633⟩,⟨⟨(R Z517 u27 27),(R Z5527 u102 102),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1597 91),(R (R Z6560 u47 47) u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2834 117),(R Z7468 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3868⟩,⟨⟨Z864,(R (R Z5703 u102 102) u126 126),Z864,Z864⟩,⟨(R Z1948 u46 46),Z6901,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3000 57),(R (R Z7694 u47 47) u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4403⟩,⟨⟨Z1115,(R Z5859 u114 114),Z1115,Z1115⟩,⟨Z2234,(R Z7076 u104 104),Z2234,Z2234⟩,Z3256,(R (R Z4650 u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4700,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1162,(R Z6006 u104 104),Z1162,Z1162⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7134 u47 47) u94 94),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3359⟩,⟨⟨(R Z249 u14 14),Z5191,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1391 91),Z6360,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u53 Z2726 53),(R Z7343 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3727⟩,⟨⟨(R u68 Z587 68),(R Z5568 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1706,(R Z6654 u104 104),Z1706,Z1706⟩,⟨Z2898,Z7520,Z2898,Z2898⟩,(R Z4144 u102 102)⟩,⟨⟨(R u4 Z973 4),(R Z5812 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2050,(R Z6943 u47 47),Z2050,Z2050⟩,⟨(R Z3075 u64 64),(R (R (R Z7756 u47 47) u94 94) u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4492 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4731 u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1207 u32 32),Z6122,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7190,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3470⟩,⟨⟨(R u4 Z345 4),(R Z5277 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1469,Z6442,Z1469,Z1469⟩,⟨(R u117 Z2745 117),Z7403,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3778⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z5584 u126 126),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1818,(R Z6730 u64 64),Z1818,Z1818⟩,⟨(R u57 Z2926 57),Z7586,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4187⟩,⟨⟨(R u68 Z1012 68),(R Z5828 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R Z6998 u47 47) u94 94),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3099,(R (R Z7795 u47 47) u64 64),Z3099,Z3099⟩,(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5132 u102 102) u114 114),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6214,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2661,(R Z7235 u47 47),Z2661,Z2661⟩,Z3568⟩,⟨⟨(R u65 Z418 65),Z5303,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1568,Z6506,Z1568,Z1568⟩,⟨(R u53 Z2762 53),(R Z7446 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3832⟩,⟨⟨(R u15 Z722 15),(R (R Z5686 u102 102) u109 109),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1864 68),(R Z6823 u104 104),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2943 121),(R (R Z7651 u64 64) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4374 u102 102)⟩,⟨⟨(R u117 Z1067 117),(R Z5847 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2212 u47 47),Z7042,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R Z3182 u46 46) u64 64),(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5174 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1370 91),Z6302,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2697,(R Z7264 u64 64),Z2697,Z2697⟩,Z3644⟩,⟨⟨Z546,(R Z5531 u102 102),Z546,Z546⟩,⟨(R u96 Z1640 96),(R Z6578 u104 104),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7474 u104 104),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3876⟩,⟨⟨(R Z911 u90 90),(R (R Z5707 u102 102) u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u103 Z2020 103),(R Z6907 u94 94),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u57 Z3011 57),(R Z7704 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4410⟩,⟨⟨(R Z1126 u94 94),Z5863,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2241,(R Z7081 u64 64),Z2241,Z2241⟩,Z3261,(R Z4664 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4714 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1172,(R Z6026 u64 64),Z1172,Z1172⟩,⟨(R Z2321 u47 47),Z7140,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3378⟩,⟨⟨(R u78 Z268 78),(R Z5227 u109 109),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u26 Z1409 26),(R Z6378 u104 104),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u53 Z2731 53),(R Z7357 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3733⟩,⟨⟨Z595,(R Z5572 u114 114),Z595,Z595⟩,⟨Z1765,(R (R Z6670 u64 64) u104 104),Z1765,Z1765⟩,⟨Z2907,(R (R Z7528 u47 47) u94 94),Z2907,Z2907⟩,(R Z4162 u112 112)⟩,⟨⟨(R u4 Z982 4),(R Z5816 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2083,Z6957,Z2083,Z2083⟩,⟨Z3086,(R (R Z7766 u47 47) u94 94),Z3086,Z3086⟩,(R Z4500 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5072,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1213 96),(R Z6146 u104 104),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2582,Z7194,Z2582,Z2582⟩,Z3505⟩,⟨⟨(R u4 Z352 4),Z5284,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1473,(R Z6453 u94 94),Z1473,Z1473⟩,⟨(R u117 Z2750 117),Z7421,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3789⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5673 u102 102) u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u4 Z1828 4),Z6755,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2930 121),(R Z7621 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4222 u109 109)⟩,⟨⟨Z1023,(R (R Z5833 u109 109) u126 126),Z1023,Z1023⟩,⟨(R u110 (R u106 Z2175 106) 110),Z7004,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3103,(R (R Z7807 u64 64) u104 104),Z3103,Z3103⟩,Z4608⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5157 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u26 Z1290 26),Z6242,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2667,(R Z7245 u47 47),Z2667,Z2667⟩,Z3589⟩,⟨⟨(R u65 Z430 65),(R Z5308 u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1581 96),(R Z6530 u64 64),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2806,(R (R Z7452 u64 64) u94 94),Z2806,Z2806⟩,Z3840⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5693 u102 102) u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u53 Z1888 53),(R (R Z6847 u64 64) u94 94),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2947 57),(R Z7672 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4387⟩,⟨⟨Z1088,(R Z5851 u112 112),Z1088,Z1088⟩,⟨Z2222,Z7048,Z2222,Z2222⟩,(R Z3233 u64 64),(R Z4639 u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5178 u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1375 91),Z6318,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2709,(R Z7290 u47 47),Z2709,Z2709⟩,Z3671⟩,⟨⟨(R u4 Z555 4),Z5555,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1650 96),Z6602,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7482 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3880⟩,⟨⟨Z917,(R Z5792 u109 109),Z917,Z917⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6914 u47 47),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u121 Z3028 121),(R Z7726 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R Z4416 u126 126)⟩,⟨⟨Z1131,Z5867,Z1131,Z1131⟩,⟨Z2259,Z7093,Z2259,Z2259⟩,(R u96 Z3299 96),(R Z4670 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23413 ok23413)
